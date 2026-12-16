//! Compile the same operation for each supported ISA. The Lean model calls it once.

#[cfg(not(all(feature = "std", target_arch = "x86_64")))]
#[inline(always)]
pub(crate) fn dispatch<R>(body: impl FnOnce() -> R) -> R {
    body()
}

#[cfg(all(feature = "std", target_arch = "x86_64"))]
pub(crate) use x86::dispatch;

#[cfg(all(feature = "std", target_arch = "x86_64"))]
mod x86 {
    use std::sync::OnceLock;

    #[derive(Clone, Copy, Debug)]
    #[cfg_attr(test, derive(PartialEq, Eq))]
    enum Backend {
        Generic,
        Avx2,
        #[cfg_attr(not(any(test, qum_ctgrind, qum_simd_test)), allow(dead_code))]
        Avx512,
    }

    impl Backend {
        fn supported(self) -> bool {
            match self {
                Self::Generic => true,
                Self::Avx2 => is_x86_feature_detected!("avx2"),
                Self::Avx512 => {
                    is_x86_feature_detected!("avx512f") && is_x86_feature_detected!("avx512vl")
                }
            }
        }

        fn detect() -> Self {
            #[cfg(any(test, qum_ctgrind, qum_simd_test))]
            if let Some(name) = std::env::var_os("QUM_SIMD") {
                let backend = match name.to_str() {
                    Some("generic") => Self::Generic,
                    Some("avx2") => Self::Avx2,
                    Some("avx512") => Self::Avx512,
                    _ => panic!("unknown QUM_SIMD backend {name:?}"),
                };
                assert!(backend.supported(), "unavailable QUM_SIMD backend {name:?}");
                return backend;
            }

            if Self::Avx2.supported() {
                Self::Avx2
            } else {
                Self::Generic
            }
        }
    }

    // Run the same tests in fresh processes so each exercises the real OnceLock
    // initialization and the production call sites for its chosen ISA.
    #[test]
    fn test_each_supported_backend() {
        if std::env::var_os("QUM_SIMD").is_none() {
            let expected = if Backend::Avx2.supported() {
                Backend::Avx2
            } else {
                Backend::Generic
            };
            assert_eq!(Backend::detect(), expected);
        }
        for (backend, name) in [
            (Backend::Generic, "generic"),
            (Backend::Avx2, "avx2"),
            (Backend::Avx512, "avx512"),
        ] {
            if backend.supported() {
                let status = std::process::Command::new(std::env::current_exe().unwrap())
                    .env("QUM_SIMD", name)
                    .args(["chacha::tests::", "ntt::tests::dispatched_products"])
                    .status()
                    .unwrap();
                assert!(status.success(), "{name} tests failed");
            }
        }
    }

    #[target_feature(enable = "avx2")]
    fn avx2<R>(body: impl FnOnce() -> R) -> R {
        body()
    }

    #[target_feature(enable = "avx512f,avx512vl")]
    fn avx512<R>(body: impl FnOnce() -> R) -> R {
        body()
    }

    #[inline]
    #[allow(unsafe_code)]
    pub(crate) fn dispatch<R>(body: impl FnOnce() -> R) -> R {
        static BACKEND: OnceLock<Backend> = OnceLock::new();
        let backend = BACKEND.get_or_init(|| {
            let backend = Backend::detect();
            #[cfg(any(qum_ctgrind, qum_simd_test))]
            eprintln!("[qum] SIMD backend {backend:?}");
            backend
        });
        // SAFETY: detect checks Rust's CPU and OS feature predicates for each
        // target_feature wrapper before caching it, including forced test paths.
        match backend {
            Backend::Generic => body(),
            Backend::Avx2 => unsafe { avx2(body) },
            Backend::Avx512 => unsafe { avx512(body) },
        }
    }
}
