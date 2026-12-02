# Contributing

Use GitHub issues for public bug reports and pull requests for proposed
changes. Follow the private reporting procedure for vulnerabilities.
[Issues](https://github.com/vaderyang/qum/issues) · [Security policy](SECURITY.md)

Read the verification and audit reports before changing cryptographic code,
the specification, or a binding contract. Include the affected interfaces,
proof assumptions, and verification commands in the change description.
[Verification report](VERIFICATION.md), [audit scope](AUDIT.md)

Documentation is English-only. Describe the current release in present tense. Keep development history in git and release history in `CHANGELOG.md`.

## Code and proofs

- Preserve the public API and file layout unless the change explicitly calls
  for a compatibility change. When Rust behavior appears to disagree with
  the specification, record the input and the conflicting behavior before
  proposing a change to either.
- Re-extract generated Lean files with the pinned Charon and Aeneas
  versions. Keep edits to proofs and trusted models reviewable. Preserve
  the existing theorem statements and checks, and explain any necessary
  statement change in the commit message and review description.
- Keep proofs kernel-checked. The main theorems may depend only on
  `propext`, `Classical.choice`, and `Quot.sound`. Submissions must avoid
  `sorry`, `admit`, `native_decide`, custom axioms, `implemented_by`, and
  options that weaken kernel checks.
- Keep commits small and focused.

## Verification

Install the pinned tools from the README and run the full suite before
submitting a change. Include the result of re-extracting the checked-in
Lean model. Run the checks in the bindings repository when changing the
core APIs those wrappers call. [Toolchain setup](README.md#run-the-checks) · [QUM bindings](https://github.com/vaderyang/qum-bindings)

```sh
./verify.sh
cargo clippy --locked --all-targets -- -D warnings
git diff --exit-code HEAD -- proofs/lean/Qum/Funs.lean proofs/lean/Qum/Types.lean
```

Use at most four concurrent Lean processes on a shared machine and prefer
algebraic proofs for expensive goals. Keep each Lean process below about 30 GB.

## Contributor agreement

QUM uses the MIT license. [License notice](LICENSE)
