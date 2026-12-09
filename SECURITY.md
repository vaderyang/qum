# Security policy

## Reporting a vulnerability

Report vulnerabilities privately via GitHub Security Advisories: https://github.com/vaderyang/qum/security/advisories/new

Include the release or commit, platform, interface, affected behavior,
reproduction steps, and suspected impact. Use test keys and sample data in
reproductions. Keep details private while the maintainers investigate.

Maintainers review reports on a best-effort basis and coordinate fixes and
public advisories with reporters.

## Supported versions

| Version | Security support |
|---|---|
| QUM 0.10.x | Reports and fixes on a best-effort basis |
| Older releases | Upgrade to the latest release |

The CLI writes QUM v3 and supports opt-in reads of the legacy v2 format.
The crate version and the encrypted file version are independent. [V3 file format](docs/FORMAT-v3.md) · [V2 file format](docs/FORMAT.md)

## Scope

This policy covers the Rust library and CLI and their distributed builds
and artifacts. It also covers core issues that affect the C ABI and
synchronous callbacks or WebAssembly and JavaScript bindings. Report
cryptographic, timing, key-handling, format-parsing, and plaintext-release
issues, as well as bugs in the extraction, specifications, or proofs that
affect a stated guarantee.
Report issues specific to the bindings privately through the bindings
repository. [Verification report](VERIFICATION.md) · [Audit scope and trust assumptions](AUDIT.md) · [File format](docs/FORMAT.md) · [Bindings security policy](https://github.com/vaderyang/qum-bindings/blob/v0.9.0/SECURITY.md)
