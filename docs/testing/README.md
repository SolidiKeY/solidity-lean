# Test inputs outside the Lean build

- [Upstream Solidity corpus and grammar](upstream/README.md)
- [Direct-runtime native/browser wrappers](directruntime/README.md)

## CPython 3.12.14

Some host checks need CPython 3.12.14 built from source. Use only the official
[Python-3.12.14.tar.xz](https://www.python.org/ftp/python/3.12.14/Python-3.12.14.tar.xz)
(20,820,300 bytes, SHA-256
`5c8462af5790baf43a321a1559dbe0db06d1be4300fb85fb53c40060668e548a`); check it
with `sha256sum --check --strict` and its Sigstore bundle
(`sigstore verify identity --bundle Python-3.12.14.tar.xz.sigstore
--cert-identity thomas@python.org --cert-oidc-issuer https://accounts.google.com`)
before extracting. An interpreter that merely prints 3.12.14 does not establish
source provenance. Install into a user-owned prefix, never system-wide. Regression
runs and their results belong in the coordination evidence, not here.
