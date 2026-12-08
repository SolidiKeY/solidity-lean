# CPython 3.12.14 regression and census-identity observations

Companion to [pre-gate provisioning](cpython-3.12.14-pre-gate.md) and the
[Decimal replay](cpython-3.12.14-decimal-replay.md); both stay unchanged. This
records one bounded checkpoint of the H6660/H7113 assignment, run serially on a
lane cloud VM without systemd (H232/H312) on 2026-12-08. It adds observations;
it does not establish workflow equivalence (H7503/H7505), real-host rollout,
verification, rollback or 16 GiB enforcement, parent integration or final
acceptance. Missing historical evidence stays UNVERIFIABLE and nonblocking (H151).

## Environment

Ubuntu 24.04.5 LTS, Linux x86_64, 4 CPUs, about 15 GiB RAM, no swap, GCC 13.3.0,
GNU Make 4.3. Earlier rehearsals used Debian trixie with GCC 14.2.0 and a pinned
dependency overlay, so this build is **not** byte- or library-equivalent to the
retained r1207 interpreter (`b963c71b…`). The Decimal replay's pinned
interpreter hash therefore cannot match it, and that recipe was not run here.

## Official artifacts and integrity

After the environment's network policy was widened to the single host
`www.python.org`, the lane downloaded the official release files directly:

| File | Bytes | SHA-256 |
|---|---:|---|
| `Python-3.12.14.tar.xz` | 20,820,300 | `5c8462af5790baf43a321a1559dbe0db06d1be4300fb85fb53c40060668e548a` |
| `Python-3.12.13.tar.xz` | 20,801,708 | `c08bc65a81971c1dd5783182826503369466c7e67374d1646519adf05207b684` |

The 3.12.14 size and digest match the values in the pre-gate document
(`sha256sum --check --strict` printed `OK`, exit 0).

Signer verification:

- **Sigstore: verified, offline.** `sigstore` 4.6.0 (PyPI) ran
  `sigstore verify identity --offline --bundle Python-3.12.14.tar.xz.sigstore
  --cert-identity thomas@python.org --cert-oidc-issuer https://accounts.google.com
  Python-3.12.14.tar.xz` and printed `OK`, exit 0; the same check passed for
  3.12.13. Limitation: the TUF refresh host was blocked, so `--offline` used the
  trust root bundled with sigstore 4.6.0, not a freshly refreshed one.
- **GPG: not verified.** Both `.asc` signatures name key
  `7169605F62C751356D054A26A821E680E5FA6305` (the 3.12 release manager). The
  keyserver and GitHub key URLs returned HTTP 403, and
  `https://www.python.org/static/files/pubkeys.txt` returned 404. `gpg --verify`
  exited 2 (`No public key`) for both releases.

## Build of the optimized 3.12.14

The landed Decimal replay recipe *runs* a retained interpreter; it does not build
one. The build therefore used the pre-gate document's source-installation
commands verbatim (fresh-path guards, then the following). No PGO, LTO,
`--with-pydebug` or dependency overlay was used:

```sh
./configure --prefix="$prefix" --with-ensurepip=no
make -j1
make -j1 altinstall COMPILEALL_OPTS=-j1
```

Supervised by the recipe's `supervise.py` (copied byte-for-byte from the replay
document) under the repository writer lock, it exited 0 in 284.7 seconds:
configure took 30.3 s, `make` 224.0 s and `altinstall` 28.8 s. `make`
reported 111 modules: 31 built-in, 77 shared, one not applicable, none disabled
or failing import, and **two missing: `_tkinter` and `nis`**. The VM has no Tcl/Tk
or NIS development headers, and no system packages were installed.

Installed interpreter identity (`$prefix/bin/python3.12`):

| Property | Value |
|---|---|
| `sys.version` | `3.12.14 (main, Dec  8 2026, 18:27:11) [GCC 13.3.0]` |
| SHA-256 | `74185703f598525db01c3f95b97b6c1dee2e20a7d9e81095749fb71e70a1cec9` |
| `CONFIG_ARGS` | `'--prefix=<owned prefix>' '--with-ensurepip=no'` |
| `OPT` | `-DNDEBUG -g -O3 -Wall` |
| `Py_DEBUG` / `sys.gettotalrefcount` | `0` / absent |
| `Py_ENABLE_SHARED` | `0` |

This is a release-mode (`-O3`, `NDEBUG`, non-debug) build, matching the
optimization identity of the earlier rehearsal builds. It is not PGO-optimized,
and binary reproducibility was not tested.

## Full regression suite

The inner command mirrors the r1207 installed-interpreter run, except that there
is no Xvfb display and no serial-make wrapper. It ran from the owned root, with a
fresh short owned `TMPDIR`/`--tempdir`, under the same supervisor (7,200-second
deadline):

```sh
"$prefix/bin/python3.12" -E -Wd -m test -j1 -v \
  -u all,extralargefile,tzdata --timeout=1200 --randseed=4189813857 \
  --tempdir="$t" --junit-xml="$evidence/full.xml"
```

There were no test filters, exclusions, fail-fast options or automatic reruns.
The runner exited **2 (FAILURE)** after 25 min 1 s (supervisor: 1,501.8 s), with
a minimum available memory of 15,298,281,472 bytes, no stop reason, no
exception and no surviving group members. The empty temporary directory was
then removed.

| Runner result | Count |
|---|---:|
| Test files run | 492/492 |
| Passed (OK) | 459 |
| Failed | 4 |
| Environment changed | 1 |
| Skipped (whole file) | 28 |
| Cases run / failures / skipped | 45,060 / 3 / 1,902 |

The junit XML root records `tests="45060" errors="3" failures="3"`. Its
per-case skip elements total 1,630, fewer than the runner's 1,902, because the
XML omits setup-level and some subtest skips. Neither file alone is a complete
case-outcome inventory.

### Failures (all retained, none waived)

| File | Case | Observation |
|---|---|---|
| `test_cmd_line` | `CmdLineTest.test_non_interactive_output_buffering` | FAIL: child streams unexpectedly unbuffered |
| `test_socket` | `ThreadedVSOCKSocketStreamTest.testStream` | 2 errors: `TimeoutError: timed out`; `OSError: [Errno 19] No such device` |
| `test_site` | `ImportSideEffectTests.test_license_exists_at_url` | ERROR: proxy tunnel HTTP 403 |
| `test_urllib` | `urlopen_HttpTests.test_url_host_with_control_char_rejected` | FAIL: expected `InvalidURL` not raised |
| `test_urllib` | `urlopen_HttpTests.test_url_host_with_newline_header_injection_rejected` | FAIL: expected `InvalidURL` not raised |
| `test_urllib2` | (env changed) | `os.environ was modified by test_urllib2`; its 75 cases ran with 2 skips |

Two separate selected-case diagnostics used the same interpreter and unchanged
assertions; neither is a passing rerun of the suite:

- The `test_cmd_line` case failed with the inherited environment (which sets
  `PYTHONUNBUFFERED`) and passed with only that variable removed.
- The two `test_urllib` cases failed with the inherited environment and passed
  with only the proxy variables removed (`http(s)_proxy`, `HTTP(S)_PROXY`,
  `no_proxy`, `NO_PROXY`).

These diagnostics show that the environment influences the results. The VSOCK
error matches the VM lacking a vsock device. All four failed files and the one
environment-changed file remain open.

### Whole-file skips and unbuilt optional modules

| File | Runner reason | Gap class |
|---|---|---|
| `test_tkinter`, `test_ttk`, `test_ttk_textonly`, `test_tcl`, `test_tix`, `test_idle`, `test_turtle` | `No module named '_tkinter'` | optional module not built (no Tcl/Tk headers) |
| `test_nis` | `No module named 'nis'` | optional module not built (no NIS headers) |
| `test.test_gdb.test_backtrace`, `test_cfunction`, `test_cfunction_full`, `test_misc`, `test_pretty_print` | `test_gdb only works on source builds at the moment.` | installed layout; source-build/debugger coverage |
| `test_asdl_parser` | `test irrelevant for an installed Python` | installed layout |
| `test_clinic` | `clinic directory could not be found` | installed layout |
| `test_ioctl` | `Unable to open /dev/tty` | no controlling terminal |
| `test_devpoll` | `test works only on Solaris OS family` | platform |
| `test_kqueue` | `test works only on BSD` | platform |
| `test_launcher` | `test only applies to Windows` | platform |
| `test_msilib` | `No module named 'msilib'` | platform (Windows) |
| `test_startfile` | `object <module 'os' (frozen)> has no attribute 'startfile'` | platform (Windows) |
| `test_winapi`, `test_winreg`, `test_winsound`, `test_wmi` | `No module named '_winapi'` / `'winreg'` / `'winsound'` / `'_wmi'` | platform (Windows) |
| `test_winconsoleio` | `test only relevant on win32` | platform |
| `test.test_asyncio.test_windows_events`, `test_windows_utils` | `Windows only` | platform |

### Within-file skips (open gaps, not passes)

The XML's 1,630 skip elements fall into 405 distinct file and reason pairs.
They were bucketed by reason text with a heuristic; the full per-reason list
is in the private receipt `skip-categories.txt`:

| Bucket | Cases | Examples |
|---|---:|---|
| Platform (Windows, macOS, BSD, Solaris, 32-bit) | 554 | `test requires a Windows-compatible system` (144) |
| Other test-design or environment conditions | 372 | `test not appropriate for threads` (66); Lord Howe timezone, `SOURCE_DATE_EPOCH`, TTY stdin, TLSv1/1.1, `ip`/`ifconfig`, browser |
| Network or external resources | 269 | `IPv6 required for this test.` (150); `Resource '…pythontest.net…' is not available` |
| Kernel or socket features | 112 | SCTP (42), CAN, RDS, Hyper-V, AF_ALG, QIPCRTR, Bluetooth |
| Installed layout | 79 | missing `Programs/_testembed` (66); peg_generator, i18n directories |
| Running as root or with capabilities | 75 | `incompatible with CAP_DAC_OVERRIDE` (56) |
| Debug or special build | 52 | `need Py_DEBUG`, `gettotalrefcount`, `-DEXTRA_FUNCTIONALITY` |
| Memory (no `-M` big-memory limit) | 45 | `not enough memory: 8589934592.0G minimum needed` |
| Optional packages or libraries | 43 | `tzdata not installed` (26), NumPy |
| Locale data | 29 | `no locale 'en_US'`, `no locale 'de_DE'` |

This VM cannot exercise the following, which stay explicit **open gaps**:

- GUI/Tk;
- NIS service;
- GDB/source-build and debug-build coverage;
- full-size big-memory (`-M`);
- terminal-dependent cases;
- Windows, macOS and BSD platform coverage;
- missing kernel socket families;
- non-root permission behavior;
- external network services behind the proxy;
- the `tzdata` package;
- missing locales.

Earlier supplements covered some of these on other builds. That coverage is not
transferred to this interpreter.

## Census identity command

The pre-gate document names no `check-tests-used.py` invocation. Assumed: the
script's documented completion check,
`python3 scripts/check-tests-used.py --ref origin/master --check`, with
`python3` replaced by the named interpreter. Each run used a detached worktree at
`origin/master` = `4d8a679f2ec7ad8caaeff21eb04af67a2b9e7753`, under the writer
lock and supervisor, after an identity probe:

```sh
"$PY" scripts/check-tests-used.py --ref origin/master --check
```

| Run | Interpreter | `sys.version` | Binary SHA-256 | Build flags | Exit | stderr |
|---|---|---|---|---|---:|---|
| Positive | built 3.12.14 above | `3.12.14 (main, Dec  8 2026, 18:27:11) [GCC 13.3.0]` | `74185703…a1cec9` | `-O3`, `Py_DEBUG=0` | 1 | `tests-used: stale or mismatched measured revision` |
| Negative | system `/usr/bin/python3.12` (Ubuntu `python3.12-minimal` 3.12.3-1ubuntu0.17) | `3.12.3 (main, Aug 31 2026, 10:18:26) [GCC 13.3.0]` | `e50d468e8b0adfb05733f5b87b3cff34829c4a8c1aea50c865aa8bdfe4bb150f` | `-O2`, `--enable-shared`, `Py_DEBUG=0` | 1 | `tests-used: UNVERIFIABLE module code identity: exact CPython version required` |

**Positive:** under 3.12.14, the check did not report `UNVERIFIABLE module code
identity`. It finished building the expected inventory, including the
module-entry identity checks, in 112.1 s. It then stopped at `verify`, because
the committed `scripts/tests-inventory.json` measures
`4884da795bd46bc9e79638b1ddb871dfff2fb946`, not the current `origin/master`.
That staleness is the census's own result, owned by `x3b-tests-guard-rest`;
this checkpoint does not interpret it as census completeness or failure.

**Negative:** under the different patch release 3.12.3, the check exited 1 with
the identity message, as required, after 77.1 s. A system 3.12.x existed, so no
3.12.13 build was needed. The 3.12.13 archive was downloaded and its Sigstore
signature verified, but it was not built.

Neither run is the unavailable workflow command (H7503/H7505), so workflow
equivalence remains **unverified**.

## Evidence and cleanup

The following were kept as private receipts:

- download and integrity logs, plus the signature files;
- build log and receipt;
- the redacted full verbose log and the junit XML;
- the per-file count table (`per-module.tsv`) and the skip buckets;
- both census logs and receipts;
- both diagnostic logs and the tool scripts.

Each has a SHA-256 manifest. The full verbose log was redacted before
retention: `test_urllib2`'s environment-change warning prints the inherited
environment, which contains credentials. Only those two warning lines were
replaced. Selected receipt digests:

| Receipt | SHA-256 |
|---|---|
| `full.redacted.log` | `d6e7f10ef60e60d8689470c6c21543a73325570a755887d772fc4704d03b3a63` |
| `full.xml` | `ba20d0c1124ade60e3665d36859722e1e4d1470d241cbf5e7e68e3587ae0fb39` |
| `per-module.tsv` | `a116334cfd969db8825740c78dae95fcd8b63d30fbe1628efa2e7cca25cafe52` |
| `census-positive.log` | `2599b3a0fcb2f2bb7a27d67e45248e483f636c7edf32aa9fad7783d5088fd04e` |
| `census-negative.log` | `e160678630a081acc79576d1a9af35f5a3ef64db1338425966dbc556a037470d` |
| `build-3.12.log` | `af999e0cdf07e3b1ed26f199769387d1d1cb542a11ef1ad925bfcd72492e0bdf` |

H145 archival with `coord-evidence` was **not performed**: this session's GitHub
scope excludes the private coordination repository. The receipts exist only on
the ephemeral lane VM, and the lane result reports this.

The process checks found no surviving processes that referenced the owned
roots. Both temporary test directories were empty and were removed. No system
packages, services, startup files, checker, guard, pin, gate or budget was
changed.
