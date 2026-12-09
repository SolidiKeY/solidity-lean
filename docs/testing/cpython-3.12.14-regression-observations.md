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
  Python-3.12.14.tar.xz` and printed `OK: Python-3.12.14.tar.xz`, exit 0; the
  same check passed for 3.12.13. Limitation: the same command without
  `--offline` exited 1 because the proxy refused the TUF metadata host, so the
  verification used the trust root bundled with sigstore 4.6.0, not a freshly
  refreshed one.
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

This is a release-mode (`-O3`, `NDEBUG`, non-debug) build from the same
configure arguments as the pre-gate recipe. It is not PGO-optimized, and binary
reproducibility was not tested.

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
per-case skip elements total 1,630, fewer than the runner's 1,902. The earlier
r1207 reconciliation attributed such gaps to setup-level and subtest skips; this
run's difference was not reconciled case by case. Neither file alone is a
complete case-outcome inventory. [Appendix A](#appendix-a-per-file-counts) gives
per-file counts and [Appendix B](#appendix-b-within-file-skip-reasons) every
distinct XML skip reason.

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
They were bucketed by reason text with a heuristic that is not exact (for
example, TTY-related reasons fall into three buckets); Appendix B lists every
reason:

| Bucket | Cases | Examples |
|---|---:|---|
| Platform (Windows, macOS, BSD, Solaris, 32-bit) | 554 | `test requires a Windows-compatible system` (144) |
| Other (test design, or environment conditions the heuristic missed) | 372 | `test not appropriate for threads` (66); Lord Howe timezone, `SOURCE_DATE_EPOCH`, TTY stdin, TLSv1/1.1, `ip`/`ifconfig`, browser |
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
identity`. `inventory()` completed in 112.1 s, so every persisted module-entry
claim that reached `_credit_module_entry` passed its exact-version, operation,
frame-line and code-hash checks. How many claims reached that check was not
recorded; at this ref, current-revision claims are skipped before it and some
persisted rows can be skipped too. The run then stopped at `verify`, whose
completeness checks therefore never ran, because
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
the ephemeral lane VM, and the lane result reports this. The per-file counts
and skip reasons are therefore also copied into the appendices below.

An unredacted copy of the verbose log was deleted, not retained. The outer
launch commands and the system package version are recorded in the receipt
`commands-and-packages.txt`. The process checks found no surviving processes
that referenced the owned roots. Both temporary test directories were empty and were removed. No system
packages, services, startup files, checker, guard, pin, gate or budget was
changed.

## Appendix A: per-file counts

Generated from the runner log and junit XML (`per-module.tsv`). Pass counts are XML cases minus
failures, errors and skips; XML skip counts omit the skips the runner counts but XML does not record.
Whole-file skips have no XML suite (0 cases). Order is execution order.

| # | File | Runner | Cases | Pass | Fail | Err | Skip |
|---:|---|---|---:|---:|---:|---:|---:|
| 1 | `test_xml_etree_c` | passed | 219 | 216 | 0 | 0 | 3 |
| 2 | `test.test_gdb.test_cfunction` | skipped | 0 | 0 | 0 | 0 | 0 |
| 3 | `test.test_asyncio.test_proactor_events` | passed | 81 | 77 | 0 | 0 | 4 |
| 4 | `test_exception_variations` | passed | 30 | 30 | 0 | 0 | 0 |
| 5 | `test.test_asyncio.test_eager_task_factory` | passed | 44 | 44 | 0 | 0 | 0 |
| 6 | `test_dynamic` | passed | 11 | 11 | 0 | 0 | 0 |
| 7 | `test_dbm_gnu` | passed | 18 | 18 | 0 | 0 | 0 |
| 8 | `test_bigaddrspace` | passed | 6 | 0 | 0 | 0 | 6 |
| 9 | `test_weakset` | passed | 46 | 46 | 0 | 0 | 0 |
| 10 | `test.test_asyncio.test_selector_events` | passed | 123 | 123 | 0 | 0 | 0 |
| 11 | `test_shutil` | passed | 206 | 155 | 0 | 0 | 51 |
| 12 | `test_ipaddress` | passed | 210 | 210 | 0 | 0 | 0 |
| 13 | `test.test_asyncio.test_sslproto` | passed | 34 | 23 | 0 | 0 | 11 |
| 14 | `test_embed` | passed | 71 | 1 | 0 | 0 | 70 |
| 15 | `test_cmath` | passed | 33 | 33 | 0 | 0 | 0 |
| 16 | `test.test_asyncio.test_runners` | passed | 28 | 28 | 0 | 0 | 0 |
| 17 | `test_crashers` | passed | 1 | 0 | 0 | 0 | 1 |
| 18 | `test_asyncgen` | passed | 76 | 76 | 0 | 0 | 0 |
| 19 | `test_pstats` | passed | 9 | 9 | 0 | 0 | 0 |
| 20 | `test_select` | passed | 6 | 6 | 0 | 0 | 0 |
| 21 | `test_bufio` | passed | 4 | 4 | 0 | 0 | 0 |
| 22 | `test_keywordonlyarg` | passed | 11 | 11 | 0 | 0 | 0 |
| 23 | `test_dbm` | passed | 41 | 41 | 0 | 0 | 0 |
| 24 | `test_unicodedata` | passed | 31 | 30 | 0 | 0 | 1 |
| 25 | `test_unpack` | passed | 2 | 2 | 0 | 0 | 0 |
| 26 | `test__xxsubinterpreters` | passed | 69 | 66 | 0 | 0 | 3 |
| 27 | `test_perf_profiler` | passed | 8 | 6 | 0 | 0 | 2 |
| 28 | `test_except_star` | passed | 60 | 60 | 0 | 0 | 0 |
| 29 | `test_iter` | passed | 57 | 57 | 0 | 0 | 0 |
| 30 | `test_functools` | passed | 268 | 268 | 0 | 0 | 0 |
| 31 | `test_yield_from` | passed | 40 | 40 | 0 | 0 | 0 |
| 32 | `test_peg_generator` | passed | 4 | 0 | 0 | 0 | 4 |
| 33 | `test_httplib` | passed | 147 | 142 | 0 | 0 | 5 |
| 34 | `test_shelve` | passed | 350 | 350 | 0 | 0 | 0 |
| 35 | `test_sqlite3` | passed | 474 | 469 | 0 | 0 | 5 |
| 36 | `test_regrtest` | passed | 114 | 108 | 0 | 0 | 6 |
| 37 | `test_perfmaps` | passed | 1 | 1 | 0 | 0 | 0 |
| 38 | `test_turtle` | skipped | 0 | 0 | 0 | 0 | 0 |
| 39 | `test.test_asyncio.test_locks` | passed | 70 | 70 | 0 | 0 | 0 |
| 40 | `test.test_asyncio.test_threads` | passed | 6 | 6 | 0 | 0 | 0 |
| 41 | `test_opcodes` | passed | 8 | 8 | 0 | 0 | 0 |
| 42 | `test_posixpath` | passed | 87 | 85 | 0 | 0 | 2 |
| 43 | `test_fork1` | passed | 4 | 4 | 0 | 0 | 0 |
| 44 | `test__opcode` | passed | 3 | 3 | 0 | 0 | 0 |
| 45 | `test_tty` | passed | 4 | 4 | 0 | 0 | 0 |
| 46 | `test_urllib2` | failed (env changed) | 75 | 73 | 0 | 0 | 2 |
| 47 | `test_operator` | passed | 100 | 100 | 0 | 0 | 0 |
| 48 | `test_launcher` | skipped | 0 | 0 | 0 | 0 | 0 |
| 49 | `test_contextlib_async` | passed | 57 | 57 | 0 | 0 | 0 |
| 50 | `test_venv` | passed | 31 | 27 | 0 | 0 | 4 |
| 51 | `test_fstring` | passed | 85 | 85 | 0 | 0 | 0 |
| 52 | `test_getpath` | passed | 24 | 24 | 0 | 0 | 0 |
| 53 | `test_atexit` | passed | 6 | 6 | 0 | 0 | 0 |
| 54 | `test.test_inspect.test_inspect` | passed | 305 | 305 | 0 | 0 | 0 |
| 55 | `test_os` | passed | 344 | 284 | 0 | 0 | 60 |
| 56 | `test_pickletools` | passed | 166 | 164 | 0 | 0 | 2 |
| 57 | `test_userdict` | passed | 25 | 25 | 0 | 0 | 0 |
| 58 | `test_decimal` | passed | 719 | 706 | 0 | 0 | 13 |
| 59 | `test.test_asyncio.test_protocols` | passed | 5 | 5 | 0 | 0 | 0 |
| 60 | `test_picklebuffer` | passed | 9 | 9 | 0 | 0 | 0 |
| 61 | `test_syslog` | passed | 11 | 11 | 0 | 0 | 0 |
| 62 | `test_ensurepip` | passed | 30 | 30 | 0 | 0 | 0 |
| 63 | `test_pickle` | passed | 860 | 824 | 0 | 0 | 36 |
| 64 | `test_genericalias` | passed | 31 | 31 | 0 | 0 | 0 |
| 65 | `test.test_concurrent_futures.test_deadlock` | passed | 48 | 48 | 0 | 0 | 0 |
| 66 | `test_range` | passed | 28 | 28 | 0 | 0 | 0 |
| 67 | `test_colorsys` | passed | 7 | 7 | 0 | 0 | 0 |
| 68 | `test_symtable` | passed | 27 | 27 | 0 | 0 | 0 |
| 69 | `test_cprofile` | passed | 20 | 20 | 0 | 0 | 0 |
| 70 | `test_descrtut` | passed | 8 | 8 | 0 | 0 | 0 |
| 71 | `test_aifc` | passed | 140 | 140 | 0 | 0 | 0 |
| 72 | `test_plistlib` | passed | 58 | 56 | 0 | 0 | 2 |
| 73 | `test_sndhdr` | passed | 2 | 2 | 0 | 0 | 0 |
| 74 | `test_ast` | passed | 165 | 165 | 0 | 0 | 0 |
| 75 | `test_uu` | passed | 14 | 14 | 0 | 0 | 0 |
| 76 | `test_code` | passed | 34 | 34 | 0 | 0 | 0 |
| 77 | `test.test_asyncio.test_queues` | passed | 44 | 44 | 0 | 0 | 0 |
| 78 | `test_errno` | passed | 3 | 3 | 0 | 0 | 0 |
| 79 | `test_keyword` | passed | 11 | 11 | 0 | 0 | 0 |
| 80 | `test_py_compile` | passed | 32 | 30 | 0 | 0 | 2 |
| 81 | `test_linecache` | passed | 26 | 26 | 0 | 0 | 0 |
| 82 | `test_c_locale_coercion` | passed | 8 | 7 | 0 | 0 | 1 |
| 83 | `test_tarfile` | passed | 630 | 622 | 0 | 0 | 8 |
| 84 | `test_funcattrs` | passed | 33 | 33 | 0 | 0 | 0 |
| 85 | `test_unicode_identifiers` | passed | 3 | 3 | 0 | 0 | 0 |
| 86 | `test.test_multiprocessing_forkserver.test_misc` | passed | 65 | 60 | 0 | 0 | 5 |
| 87 | `test_codeop` | passed | 9 | 9 | 0 | 0 | 0 |
| 88 | `test_codecencodings_jp` | passed | 126 | 126 | 0 | 0 | 0 |
| 89 | `test.test_asyncio.test_taskgroups` | passed | 86 | 86 | 0 | 0 | 0 |
| 90 | `test_gc` | passed | 47 | 46 | 0 | 0 | 1 |
| 91 | `test_ntpath` | passed | 93 | 73 | 0 | 0 | 20 |
| 92 | `test_grammar` | passed | 79 | 79 | 0 | 0 | 0 |
| 93 | `test_shlex` | passed | 18 | 18 | 0 | 0 | 0 |
| 94 | `test_zipapp` | passed | 32 | 32 | 0 | 0 | 0 |
| 95 | `test_audioop` | passed | 31 | 31 | 0 | 0 | 0 |
| 96 | `test_string_literals` | passed | 20 | 20 | 0 | 0 | 0 |
| 97 | `test_modulefinder` | passed | 17 | 17 | 0 | 0 | 0 |
| 98 | `test_audit` | passed | 24 | 21 | 0 | 0 | 3 |
| 99 | `test_codecmaps_jp` | passed | 15 | 0 | 0 | 0 | 15 |
| 100 | `test_hash` | passed | 30 | 30 | 0 | 0 | 0 |
| 101 | `test_ftplib` | passed | 96 | 91 | 0 | 0 | 5 |
| 102 | `test_unparse` | passed | 69 | 69 | 0 | 0 | 0 |
| 103 | `test_syntax` | passed | 38 | 38 | 0 | 0 | 0 |
| 104 | `test_re` | passed | 164 | 161 | 0 | 0 | 3 |
| 105 | `test.test_gdb.test_misc` | skipped | 0 | 0 | 0 | 0 | 0 |
| 106 | `test_resource` | passed | 11 | 11 | 0 | 0 | 0 |
| 107 | `test_isinstance` | passed | 23 | 23 | 0 | 0 | 0 |
| 108 | `test_textwrap` | passed | 66 | 66 | 0 | 0 | 0 |
| 109 | `test_pprint` | passed | 44 | 44 | 0 | 0 | 0 |
| 110 | `test_lib2to3` | passed | 671 | 671 | 0 | 0 | 0 |
| 111 | `test.test_concurrent_futures.test_process_pool` | passed | 63 | 57 | 0 | 0 | 6 |
| 112 | `test_cmd` | passed | 3 | 3 | 0 | 0 | 0 |
| 113 | `test_cmd_line` | failed (1 failure) | 55 | 52 | 1 | 0 | 2 |
| 114 | `test_capi` | passed | 678 | 663 | 0 | 0 | 15 |
| 115 | `test_compiler_assemble` | passed | 1 | 1 | 0 | 0 | 0 |
| 116 | `test_msilib` | skipped | 0 | 0 | 0 | 0 | 0 |
| 117 | `test_decorators` | passed | 18 | 18 | 0 | 0 | 0 |
| 118 | `test_codecmaps_tw` | passed | 6 | 0 | 0 | 0 | 6 |
| 119 | `test_queue` | passed | 54 | 54 | 0 | 0 | 0 |
| 120 | `test_copy` | passed | 76 | 76 | 0 | 0 | 0 |
| 121 | `test_stat` | passed | 16 | 14 | 0 | 0 | 2 |
| 122 | `test_codecs` | passed | 276 | 262 | 0 | 0 | 14 |
| 123 | `test_multibytecodec` | passed | 36 | 36 | 0 | 0 | 0 |
| 124 | `test_timeit` | passed | 41 | 41 | 0 | 0 | 0 |
| 125 | `test_dis` | passed | 120 | 120 | 0 | 0 | 0 |
| 126 | `test_threadedtempfile` | passed | 1 | 1 | 0 | 0 | 0 |
| 127 | `test_gzip` | passed | 71 | 71 | 0 | 0 | 0 |
| 128 | `test_robotparser` | passed | 60 | 60 | 0 | 0 | 0 |
| 129 | `test_memoryio` | passed | 170 | 170 | 0 | 0 | 0 |
| 130 | `test_setcomps` | passed | 2 | 2 | 0 | 0 | 0 |
| 131 | `test_dict_version` | passed | 22 | 22 | 0 | 0 | 0 |
| 132 | `test_largefile` | passed | 16 | 12 | 0 | 0 | 4 |
| 133 | `test_smtplib` | passed | 82 | 82 | 0 | 0 | 0 |
| 134 | `test_file_eintr` | passed | 18 | 18 | 0 | 0 | 0 |
| 135 | `test_getopt` | passed | 9 | 8 | 0 | 0 | 1 |
| 136 | `test_global` | passed | 4 | 4 | 0 | 0 | 0 |
| 137 | `test.test_asyncio.test_sendfile` | passed | 60 | 60 | 0 | 0 | 0 |
| 138 | `test_tomllib` | passed | 14 | 14 | 0 | 0 | 0 |
| 139 | `test_socket` | failed (2 errors) (40.1 sec) | 732 | 466 | 0 | 1 | 265 |
| 140 | `test_pty` | passed | 6 | 6 | 0 | 0 | 0 |
| 141 | `test_subprocess` | passed | 341 | 303 | 0 | 0 | 38 |
| 142 | `test_email` | passed | 1739 | 1738 | 0 | 0 | 1 |
| 143 | `test_strptime` | passed | 56 | 46 | 0 | 0 | 10 |
| 144 | `test.test_asyncio.test_base_events` | passed | 110 | 107 | 0 | 0 | 3 |
| 145 | `test_dictcomps` | passed | 10 | 10 | 0 | 0 | 0 |
| 146 | `test_netrc` | passed | 22 | 22 | 0 | 0 | 0 |
| 147 | `test_minidom` | passed | 131 | 131 | 0 | 0 | 0 |
| 148 | `test_xmlrpc` | passed | 93 | 93 | 0 | 0 | 0 |
| 149 | `test.test_multiprocessing_forkserver.test_threads` | passed | 103 | 78 | 0 | 0 | 25 |
| 150 | `test_structseq` | passed | 18 | 18 | 0 | 0 | 0 |
| 151 | `test.test_asyncio.test_events` | passed | 259 | 253 | 0 | 0 | 6 |
| 152 | `test_multiprocessing_main_handling` | passed | 39 | 39 | 0 | 0 | 0 |
| 153 | `test_hmac` | passed | 28 | 27 | 0 | 0 | 1 |
| 154 | `test_fileutils` | passed | 1 | 1 | 0 | 0 | 0 |
| 155 | `test_codecencodings_kr` | passed | 54 | 54 | 0 | 0 | 0 |
| 156 | `test_userstring` | passed | 62 | 61 | 0 | 0 | 1 |
| 157 | `test.test_future_stmt.test_future_multiple_imports` | passed | 1 | 1 | 0 | 0 | 0 |
| 158 | `test_logging` | passed | 260 | 255 | 0 | 0 | 5 |
| 159 | `test_poplib` | passed | 71 | 71 | 0 | 0 | 0 |
| 160 | `test_configparser` | passed | 371 | 366 | 0 | 0 | 5 |
| 161 | `test_clinic` | skipped | 0 | 0 | 0 | 0 | 0 |
| 162 | `test_unpack_ex` | passed | 1 | 1 | 0 | 0 | 0 |
| 163 | `test_pwd` | passed | 3 | 3 | 0 | 0 | 0 |
| 164 | `test_repl` | passed | 6 | 6 | 0 | 0 | 0 |
| 165 | `test_json` | passed | 180 | 179 | 0 | 0 | 1 |
| 166 | `test_set` | passed | 625 | 623 | 0 | 0 | 2 |
| 167 | `test_buffer` | passed | 90 | 90 | 0 | 0 | 0 |
| 168 | `test_fractions` | passed | 44 | 44 | 0 | 0 | 0 |
| 169 | `test_asdl_parser` | skipped | 0 | 0 | 0 | 0 | 0 |
| 170 | `test_ordered_dict` | passed | 295 | 295 | 0 | 0 | 0 |
| 171 | `test_nis` | skipped | 0 | 0 | 0 | 0 | 0 |
| 172 | `test_ctypes` | passed | 524 | 443 | 0 | 0 | 81 |
| 173 | `test_ioctl` | skipped | 0 | 0 | 0 | 0 | 0 |
| 174 | `test_string` | passed | 38 | 38 | 0 | 0 | 0 |
| 175 | `test_tabnanny` | passed | 20 | 20 | 0 | 0 | 0 |
| 176 | `test_richcmp` | passed | 11 | 11 | 0 | 0 | 0 |
| 177 | `test_cgi` | passed | 23 | 23 | 0 | 0 | 0 |
| 178 | `test_epoll` | passed | 10 | 10 | 0 | 0 | 0 |
| 179 | `test_exception_hierarchy` | passed | 16 | 15 | 0 | 0 | 1 |
| 180 | `test_codecencodings_hk` | passed | 18 | 18 | 0 | 0 | 0 |
| 181 | `test_profile` | passed | 6 | 6 | 0 | 0 | 0 |
| 182 | `test_listcomps` | passed | 59 | 59 | 0 | 0 | 0 |
| 183 | `test_builtin` | passed | 130 | 123 | 0 | 0 | 7 |
| 184 | `test_with` | passed | 51 | 51 | 0 | 0 | 0 |
| 185 | `test.test_asyncio.test_unix_events` | passed | 125 | 125 | 0 | 0 | 0 |
| 186 | `test_urllib_response` | passed | 4 | 4 | 0 | 0 | 0 |
| 187 | `test_csv` | passed | 132 | 127 | 0 | 0 | 5 |
| 188 | `test_class` | passed | 20 | 20 | 0 | 0 | 0 |
| 189 | `test.test_asyncio.test_timeouts` | passed | 32 | 32 | 0 | 0 | 0 |
| 190 | `test.test_concurrent_futures.test_future` | passed | 20 | 20 | 0 | 0 | 0 |
| 191 | `test_glob` | passed | 18 | 15 | 0 | 0 | 3 |
| 192 | `test_deque` | passed | 79 | 78 | 0 | 0 | 1 |
| 193 | `test_winreg` | skipped | 0 | 0 | 0 | 0 | 0 |
| 194 | `test_openpty` | passed | 1 | 1 | 0 | 0 | 0 |
| 195 | `test_xml_etree` | passed | 201 | 199 | 0 | 0 | 2 |
| 196 | `test_urllib2net` | passed | 15 | 1 | 0 | 0 | 14 |
| 197 | `test.test_multiprocessing_forkserver.test_manager` | passed | 77 | 66 | 0 | 0 | 11 |
| 198 | `test.test_asyncio.test_subprocess` | passed | 141 | 141 | 0 | 0 | 0 |
| 199 | `test_struct` | passed | 38 | 38 | 0 | 0 | 0 |
| 200 | `test_socketserver` | passed | 27 | 27 | 0 | 0 | 0 |
| 201 | `test_codecencodings_cn` | passed | 72 | 70 | 0 | 0 | 2 |
| 202 | `test_sys` | passed | 74 | 68 | 0 | 0 | 6 |
| 203 | `test_typing` | passed | 636 | 635 | 0 | 0 | 1 |
| 204 | `test.test_multiprocessing_fork.test_threads` | passed | 103 | 78 | 0 | 0 | 25 |
| 205 | `test_genericpath` | passed | 24 | 24 | 0 | 0 | 0 |
| 206 | `test_wait3` | passed | 3 | 3 | 0 | 0 | 0 |
| 207 | `test_zipfile64` | passed | 4 | 4 | 0 | 0 | 0 |
| 208 | `test_complex` | passed | 35 | 35 | 0 | 0 | 0 |
| 209 | `test.test_asyncio.test_buffered_proto` | passed | 2 | 1 | 0 | 0 | 1 |
| 210 | `test_enum` | passed | 1072 | 1067 | 0 | 0 | 5 |
| 211 | `test_print` | passed | 10 | 10 | 0 | 0 | 0 |
| 212 | `test.test_multiprocessing_spawn.test_processes` | passed | 152 | 149 | 0 | 0 | 3 |
| 213 | `test_type_params` | passed | 90 | 90 | 0 | 0 | 0 |
| 214 | `test_ttk` | skipped | 0 | 0 | 0 | 0 | 0 |
| 215 | `test_http_cookiejar` | passed | 77 | 77 | 0 | 0 | 0 |
| 216 | `test_winconsoleio` | skipped | 0 | 0 | 0 | 0 | 0 |
| 217 | `test_typechecks` | passed | 6 | 6 | 0 | 0 | 0 |
| 218 | `test_xml_dom_xmlbuilder` | passed | 4 | 4 | 0 | 0 | 0 |
| 219 | `test_pipes` | passed | 14 | 14 | 0 | 0 | 0 |
| 220 | `test_locale` | passed | 39 | 38 | 0 | 0 | 1 |
| 221 | `test_webbrowser` | passed | 48 | 41 | 0 | 0 | 7 |
| 222 | `test_type_annotations` | passed | 10 | 10 | 0 | 0 | 0 |
| 223 | `test_sax` | passed | 185 | 185 | 0 | 0 | 0 |
| 224 | `test.test_gdb.test_cfunction_full` | skipped | 0 | 0 | 0 | 0 | 0 |
| 225 | `test_imaplib` | passed | 102 | 96 | 0 | 0 | 6 |
| 226 | `test_ucn` | passed | 14 | 12 | 0 | 0 | 2 |
| 227 | `test_site` | failed (1 error) | 35 | 30 | 0 | 1 | 4 |
| 228 | `test_urlparse` | passed | 76 | 76 | 0 | 0 | 0 |
| 229 | `test_datetime` | passed | 3530 | 3502 | 0 | 0 | 28 |
| 230 | `test_patma` | passed | 312 | 312 | 0 | 0 | 0 |
| 231 | `test_call` | passed | 181 | 181 | 0 | 0 | 0 |
| 232 | `test_warnings` | passed | 147 | 147 | 0 | 0 | 0 |
| 233 | `test_traceback` | passed | 279 | 279 | 0 | 0 | 0 |
| 234 | `test_cgitb` | passed | 6 | 6 | 0 | 0 | 0 |
| 235 | `test_index` | passed | 55 | 55 | 0 | 0 | 0 |
| 236 | `test_raise` | passed | 36 | 36 | 0 | 0 | 0 |
| 237 | `test.test_concurrent_futures.test_thread_pool` | passed | 16 | 16 | 0 | 0 | 0 |
| 238 | `test_nntplib` | passed | 71 | 71 | 0 | 0 | 0 |
| 239 | `test_winapi` | skipped | 0 | 0 | 0 | 0 | 0 |
| 240 | `test___all__` | passed | 1 | 1 | 0 | 0 | 0 |
| 241 | `test_pep646_syntax` | passed | 1 | 1 | 0 | 0 | 0 |
| 242 | `test.test_asyncio.test_futures2` | passed | 7 | 7 | 0 | 0 | 0 |
| 243 | `test_fileinput` | passed | 57 | 57 | 0 | 0 | 0 |
| 244 | `test_compileall` | passed | 143 | 141 | 0 | 0 | 2 |
| 245 | `test_source_encoding` | passed | 44 | 44 | 0 | 0 | 0 |
| 246 | `test_trace` | passed | 27 | 27 | 0 | 0 | 0 |
| 247 | `test.test_concurrent_futures.test_shutdown` | passed | 47 | 44 | 0 | 0 | 3 |
| 248 | `test_signal` | passed | 57 | 53 | 0 | 0 | 4 |
| 249 | `test_xmlrpc_net` | passed | 1 | 0 | 0 | 0 | 1 |
| 250 | `test_type_comments` | passed | 16 | 16 | 0 | 0 | 0 |
| 251 | `test_kqueue` | skipped | 0 | 0 | 0 | 0 | 0 |
| 252 | `test.test_concurrent_futures.test_as_completed` | passed | 20 | 20 | 0 | 0 | 0 |
| 253 | `test_codecmaps_cn` | passed | 9 | 0 | 0 | 0 | 9 |
| 254 | `test_bdb` | passed | 35 | 35 | 0 | 0 | 0 |
| 255 | `test.test_gdb.test_pretty_print` | skipped | 0 | 0 | 0 | 0 | 0 |
| 256 | `test_tkinter` | skipped | 0 | 0 | 0 | 0 | 0 |
| 257 | `test_frozen` | passed | 3 | 3 | 0 | 0 | 0 |
| 258 | `test_context` | passed | 44 | 44 | 0 | 0 | 0 |
| 259 | `test_mimetypes` | passed | 23 | 21 | 0 | 0 | 2 |
| 260 | `test_copyreg` | passed | 6 | 6 | 0 | 0 | 0 |
| 261 | `test_devpoll` | skipped | 0 | 0 | 0 | 0 | 0 |
| 262 | `test_dynamicclassattribute` | passed | 12 | 11 | 0 | 0 | 1 |
| 263 | `test_wmi` | skipped | 0 | 0 | 0 | 0 | 0 |
| 264 | `test.test_future_stmt.test_future` | passed | 23 | 23 | 0 | 0 | 0 |
| 265 | `test_abc` | passed | 72 | 72 | 0 | 0 | 0 |
| 266 | `test_positional_only_arg` | passed | 28 | 28 | 0 | 0 | 0 |
| 267 | `test_startfile` | skipped | 0 | 0 | 0 | 0 | 0 |
| 268 | `test_import` | passed | 104 | 101 | 0 | 0 | 3 |
| 269 | `test_tracemalloc` | passed | 51 | 51 | 0 | 0 | 0 |
| 270 | `test_bytes` | passed | 292 | 287 | 0 | 0 | 5 |
| 271 | `test_secrets` | passed | 11 | 11 | 0 | 0 | 0 |
| 272 | `test_idle` | skipped | 0 | 0 | 0 | 0 | 0 |
| 273 | `test.test_concurrent_futures.test_wait` | passed | 33 | 33 | 0 | 0 | 0 |
| 274 | `test_dbm_dumb` | passed | 24 | 24 | 0 | 0 | 0 |
| 275 | `test_strtod` | passed | 9 | 8 | 0 | 0 | 1 |
| 276 | `test.test_asyncio.test_windows_utils` | skipped | 0 | 0 | 0 | 0 | 0 |
| 277 | `test.test_asyncio.test_pep492` | passed | 11 | 11 | 0 | 0 | 0 |
| 278 | `test_stringprep` | passed | 1 | 1 | 0 | 0 | 0 |
| 279 | `test_reprlib` | passed | 31 | 29 | 0 | 0 | 2 |
| 280 | `test_xxtestfuzz` | passed | 1 | 1 | 0 | 0 | 0 |
| 281 | `test_array` | passed | 814 | 814 | 0 | 0 | 0 |
| 282 | `test_dtrace` | passed | 0 | 0 | 0 | 0 | 0 |
| 283 | `test_dataclasses` | passed | 244 | 244 | 0 | 0 | 0 |
| 284 | `test_abstract_numbers` | passed | 7 | 7 | 0 | 0 | 0 |
| 285 | `test_xdrlib` | passed | 6 | 6 | 0 | 0 | 0 |
| 286 | `test_eintr` | passed | 1 | 1 | 0 | 0 | 0 |
| 287 | `test_tcl` | skipped | 0 | 0 | 0 | 0 | 0 |
| 288 | `test.test_future_stmt.test_future_single_import` | passed | 3 | 3 | 0 | 0 | 0 |
| 289 | `test_exceptions` | passed | 101 | 99 | 0 | 0 | 2 |
| 290 | `test_marshal` | passed | 64 | 57 | 0 | 0 | 7 |
| 291 | `test_zipimport` | passed | 73 | 73 | 0 | 0 | 0 |
| 292 | `test__osx_support` | passed | 16 | 0 | 0 | 0 | 16 |
| 293 | `test_strftime` | passed | 4 | 4 | 0 | 0 | 0 |
| 294 | `test__xxinterpchannels` | passed | 61 | 58 | 0 | 0 | 3 |
| 295 | `test_descr` | passed | 154 | 152 | 0 | 0 | 2 |
| 296 | `test_genexps` | passed | 1 | 1 | 0 | 0 | 0 |
| 297 | `test_numeric_tower` | passed | 9 | 9 | 0 | 0 | 0 |
| 298 | `test_longexp` | passed | 1 | 1 | 0 | 0 | 0 |
| 299 | `test_random` | passed | 101 | 101 | 0 | 0 | 0 |
| 300 | `test_statistics` | passed | 371 | 371 | 0 | 0 | 0 |
| 301 | `test_grp` | passed | 4 | 4 | 0 | 0 | 0 |
| 302 | `test_scope` | passed | 41 | 41 | 0 | 0 | 0 |
| 303 | `test_contains` | passed | 4 | 4 | 0 | 0 | 0 |
| 304 | `test_univnewlines` | passed | 34 | 34 | 0 | 0 | 0 |
| 305 | `test_zipfile` | passed | 339 | 336 | 0 | 0 | 3 |
| 306 | `test_docxmlrpc` | passed | 9 | 9 | 0 | 0 | 0 |
| 307 | `test_float` | passed | 50 | 49 | 0 | 0 | 1 |
| 308 | `test_rlcompleter` | passed | 8 | 8 | 0 | 0 | 0 |
| 309 | `test_smtpnet` | passed | 5 | 0 | 0 | 0 | 5 |
| 310 | `test_contextlib` | passed | 90 | 90 | 0 | 0 | 0 |
| 311 | `test_bool` | passed | 31 | 31 | 0 | 0 | 0 |
| 312 | `test_platform` | passed | 32 | 28 | 0 | 0 | 4 |
| 313 | `test_codecmaps_kr` | passed | 9 | 0 | 0 | 0 | 9 |
| 314 | `test_cext` | passed | 5 | 5 | 0 | 0 | 0 |
| 315 | `test_doctest` | passed | 68 | 68 | 0 | 0 | 0 |
| 316 | `test_pulldom` | passed | 11 | 11 | 0 | 0 | 0 |
| 317 | `test_math_property` | passed | 2 | 0 | 0 | 0 | 2 |
| 318 | `test_utf8_mode` | passed | 12 | 11 | 0 | 0 | 1 |
| 319 | `test_tix` | skipped | 0 | 0 | 0 | 0 | 0 |
| 320 | `test_tuple` | passed | 36 | 36 | 0 | 0 | 0 |
| 321 | `test_list` | passed | 61 | 61 | 0 | 0 | 0 |
| 322 | `test.test_future_stmt.test_future_flags` | passed | 2 | 2 | 0 | 0 | 0 |
| 323 | `test.test_asyncio.test_tasks` | passed | 953 | 952 | 0 | 0 | 1 |
| 324 | `test_graphlib` | passed | 15 | 15 | 0 | 0 | 0 |
| 325 | `test_poll` | passed | 7 | 7 | 0 | 0 | 0 |
| 326 | `test_utf8source` | passed | 3 | 3 | 0 | 0 | 0 |
| 327 | `test_httpservers` | passed | 78 | 62 | 0 | 0 | 16 |
| 328 | `test_file` | passed | 34 | 32 | 0 | 0 | 2 |
| 329 | `test_metaclass` | passed | 1 | 1 | 0 | 0 | 0 |
| 330 | `test_genericclass` | passed | 22 | 22 | 0 | 0 | 0 |
| 331 | `test_selectors` | passed | 121 | 79 | 0 | 0 | 42 |
| 332 | `test_calendar` | passed | 75 | 74 | 0 | 0 | 1 |
| 333 | `test.test_multiprocessing_spawn.test_manager` | passed | 77 | 66 | 0 | 0 | 11 |
| 334 | `test_fileio` | passed | 93 | 93 | 0 | 0 | 0 |
| 335 | `test_pkg` | passed | 8 | 8 | 0 | 0 | 0 |
| 336 | `test_sys_setprofile` | passed | 29 | 29 | 0 | 0 | 0 |
| 337 | `test_dict` | passed | 112 | 112 | 0 | 0 | 0 |
| 338 | `test_http_cookies` | passed | 32 | 32 | 0 | 0 | 0 |
| 339 | `test_threading` | passed | 208 | 206 | 0 | 0 | 2 |
| 340 | `test.test_asyncio.test_waitfor` | passed | 19 | 19 | 0 | 0 | 0 |
| 341 | `test.test_multiprocessing_spawn.test_misc` | passed | 65 | 63 | 0 | 0 | 2 |
| 342 | `test_optparse` | passed | 153 | 152 | 0 | 0 | 1 |
| 343 | `test_cmd_line_script` | passed | 47 | 47 | 0 | 0 | 0 |
| 344 | `test_tools` | passed | 6 | 1 | 0 | 0 | 5 |
| 345 | `test_iterlen` | passed | 22 | 22 | 0 | 0 | 0 |
| 346 | `test.test_asyncio.test_ssl` | passed | 23 | 23 | 0 | 0 | 0 |
| 347 | `test_charmapcodec` | passed | 4 | 4 | 0 | 0 | 0 |
| 348 | `test_slice` | passed | 11 | 11 | 0 | 0 | 0 |
| 349 | `test.test_multiprocessing_spawn.test_threads` | passed | 103 | 78 | 0 | 0 | 25 |
| 350 | `test_int` | passed | 45 | 45 | 0 | 0 | 0 |
| 351 | `test.test_asyncio.test_streams` | passed | 69 | 69 | 0 | 0 | 0 |
| 352 | `test_uuid` | passed | 72 | 56 | 0 | 0 | 16 |
| 353 | `test_stable_abi_ctypes` | passed | 3 | 2 | 0 | 0 | 1 |
| 354 | `test_zlib` | passed | 76 | 74 | 0 | 0 | 2 |
| 355 | `test.test_future_stmt.test_future_multiple_features` | passed | 2 | 2 | 0 | 0 | 0 |
| 356 | `test_types` | passed | 116 | 115 | 0 | 0 | 1 |
| 357 | `test_hashlib` | passed | 78 | 68 | 0 | 0 | 10 |
| 358 | `test_math` | passed | 79 | 79 | 0 | 0 | 0 |
| 359 | `test_super` | passed | 35 | 35 | 0 | 0 | 0 |
| 360 | `test_crypt` | passed | 8 | 7 | 0 | 0 | 1 |
| 361 | `test_monitoring` | passed | 66 | 66 | 0 | 0 | 0 |
| 362 | `test_dbm_ndbm` | passed | 15 | 15 | 0 | 0 | 0 |
| 363 | `test_xxlimited` | passed | 16 | 16 | 0 | 0 | 0 |
| 364 | `test.test_multiprocessing_fork.test_processes` | passed | 150 | 147 | 0 | 0 | 3 |
| 365 | `test_fnmatch` | passed | 17 | 17 | 0 | 0 | 0 |
| 366 | `test_weakref` | passed | 133 | 133 | 0 | 0 | 0 |
| 367 | `test_htmlparser` | passed | 65 | 65 | 0 | 0 | 0 |
| 368 | `test_compiler_codegen` | passed | 2 | 2 | 0 | 0 | 0 |
| 369 | `test_pkgutil` | passed | 28 | 28 | 0 | 0 | 0 |
| 370 | `test_getpass` | passed | 14 | 14 | 0 | 0 | 0 |
| 371 | `test_urllib` | failed (2 failures) | 103 | 99 | 2 | 0 | 2 |
| 372 | `test_bigmem` | passed | 165 | 165 | 0 | 0 | 0 |
| 373 | `test_heapq` | passed | 51 | 51 | 0 | 0 | 0 |
| 374 | `test.test_multiprocessing_fork.test_misc` | passed | 65 | 59 | 0 | 0 | 6 |
| 375 | `test__locale` | passed | 6 | 0 | 0 | 0 | 6 |
| 376 | `test_imghdr` | passed | 11 | 11 | 0 | 0 | 0 |
| 377 | `test_script_helper` | passed | 10 | 10 | 0 | 0 | 0 |
| 378 | `test_time` | passed | 62 | 60 | 0 | 0 | 2 |
| 379 | `test_quopri` | passed | 11 | 11 | 0 | 0 | 0 |
| 380 | `test_compile` | passed | 151 | 151 | 0 | 0 | 0 |
| 381 | `test_sched` | passed | 11 | 11 | 0 | 0 | 0 |
| 382 | `test_codecencodings_iso2022` | passed | 90 | 89 | 0 | 0 | 1 |
| 383 | `test_unary` | passed | 6 | 6 | 0 | 0 | 0 |
| 384 | `test_unicode` | passed | 135 | 129 | 0 | 0 | 6 |
| 385 | `test.test_asyncio.test_server` | passed | 5 | 4 | 0 | 0 | 1 |
| 386 | `test_unittest` | passed | 1046 | 1044 | 0 | 0 | 2 |
| 387 | `test_winsound` | skipped | 0 | 0 | 0 | 0 | 0 |
| 388 | `test_lzma` | passed | 121 | 120 | 0 | 0 | 1 |
| 389 | `test_unicode_file_functions` | passed | 30 | 30 | 0 | 0 | 0 |
| 390 | `test_threadsignals` | passed | 6 | 6 | 0 | 0 | 0 |
| 391 | `test_spwd` | passed | 3 | 2 | 0 | 0 | 1 |
| 392 | `test_zoneinfo` | passed | 187 | 161 | 0 | 0 | 26 |
| 393 | `test_pow` | passed | 7 | 7 | 0 | 0 | 0 |
| 394 | `test_sundry` | passed | 1 | 1 | 0 | 0 | 0 |
| 395 | `test_property` | passed | 32 | 30 | 0 | 0 | 2 |
| 396 | `test_opcache` | passed | 27 | 27 | 0 | 0 | 0 |
| 397 | `test.test_asyncio.test_staggered` | passed | 7 | 7 | 0 | 0 | 0 |
| 398 | `test_interpreters` | passed | 79 | 69 | 0 | 0 | 10 |
| 399 | `test_wait4` | passed | 2 | 2 | 0 | 0 | 0 |
| 400 | `test_long` | passed | 44 | 42 | 0 | 0 | 2 |
| 401 | `test_wsgiref` | passed | 37 | 37 | 0 | 0 | 0 |
| 402 | `test.test_asyncio.test_context` | passed | 1 | 1 | 0 | 0 | 0 |
| 403 | `test_osx_env` | passed | 1 | 0 | 0 | 0 | 1 |
| 404 | `test_code_module` | passed | 16 | 16 | 0 | 0 | 0 |
| 405 | `test_binop` | passed | 12 | 12 | 0 | 0 | 0 |
| 406 | `test_thread` | passed | 24 | 24 | 0 | 0 | 0 |
| 407 | `test_pyexpat` | passed | 70 | 70 | 0 | 0 | 0 |
| 408 | `test_urllibnet` | passed | 12 | 1 | 0 | 0 | 11 |
| 409 | `test_collections` | passed | 114 | 114 | 0 | 0 | 0 |
| 410 | `test_ssl` | passed | 183 | 167 | 0 | 0 | 16 |
| 411 | `test_sys_settrace` | passed | 443 | 443 | 0 | 0 | 0 |
| 412 | `test_pdb` | passed | 88 | 88 | 0 | 0 | 0 |
| 413 | `test_subclassinit` | passed | 17 | 17 | 0 | 0 | 0 |
| 414 | `test_itertools` | passed | 141 | 137 | 0 | 0 | 4 |
| 415 | `test_mailbox` | passed | 367 | 367 | 0 | 0 | 0 |
| 416 | `test_frame` | passed | 20 | 20 | 0 | 0 | 0 |
| 417 | `test_timeout` | passed | 14 | 8 | 0 | 0 | 6 |
| 418 | `test.test_asyncio.test_sock_lowlevel` | passed | 42 | 42 | 0 | 0 | 0 |
| 419 | `test.test_pydoc.test_pydoc` | passed | 97 | 94 | 0 | 0 | 3 |
| 420 | `test_cppext` | passed | 5 | 4 | 0 | 0 | 1 |
| 421 | `test_base64` | passed | 35 | 35 | 0 | 0 | 0 |
| 422 | `test.test_asyncio.test_windows_events` | skipped | 0 | 0 | 0 | 0 | 0 |
| 423 | `test_binascii` | passed | 73 | 72 | 0 | 0 | 1 |
| 424 | `test.test_concurrent_futures.test_init` | passed | 8 | 8 | 0 | 0 | 0 |
| 425 | `test_lltrace` | passed | 3 | 0 | 0 | 0 | 3 |
| 426 | `test_defaultdict` | passed | 11 | 11 | 0 | 0 | 0 |
| 427 | `test_eof` | passed | 6 | 6 | 0 | 0 | 0 |
| 428 | `test_fcntl` | passed | 11 | 10 | 0 | 0 | 1 |
| 429 | `test.test_asyncio.test_futures` | passed | 181 | 181 | 0 | 0 | 0 |
| 430 | `test_curses` | passed | 79 | 77 | 0 | 0 | 2 |
| 431 | `test_module` | passed | 39 | 39 | 0 | 0 | 0 |
| 432 | `test_pathlib` | passed | 609 | 461 | 0 | 0 | 148 |
| 433 | `test_coroutines` | passed | 97 | 97 | 0 | 0 | 0 |
| 434 | `test_telnetlib` | passed | 19 | 19 | 0 | 0 | 0 |
| 435 | `test_urllib2_localnet` | passed | 23 | 23 | 0 | 0 | 0 |
| 436 | `test_importlib` | passed | 1277 | 1264 | 0 | 0 | 13 |
| 437 | `test_argparse` | passed | 1784 | 1735 | 0 | 0 | 49 |
| 438 | `test_dictviews` | passed | 16 | 16 | 0 | 0 | 0 |
| 439 | `test_tempfile` | passed | 118 | 110 | 0 | 0 | 8 |
| 440 | `test_wave` | passed | 110 | 110 | 0 | 0 | 0 |
| 441 | `test_exception_group` | passed | 50 | 50 | 0 | 0 | 0 |
| 442 | `test_mmap` | passed | 46 | 38 | 0 | 0 | 8 |
| 443 | `test_bisect` | passed | 46 | 46 | 0 | 0 | 0 |
| 444 | `test_popen` | passed | 5 | 5 | 0 | 0 | 0 |
| 445 | `test_int_literal` | passed | 6 | 6 | 0 | 0 | 0 |
| 446 | `test_generators` | passed | 41 | 41 | 0 | 0 | 0 |
| 447 | `test_compare` | passed | 16 | 16 | 0 | 0 | 0 |
| 448 | `test_codecmaps_hk` | passed | 3 | 0 | 0 | 0 | 3 |
| 449 | `test_memoryview` | passed | 144 | 126 | 0 | 0 | 18 |
| 450 | `test_support` | passed | 49 | 48 | 0 | 0 | 1 |
| 451 | `test.test_gdb.test_backtrace` | skipped | 0 | 0 | 0 | 0 | 0 |
| 452 | `test_termios` | passed | 18 | 18 | 0 | 0 | 0 |
| 453 | `test_enumerate` | passed | 92 | 92 | 0 | 0 | 0 |
| 454 | `test_named_expressions` | passed | 74 | 74 | 0 | 0 | 0 |
| 455 | `test_faulthandler` | passed | 45 | 41 | 0 | 0 | 4 |
| 456 | `test.test_multiprocessing_forkserver.test_processes` | passed | 152 | 152 | 0 | 0 | 0 |
| 457 | `test_difflib` | passed | 51 | 51 | 0 | 0 | 0 |
| 458 | `test_ttk_textonly` | skipped | 0 | 0 | 0 | 0 | 0 |
| 459 | `test_tokenize` | passed | 110 | 110 | 0 | 0 | 0 |
| 460 | `test_extcall` | passed | 1 | 1 | 0 | 0 | 0 |
| 461 | `test_sysconfig` | passed | 28 | 26 | 0 | 0 | 2 |
| 462 | `test_codeccallbacks` | passed | 40 | 40 | 0 | 0 | 0 |
| 463 | `test_peepholer` | passed | 59 | 59 | 0 | 0 | 0 |
| 464 | `test_filecmp` | passed | 11 | 11 | 0 | 0 | 0 |
| 465 | `test_generator_stop` | passed | 2 | 2 | 0 | 0 | 0 |
| 466 | `test_format` | passed | 18 | 18 | 0 | 0 | 0 |
| 467 | `test_codecencodings_tw` | passed | 18 | 18 | 0 | 0 | 0 |
| 468 | `test_type_cache` | passed | 7 | 7 | 0 | 0 | 0 |
| 469 | `test_gettext` | passed | 73 | 73 | 0 | 0 | 0 |
| 470 | `test_io` | passed | 644 | 642 | 0 | 0 | 2 |
| 471 | `test_mailcap` | passed | 9 | 9 | 0 | 0 | 0 |
| 472 | `test_flufl` | passed | 4 | 4 | 0 | 0 | 0 |
| 473 | `test_html` | passed | 2 | 2 | 0 | 0 | 0 |
| 474 | `test.test_asyncio.test_transports` | passed | 7 | 7 | 0 | 0 | 0 |
| 475 | `test_sort` | passed | 20 | 20 | 0 | 0 | 0 |
| 476 | `test_userlist` | passed | 51 | 51 | 0 | 0 | 0 |
| 477 | `test_xml_dom_minicompat` | passed | 11 | 11 | 0 | 0 | 0 |
| 478 | `test_unicode_file` | passed | 2 | 2 | 0 | 0 | 0 |
| 479 | `test_posix` | passed | 167 | 137 | 0 | 0 | 30 |
| 480 | `test_threading_local` | passed | 24 | 24 | 0 | 0 | 0 |
| 481 | `test_finalization` | passed | 18 | 18 | 0 | 0 | 0 |
| 482 | `test_type_aliases` | passed | 27 | 27 | 0 | 0 | 0 |
| 483 | `test_pyclbr` | passed | 6 | 6 | 0 | 0 | 0 |
| 484 | `test.test_multiprocessing_fork.test_manager` | passed | 77 | 66 | 0 | 0 | 11 |
| 485 | `test_readline` | passed | 12 | 12 | 0 | 0 | 0 |
| 486 | `test_ossaudiodev` | passed | 0 | 0 | 0 | 0 | 0 |
| 487 | `test_runpy` | passed | 38 | 38 | 0 | 0 | 0 |
| 488 | `test_bz2` | passed | 102 | 101 | 0 | 0 | 1 |
| 489 | `test_sunau` | passed | 105 | 105 | 0 | 0 | 0 |
| 490 | `test_baseexception` | passed | 11 | 11 | 0 | 0 | 0 |
| 491 | `test_augassign` | passed | 7 | 7 | 0 | 0 | 0 |
| 492 | `test_zipimport_support` | passed | 4 | 4 | 0 | 0 | 0 |

## Appendix B: within-file skip reasons

All 336 distinct XML skip reasons with case counts (total 1630),
verbatim except that the owned prefix path is shown as `$prefix`, `|` is escaped
and backticks are shown as `'`. Each remains an open gap.

| Cases | Reason |
|---:|---|
| 150 | IPv6 required for this test. |
| 144 | test requires a Windows-compatible system |
| 66 | '$prefix/bin/Programs/_testembed' doesn't exist |
| 66 | test not appropriate for threads |
| 56 | incompatible with CAP_DAC_OVERRIDE |
| 42 | can't create socket(AF_INET, SOCK_STREAM, IPPROTO_SCTP): [Errno 93] Protocol not supported |
| 30 | Win32 specific tests |
| 28 | 'WinDLL' is required |
| 27 | test not appropriate for manager |
| 27 | test specific to Windows |
| 26 | Skipping tzdata-specific tests: tzdata not installed |
| 22 | 'WINFUNCTYPE' is required |
| 22 | Test needs selectors.KqueueSelector) |
| 22 | test is only meaningful on 32-bit builds |
| 20 | Not relevant in pure Python |
| 20 | Test needs selectors.DevpollSelector |
| 20 | Windows specific tests |
| 17 | Windows only |
| 17 | test weak linking on macOS |
| 16 | This test can't be run reliably as root (issue #13308). |
| 16 | requires OS X |
| 15 | Windows-specific test |
| 13 | Windows specific |
| 13 | not enough memory: 8589934592.0G minimum needed |
| 12 | SocketCan required for this test. |
| 12 | need _getfinalpathname |
| 12 | no read-only type to test |
| 11 | code pages are specific to Windows |
| 11 | requires Windows |
| 11 | requires legacy Unicode C API |
| 9 | Resource 'http://www.pythontest.net/' is not available |
| 9 | need Py_DEBUG |
| 9 | not enough memory: 4.0G minimum needed |
| 9 | only makes sense with processes |
| 8 | RDS sockets required for this test. |
| 8 | no locale 'en_US' |
| 8 | object <module 'sys' (built-in)> has no attribute 'gettotalrefcount' |
| 8 | requires a case-insensitive filesystem |
| 7 | AF_ALG required |
| 7 | Hyper-V sockets required for this test. |
| 7 | IPv6 not supported or enabled |
| 7 | macOS only |
| 7 | macOS specific test |
| 7 | test requires build with -DEXTRA_FUNCTIONALITY |
| 6 | QIPCRTR sockets required for this test. |
| 6 | Resource 'http://www.pythontest.net' is not available |
| 6 | Resource 'www.python.org.' is not available |
| 6 | Test needs Numpy |
| 6 | cyrus.andrew.cmu.edu blocks connections |
| 6 | no locale 'de_DE' |
| 6 | only relevant on Windows |
| 6 | test not applicable to manager |
| 5 | Bluetooth sockets required for this test. |
| 5 | CAN ISOTP required for this test. |
| 5 | Resource 'self-signed.pythontest.net' is not available |
| 5 | Resource 'smtp.gmail.com' is not available |
| 5 | only applies to 32-bit platforms |
| 5 | requires headers and trailers support |
| 5 | specific to Windows |
| 4 | -E was given |
| 4 | Australia/Lord_Howe timezone is not supported on this platform |
| 4 | Fails on FreeBSD |
| 4 | IPv6 not enabled |
| 4 | Proactor is supported on Windows only |
| 4 | Resource 'ftp://www.pythontest.net/' is not available |
| 4 | Windows only issue |
| 4 | Windows-specific tests |
| 4 | i18n directory could not be found |
| 4 | incompatible format |
| 4 | need a debug build |
| 4 | need uuid._generate_time_safe |
| 4 | no suitable locales |
| 4 | not enough memory: 4.7G minimum needed |
| 4 | peg_generator directory could not be found |
| 4 | requires os.link to be missing |
| 4 | requires sys.gettotalrefcount() |
| 4 | test is for win32 |
| 4 | test needs os.lchmod() |
| 3 | CAN J1939 required for this test. |
| 3 | Could not retrieve http://www.pythontest.net/unicode/BIG5.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/BIG5HKSCS-2004.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/CP932.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/CP936.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/CP949.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/CP950.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/EUC-CN.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/EUC-JISX0213.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/EUC-JP.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/EUC-KR.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/JOHAB.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/SHIFTJIS.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/SHIFT_JISX0213.TXT |
| 3 | Could not retrieve http://www.pythontest.net/unicode/gb-18030-2000.xml |
| 3 | Hangs, see https://github.com/python/cpython/issues/83386 |
| 3 | IPv6 required for this test |
| 3 | Incompatible with the fork start method. |
| 3 | NT specific tests |
| 3 | OSX-specific test |
| 3 | Only on Windows. |
| 3 | TLSv1 is not available. |
| 3 | Windows specific test |
| 3 | Windows-only process limit |
| 3 | XXX NotImplementedError: tolist() only supports byte views |
| 3 | XXX test should be adapted for non-byte buffers |
| 3 | dualstack_ipv6 not supported |
| 3 | lltrace requires Py_DEBUG |
| 3 | not enough memory: 2.0G minimum needed |
| 3 | not enough memory: 6.0G minimum needed |
| 3 | not ready yet (see bpo-32604) |
| 3 | os.link() is present |
| 3 | os.random() does not use a file descriptor |
| 3 | scripts directory could not be found |
| 3 | skipped on non-Windows platforms |
| 3 | stdin and stdout must be ttys |
| 3 | test disabled |
| 3 | test not appropriate for fork |
| 3 | win32-specific test |
| 2 | BZ2File have no name attribute |
| 2 | C API test only available in a debug build |
| 2 | Can only test junctions with creation on win32. |
| 2 | FILE_ATTRIBUTE_* constants are Win32 specific |
| 2 | Hypothesis required for property test with no specified examples |
| 2 | IPv6 support required for this test. |
| 2 | LZMAFile have no name attribute |
| 2 | No module named 'winreg' |
| 2 | QName rewriting in XPath text is not supported in out_inNsContent_c14nPrefixQnameXpathElem |
| 2 | RLIMIT_NPROC had no effect; probably superuser |
| 2 | SOURCE_DATE_EPOCH is set |
| 2 | SSLv3 is not available. |
| 2 | TIPC module is not loaded, please 'sudo modprobe tipc' |
| 2 | TLSv1_1 is not available. |
| 2 | Test disabled for now - see bpo-16575/bpo-16576 |
| 2 | Win32 specific test |
| 2 | Windows-specific |
| 2 | arp is not used for introspection on this platform |
| 2 | broken (see BPO-...) |
| 2 | can't set the directory read-only |
| 2 | causes undesirable side-effects (#20128) |
| 2 | could not locate runnable browser |
| 2 | encoding contains full ISO 10646 map |
| 2 | failed to reach the file descriptor limit (tried 1026) |
| 2 | inappropriate decimal point separator ('.' not '\u066b') |
| 2 | lanscan is not used for introspection on this platform |
| 2 | mixed types with auto() will raise in 3.13 |
| 2 | need msvcrt.CrtSetReportMode |
| 2 | need subprocess._winapi |
| 2 | netstat is not used for introspection on this platform |
| 2 | no IPv6 support |
| 2 | no locale 'es_UY' |
| 2 | not appropriate for subclasses |
| 2 | not enough memory: 18.0G minimum needed |
| 2 | not enough memory: 256.0G minimum needed |
| 2 | object <module 'sys' (built-in)> has no attribute 'getwindowsversion' |
| 2 | only run in test_multiprocessing_spawn. |
| 2 | only verified in the C implementation |
| 2 | pathext check is Windows-only |
| 2 | perf command doesn't work |
| 2 | plutil utility is for Mac os |
| 2 | requires ifconfig |
| 2 | requires ip |
| 2 | requires os.chflags |
| 2 | requires terminal |
| 2 | start_method='fork', not 'spawn'; avoids redundant testing. |
| 2 | start_method='forkserver', not 'spawn'; avoids redundant testing. |
| 2 | stdin must be a TTY in this test |
| 2 | test can only run in a 32-bit address space |
| 2 | test meaningful only where os.altsep is defined |
| 2 | test needs en_US.iso88591 locale |
| 2 | test needs os.chflags() |
| 2 | test needs os.lchflags() |
| 2 | test not appropriate for spawn |
| 2 | test only relevant for 'forkserver' method |
| 2 | test requires SIGINT to not be ignored |
| 2 | test specific to Windows pathnames. |
| 2 | these are crashing, likely just due just to _xxsubinterpreters (see gh-105699) |
| 2 | these tests take several hours to run |
| 2 | windows only |
| 2 | windows only test |
| 1 | 'oledll' is required |
| 1 | 'utf-8' decoder doesn't support surrogatepass error handler |
| 1 | 'utf-8' encoder doesn't support surrogatepass error handler |
| 1 | -X showrefcount requires a Python debug build |
| 1 | Bad file descriptor in /dev/fd affects only macOS |
| 1 | BytesWarning is needed for this test: use -bb option |
| 1 | Can't set symlink permissions |
| 1 | Cannot block permissions |
| 1 | Cannot get total reference count. |
| 1 | Condition does not expose _recursion_count() |
| 1 | Could not retrieve http://www.pythontest.net/hashlib/blake2b.txt |
| 1 | Could not retrieve http://www.pythontest.net/hashlib/blake2s.txt |
| 1 | Could not retrieve http://www.pythontest.net/hashlib/sha3_224.txt |
| 1 | Could not retrieve http://www.pythontest.net/hashlib/sha3_256.txt |
| 1 | Could not retrieve http://www.pythontest.net/hashlib/sha3_384.txt |
| 1 | Could not retrieve http://www.pythontest.net/hashlib/sha3_512.txt |
| 1 | Could not retrieve http://www.pythontest.net/hashlib/shake_128.txt |
| 1 | Could not retrieve http://www.pythontest.net/hashlib/shake_256.txt |
| 1 | Could not retrieve http://www.pythontest.net/unicode/15.0.0/NamedSequences.txt: URLError(gaierror(-2, 'Name or service not known')) |
| 1 | Desired but not supported. |
| 1 | Dev Drives only exist on Win32 |
| 1 | Exhausted deque iterator doesn't free a deque |
| 1 | FIXME: bpo-32706 |
| 1 | F_GETPATH is only available on macos |
| 1 | Failed to download http://www.pythontest.net/unicode/15.0.0/NormalizationTest.txt: <urlopen error [Errno -2] Name or service not known> |
| 1 | Fast paths are only for win32 |
| 1 | Linux specific test |
| 1 | Maybe test trigger a leak on Ubuntu |
| 1 | Needs IPv6 |
| 1 | No module named '_winapi' |
| 1 | No module named '_wmi' |
| 1 | OS X-specific test |
| 1 | OS helpers require 'nt' module |
| 1 | OSX only test |
| 1 | Only run for Fast C implementation |
| 1 | Only run for Pure Python implementation |
| 1 | Requires \ as path separator. |
| 1 | Requires warn_default_encoding |
| 1 | Resource 'ftp://www.pythontest.net/README' is not available |
| 1 | Resource 'http://www.pythontest.net/XXXinvalidXXX' is not available |
| 1 | Resource 'http://www.pythontest.net/index.html#frag' is not available |
| 1 | Resource 'http://www.pythontest.net/redir/with_frag/' is not available |
| 1 | Resource 'python.org' is not available |
| 1 | Resource 'www.python.org' is not available |
| 1 | Resource 'www.pythontest.net' is not available |
| 1 | SQLite < 3.8.3 needed |
| 1 | See test_init_pybuilddir |
| 1 | Skip due to platform/environment differences on *NIX buildbots |
| 1 | Test specific to Windows |
| 1 | This should only run on windows |
| 1 | This test only makes sense on Windows |
| 1 | Unable to acquire a range of invalid file descriptors |
| 1 | Unable to import big_o |
| 1 | Win32-specific test |
| 1 | XMLParser.(Get\|Set)ReparseDeferralEnabled methods not available in C |
| 1 | XXX: buildbot.python.org/all/xmlrpc/ is gone |
| 1 | XXX: http://www.imdb.com is gone |
| 1 | __doc__ is already present, __slots__ will have no effect |
| 1 | abspath requires 'nt' module |
| 1 | as of 3.11 this test no longer works because path calculations do not occur on read |
| 1 | auto() will return highest value + 1 in 3.13 |
| 1 | blocking forever |
| 1 | bpo-32457 only applies on Windows |
| 1 | built with -NDEBUG |
| 1 | can't fix because of backward compat in email5, will fix in email6 |
| 1 | cannot set the en_US locale |
| 1 | coerced LC_CTYPE locale: C.UTF-8 |
| 1 | couldn't allocate two consecutive fds |
| 1 | csh required for this test |
| 1 | decimal_point is not "," |
| 1 | dir_fd is supported |
| 1 | disabled because of a bug in glibc. Issue #13309 |
| 1 | disabled until high-level channels exist |
| 1 | drive letters are a windows concept |
| 1 | enable this test when working on pystate.c |
| 1 | failed to query terminal size |
| 1 | failing buildbots |
| 1 | flaky test |
| 1 | forkserver specific test. |
| 1 | freeze directory could not be found |
| 1 | generators are not reentrant |
| 1 | if no_value is allowed, ParsingError is not raised |
| 1 | inner classes are still members |
| 1 | iso2022_kr.txt cannot be used to test "chunk coding" |
| 1 | known bug |
| 1 | lib_gle not available |
| 1 | lib_glu not available |
| 1 | library ._pth file not supported on this platform |
| 1 | libssl doesn't support ephemeral DH |
| 1 | local time needs to be different from UTC |
| 1 | locale-specific month name needs to be different from C locale |
| 1 | need Windows |
| 1 | need _sha256 |
| 1 | need _testcapi.decref_freed_object() |
| 1 | need _testcapi.negative_refcount() |
| 1 | need a suitable object |
| 1 | need non-UTC/GMT timezone |
| 1 | need sys.getandroidapilevel() |
| 1 | needs a built-in function with a really long name |
| 1 | needs sys._enablelegacywindowsfsencoding() |
| 1 | needs too much memory on a 64-bit platform |
| 1 | no locales ('en_US.UTF8',) |
| 1 | no locales ('tr_TR',) |
| 1 | non-root user required |
| 1 | not enough memory: 10.0G minimum needed |
| 1 | not enough memory: 1145324612.3G minimum needed |
| 1 | not enough memory: 12.0G minimum needed |
| 1 | not enough memory: 16.0G minimum needed |
| 1 | not enough memory: 2290649224.5G minimum needed |
| 1 | not enough memory: 32.0G minimum needed |
| 1 | not enough memory: 5.0G minimum needed |
| 1 | not enough memory: 7.2G minimum needed |
| 1 | not enough memory: 8.0G minimum needed |
| 1 | not on tty |
| 1 | only available on Emscripten |
| 1 | only relevant for OSX |
| 1 | only relevant for Windows |
| 1 | only relevant on macOS |
| 1 | only verified in the Python implementation |
| 1 | pyfakefs not available |
| 1 | requires 32-bit system |
| 1 | requires FS encoding to match locale |
| 1 | requires NTFS |
| 1 | requires a debug build for testing assertions in multiprocessing |
| 1 | requires a debug build for testingassertions in multiprocessing |
| 1 | requires debug build |
| 1 | requires lchflags |
| 1 | requires os.chflags, EOPNOTSUPP & ENOTSUP |
| 1 | requires os.lchmod |
| 1 | requires os.path.altsep |
| 1 | requires uuid_generate_time_safe(3) |
| 1 | setregid() available on platform |
| 1 | setreuid() available on platform |
| 1 | some buildbots are not cooperating (#20128) |
| 1 | st_file_attributes is Win32 specific |
| 1 | start_method='fork', not 'spawn'; spawn specific test. |
| 1 | start_method='forkserver', not 'spawn'; spawn specific test. |
| 1 | stty invocation failed |
| 1 | sys.stdout is not a TTY |
| 1 | test is not compatible with ignore_environment |
| 1 | test needs Turkish locale |
| 1 | test needs Windows |
| 1 | test needs at least 2 groups |
| 1 | test needs non-root account and more than one user |
| 1 | test needs os.RWF_SYNC |
| 1 | test needs posix.O_EXLOCK |
| 1 | test needs posix.O_SHLOCK |
| 1 | test not implemented |
| 1 | test only relevant on MacOSX |
| 1 | test requires a tty and either Windows or nl_langinfo(CODESET) |
| 1 | test specific to Mac OS X and Android |
| 1 | test specific to the Windows console |
| 1 | test.bat script is not installed |
| 1 | text mode not available |
| 1 | these tests are too fragile |
| 1 | to-do list |
| 1 | unnecessary on this platform |
| 1 | win32evtlog/win32evtlogutil/pywintypes required for this test. |
