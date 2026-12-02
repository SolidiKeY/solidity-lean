#!/usr/bin/env python3
"""Add stock compiler support to a separately built U01 SDK without overwrites.

Usage: --stock STOCK_SDK --sdk BUILT_SDK --receipt NEW_EXTERNAL_JSON
Both SDKs must report the pinned upstream commit. This does not select an SDK,
change generated leanc's compiler, validate the observer, or accept a measurement.
Only bin/{clang,ld.lld,llvm-ar}, include/clang and lib except lib/lean are copied.
Receipt hashes are observed identities, not authentication of a release archive.
Later validation must record actual loaded libraries after packaging.
Symlink payloads must resolve inside the stock support selection; destinations
are new regular files. Existing destinations or symlink ancestors fail closed.
On failure, copied files and any incomplete receipt remain for inspection;
only a successful command exit establishes completed support packaging.
Run serially with builds. The command takes the repository writer lock.
"""
import argparse
import fcntl
import hashlib
import json
from pathlib import Path
import shutil
import stat
import subprocess

PIN = '797c613eb9b6d4ec95db23e3e00af9ac6657f24b'
LOCK = Path('/tmp/solidity-lean-feature-groups-20261025/writer.lock')
TOOLS = ('clang', 'ld.lld', 'llvm-ar')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()


def selected(relative):
    parts = relative.parts
    return (len(parts) == 2 and parts[0] == 'bin' and parts[1] in TOOLS
            or len(parts) >= 3 and parts[:2] == ('include', 'clang')
            or len(parts) >= 2 and parts[0] == 'lib' and parts[1] != 'lean')


def inventory(stock):
    paths = [stock/'bin'/name for name in TOOLS]
    for folder in (stock/'include/clang', stock/'lib'):
        require(folder.is_dir() and not folder.is_symlink(), 'missing or symlink support root')
        paths.extend(p for p in folder.rglob('*') if selected(p.relative_to(stock)))
    records = {}
    for path in sorted(paths):
        relative = path.relative_to(stock)
        if path.is_dir():
            require(relative.parts[0] != 'bin', 'required compiler tool is not a regular file')
            require(not path.is_symlink(), 'support directory symlink: '+str(relative))
            continue
        resolved = path.resolve(strict=True)
        require(resolved.is_relative_to(stock) and selected(resolved.relative_to(stock)),
                'support symlink escapes selected stock files: '+str(relative))
        mode = resolved.stat().st_mode
        require(stat.S_ISREG(mode), 'nonregular support input: '+str(relative))
        require(relative.parts[0] != 'bin' or mode & 0o111 != 0, 'compiler tool is not executable')
        require(mode & (stat.S_ISUID | stat.S_ISGID | stat.S_ISVTX) == 0, 'special permission bits')
        records[str(relative)] = {'resolved':str(resolved.relative_to(stock)),
                                 'sha256':digest(resolved), 'mode':stat.S_IMODE(mode),
                                 'bytes':resolved.stat().st_size}
    require(all('bin/'+name in records for name in TOOLS), 'required compiler tool missing')
    require(any(k.startswith('include/clang/') for k in records), 'missing compiler headers')
    require(any(k.startswith('lib/') for k in records), 'missing support libraries')
    return records


def check_destination(sdk, relative):
    path = sdk/relative
    require(not path.exists() and not path.is_symlink(), 'destination collision: '+relative)
    parent = path.parent
    while parent != sdk:
        require(not parent.is_symlink(), 'destination ancestor symlink: '+str(parent))
        require(not parent.exists() or parent.is_dir(), 'destination ancestor is not a directory')
        parent = parent.parent
    return path


def package(stock, sdk, receipt):
    stock, sdk = stock.resolve(strict=True), sdk.resolve(strict=True)
    require(stock.is_dir() and sdk.is_dir(), 'SDK roots must be directories')
    require(not stock.is_relative_to(sdk) and not sdk.is_relative_to(stock), 'SDK roots overlap')
    require(not receipt.exists() and not receipt.is_symlink(), 'receipt must be new')
    receipt_parent = receipt.parent.resolve(strict=True)
    require(not receipt_parent.is_relative_to(stock) and not receipt_parent.is_relative_to(sdk),
            'receipt must be outside both SDKs')
    before = inventory(stock)
    for relative in before:
        check_destination(sdk, relative)
    # No deletion or overwrite: preserve failures for explicit inspection.
    for relative, record in before.items():
        destination = check_destination(sdk, relative)
        destination.parent.mkdir(parents=True, exist_ok=True)
        with (stock/record['resolved']).open('rb') as source, destination.open('xb') as target:
            shutil.copyfileobj(source, target, 1024*1024)
        destination.chmod(record['mode'])
        require(digest(destination) == record['sha256'], 'copied support identity mismatch')
    require(inventory(stock) == before, 'stock support changed during packaging')
    for relative, record in before.items():
        require(not (sdk/relative).is_symlink() and digest(sdk/relative) == record['sha256']
                and stat.S_IMODE((sdk/relative).stat().st_mode) == record['mode'],
                'destination changed during packaging')
    result = {'kind':'u01-sdk-support-package', 'upstreamCommit':PIN,
              'stock':str(stock), 'sdk':str(sdk), 'files':before,
              'observerValidated':False, 'measurementAccepted':False,
              'compilerSelection':'generated leanc unchanged; bundled clang does not select its compiler'}
    with receipt.open('x') as output:
        json.dump(result, output, indent=2)
        output.write('\n')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('stock', 'sdk', 'receipt'):
        parser.add_argument('--'+name, type=Path, required=True)
    args = parser.parse_args()
    LOCK.parent.mkdir(parents=True, exist_ok=True)
    with LOCK.open('a') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        for sdk in (args.stock, args.sdk):
            require(subprocess.check_output([str(sdk/'bin/lean'), '--githash'], text=True).strip() == PIN,
                    'SDK upstream revision mismatch')
        result = package(args.stock, args.sdk, args.receipt)
    print(json.dumps({'status':'SUPPORT_PACKAGED_NOT_VALIDATED', 'files':len(result['files']),
                      'receipt':str(args.receipt)}))


if __name__ == '__main__':
    main()
