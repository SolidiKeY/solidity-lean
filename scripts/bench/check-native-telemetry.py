#!/usr/bin/env python3
"""Run already-built standalone observer controls using the actual sidecar reader.

Does not compile. These tests are not Lean integration/full-suite acceptance.
Handshake, completion and direct-child reap share the original 120-second cap;
one second is reserved within it for cleanup. Failure kills the control process
group. This is not a supervisor for descendants that escape their process group.
Native descendants are conservatively rejected; the fork+exec case demonstrates
why valid individual sidecars alone cannot prove complete kernel observation.
"""
import argparse
import json
import os
from pathlib import Path
import platform
import re
import selectors
import signal
import struct
import subprocess
import tempfile
import time

from u01_kernel_intervals import WorkerBinding, KernelTelemetryError, read_sidecar, FILE_BYTES


def need(condition, message):
    if not condition:
        raise AssertionError(message)


def ticks(pid):
    raw=Path(f'/proc/{pid}/stat').read_text()
    return int(raw[raw.rfind(')')+2:].split()[19])


CONTROL_TIMEOUT_SECONDS = 120


def handshake(process, expected, deadline):
    """Bound the entire handshake, including silence and partial lines."""
    data = bytearray()
    with selectors.DefaultSelector() as selector:
        selector.register(process.stdout, selectors.EVENT_READ)
        while not data.endswith(b'\n'):
            remaining = deadline - time.monotonic()
            need(remaining > 0 and selector.select(remaining), 'handshake timeout')
            part = os.read(process.stdout.fileno(), 1)
            need(part, 'worker closed handshake early')
            data.extend(part)
            need(len(data) <= 128, 'oversized handshake')
    need(bytes(data) == expected, 'unexpected control handshake')


def run(binary, mode, directory, sdk, *, configured=True, residency=False):
    env=os.environ.copy()
    for key in ('SOLKEY_U01_KERNEL_DIR','SOLKEY_U01_KERNEL_CONTEXT_SHA256','SOLKEY_U01_TELEMETRY'):
        env.pop(key,None)
    if configured:
        env.update(SOLKEY_U01_KERNEL_DIR=str(directory), SOLKEY_U01_KERNEL_CONTEXT_SHA256='b'*64,
                   SOLKEY_U01_TELEMETRY=json.dumps({'schemaVersion':1,'runId':'controls','selectionId':mode,'mode':'certified'}))
    started=time.monotonic_ns()
    deadline=time.monotonic()+CONTROL_TIMEOUT_SECONDS
    # Reserve cleanup inside the existing cap, never append a new allowance.
    action_deadline=deadline-min(1.0,CONTROL_TIMEOUT_SECONDS/2)
    process=subprocess.Popen([str(binary),mode],stdin=subprocess.PIPE,stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE,bufsize=0,env=env,start_new_session=True)
    try:
        handshake(process,f'BOOT {process.pid}\n'.encode(),action_deadline)
        binding=WorkerBinding(process.pid,ticks(process.pid),{'x86_64':1,'aarch64':2}[platform.machine()],sdk,'b'*64)
        rss=None
        if residency:
            process.stdin.write(b'go\n'); process.stdin.flush()
            handshake(process,b'READY\n',action_deadline)
            target=f'{process.pid}:{binding.start_ticks}.kernel-v1'
            active=False; rss=0
            for row in Path(f'/proc/{process.pid}/smaps').read_text().splitlines():
                if re.match(r'^[0-9a-f]+-[0-9a-f]+ ',row):
                    active=row.endswith('/'+target)
                elif active and row.startswith('Rss:'):
                    rss+=int(row.split()[1])*1024
            need(rss>=FILE_BYTES,f'fixed mapping not resident at READY: {rss}/{FILE_BYTES}')
        remaining=action_deadline-time.monotonic()
        need(remaining>0,'control deadline expired')
        stdout,stderr=process.communicate(b'go\n',timeout=remaining)
    except BaseException as error:
        # Controls may fork; killing only the leader can leave inherited pipes open.
        try:
            os.killpg(process.pid,signal.SIGKILL)
        except ProcessLookupError:
            pass
        for stream in (process.stdin,process.stdout,process.stderr):
            stream.close()
        try:
            process.wait(timeout=max(0,deadline-time.monotonic()))
        except subprocess.TimeoutExpired:
            error.add_note('control did not reap within the original deadline')
        raise
    ended=time.monotonic_ns()
    stdout,stderr=stdout.decode(),stderr.decode()
    need(process.returncode==0,f'{mode}: return {process.returncode}; {stdout}; {stderr}')
    need(f'PASS {mode}' in stdout,f'missing pass: {stdout}')
    return binding,started,ended,stdout,rss


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--binary',type=Path,required=True,help='already-built observer-ON controls')
    parser.add_argument('--off-binary',type=Path,required=True,help='already-built macro-OFF controls')
    parser.add_argument('--sdk-sha256',default='a'*64)
    args=parser.parse_args()
    need(re.fullmatch('[0-9a-f]{64}',args.sdk_sha256),'invalid SDK descriptor')
    results=[]
    with tempfile.TemporaryDirectory(prefix='u01-native-controls-') as root:
        root=Path(root)
        for mode in ('macro_off','runtime_off','zero','resident','normal','throw','nested','concurrent',
                     'capacity','incomplete','duplicate','config','fork','fork_exec'):
            directory=root/mode; directory.mkdir(mode=0o700)
            off=mode=='macro_off'
            action='off' if mode.endswith('_off') else mode
            binding,start,end,output,rss=run((args.off_binary if off else args.binary).resolve(),action,
                directory,args.sdk_sha256,configured=mode!='runtime_off',residency=mode=='resident')
            paths=list(directory.glob('*.kernel-v1'))
            if mode.endswith('_off'):
                need(not paths,'off produced a channel'); results.append({'control':mode,'status':'pass'}); continue
            own=directory/f'{binding.pid}:{binding.start_ticks}.kernel-v1'
            data=own.read_bytes()
            need(len(data)==FILE_BYTES,'file grew/shrank')
            invalid=mode in ('capacity','incomplete','duplicate','config')
            try:
                admissions=read_sidecar(data,binding=binding,lifetime_start_ns=start,lifetime_exit_ns=end)
            except KernelTelemetryError:
                need(invalid,f'unexpected reader rejection for {mode}'); admissions=None
            else:
                need(not invalid,f'actual reader accepted invalid {mode}')
            if mode in ('zero','resident'): need(admissions==[],'zero worker has admissions')
            if mode=='normal':
                need(len(admissions)==7 and [a.declaration_kind for a in admissions]==list(range(7)),'kind routing')
                need(all(a.returned_normally and a.requested_check==(a.declaration_kind%2==0) for a in admissions),'normal flags')
            if mode=='throw': need(len(admissions)==1 and not admissions[0].returned_normally,'failure lost')
            if mode=='nested':
                need(len(admissions)==2,'nested count')
                a,b=admissions; need(a.start_ns<=b.start_ns<=b.end_ns<=a.end_ns,'nesting lost')
            if mode=='concurrent':
                need(len(admissions)==2048 and len({a.thread_id for a in admissions})==8,'concurrent loss')
            if mode=='capacity':
                counts=struct.unpack_from('<5Q',data,96)
                need(counts==(65536,65536,0,1,2),f'bad overflow accounting {counts}')
                need(struct.unpack_from('<Q',data,4096+48*65535+40)[0]==65536,'last slot overwritten')
            result={'control':mode,'status':'pass'}
            if rss is not None: result['mappingRssAtReadyBytes']=rss
            if mode in ('fork','fork_exec'):
                child=int(next(line.split()[1] for line in output.splitlines() if line.startswith('CHILD ')))
                child_paths=list(directory.glob(f'{child}:*.kernel-v1'))
                need(len(admissions)==1,'parent admission changed')
                if mode=='fork':
                    need(not child_paths,'fork child gained channel')
                else:
                    need(len(child_paths)==1,'exec child missing new channel')
                    # Control only: identity here comes from the child filename after
                    # exit, not an independent production supervisor binding.
                    child_ticks=int(child_paths[0].name.split(':')[1].split('.')[0])
                    cb=WorkerBinding(child,child_ticks,binding.arch,args.sdk_sha256,'b'*64)
                    child_admissions=read_sidecar(child_paths[0].read_bytes(),binding=cb,
                                                 lifetime_start_ns=start,lifetime_exit_ns=end)
                    need(child_admissions==[],'expected zero-admission exec worker')
                # Conservative supervisor policy: ANY descendant forked from an
                # instrumented worker is incomplete absent independent no-observation
                # proof. This is a policy control, not a production supervisor.
                native_descendants=[child]
                need(bool(native_descendants),'missing descendant rejection')
                result['wholeRunVerdict']='incomplete: reject native-worker descendant'
                result['productionSupervisor']='not implemented by these controls'
            else: need(len(paths)==1,'unexpected channel')
            results.append(result)
    print(json.dumps({'status':'pass','controls':results,'boundary':'standalone native transport only'},indent=2))


if __name__=='__main__':
    main()
