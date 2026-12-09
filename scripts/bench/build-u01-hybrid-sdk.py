#!/usr/bin/env python3
"""H7320 opt-in hybrid observer SDK experiment; never an accepted U01 baseline.

Fresh native/entrypoint outputs plus the exact approved immutable stock module
set have a new identity. No old builder behavior, stock file, oracle or budget
is changed. All build work runs under the old independent lifetime supervisor.
Successful construction is HYBRID_BUILT_NOT_ACCEPTED: ABI, loaded runtime,
observer coverage and the complete original suite remain separate obligations.
"""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import re
import shlex
import shutil
import stat
import struct
import subprocess
import sys
import time
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
HELPERS = {'build-u01-instrumented-lean.py':'e0a8143ba0caff56133a8b8c7e7851744db2c7800ecf38f20ea087d863f61d68',
           'package-u01-sdk.py':'6125316da0faa7c3bdbd40a66b789915be5f967b9bb60f8cc54b752c539b2391'}
KIND = 'u01-hybrid-sdk-source-v1'
STOCK_DIGEST = '1e4f83505617e82b188d14706907d4ace39d801dca4d957ea703b2ff784e6faa'
ARCHIVES = ('libInit.a','libStd.a','libLean.a','libLake.a')
MODULE_SUFFIXES = ('.olean','.olean.private','.olean.server','.ilean','.ir')
ROOT_MEMBER = {'memberOrdinal':932,'headerOffset':231730662,'dataOffset':231730722,'bytes':8968,
               'name':'Lean.o','sha256':'8b661d08eefee8f2475cfe77673d6825de6df9e9c724ab8a699356004ff08157',
               'definedGlobalFunction':'initialize_Lean'}
ROOT_ARCHIVE_BYTES = 231739690
ROOT_MEMBER_COUNT = 932
ROOT_ARCHIVE = '3fc3f24f4a58cd1fcc35beeb4ff98bb14d0ad43823b612f4a048dfee7f9f3a58'
SOURCE_HASHES = {'src/CMakeLists.txt':'c283f4f67417c2761ecdd04aa0483a40ab87961610c0b003113c1941478bf22b',
 'src/stdlib.make.in':'71360105c7f859effba6875988bfa6a1e41524b80b49ee85ba114f2240411246',
 'src/bin/leanc.in':'9affefef502c7a2c90d045cabe8a72b407ee943b6f8e08abf3945e26299551fa',
 'src/lake/LakeMain.lean':'0508985d3d54459a39e10e06a8f4fae7948dbe3730603250dd717c613228f5a7',
 'src/Leanc.lean':'4ba1b13a9a58b9a7917ca8aeae6a4929cd292411c771e1cca989a7d8a2fbf7bc'}
PINNED_TOOLS = {'/usr/bin/cc':'a23ecab8ff08f09ad8c80602c2c5df7f49e09c25905cb8975902e101bf72635f',
 '/usr/bin/c++':'6b3696e4dcb85e1c949c732a02befa50e3983ecf94ce7e8e58d9d503b954b79d',
 '/usr/bin/ld':'d2766988b6a1b1d1518cdc09242e726d1f24e151e16410ada3092b11ffd9081b',
 '/usr/include/x86_64-linux-gnu/gmp.h':'164265d6203c26cc550437b6a50ec21212e4fe99af8657be70a2a900a326ede6',
 '/usr/lib/x86_64-linux-gnu/libgmp.so':'d15e1585c6c267296459570c8ac217ca9123044bcd4e896d2f686b32333445d2'}
STDCXX_HASH = '972bb2a18b71140dab0240f8a1f68ab3fb1d56bcd4c4f824a91b70888faf5a00'
NATIVE_TARGETS = ('leancpp','leancpp_1','leanrt','leanrt_initial-exec','leanshell','leaninitialize','leanmain','leanmanifest')
OBJECT_TARGETS = {'util','kernel','library','constructions','initialize','leanrt','leanrt_initial-exec','leanshell','leanmain','leanmanifest'}
PHASES = ('revalidate','configure','native','copy','entrypoints','link','seal')
SYSTEM_LINK_NAMES = ('Scrt1.o','crt1.o','crti.o','crtn.o','crtbegin.o','crtbeginS.o','crtend.o','crtendS.o',
 'libgcc.a','libgcc_s.so','libgcc_s.so.1','libc.so','libc.so.6','libc_nonshared.a','libm.so','libm.so.6',
 'libmvec.so.1','libpthread.a','libpthread.so.0','libdl.a','libdl.so.2','librt.a','librt.so.1','ld-linux-x86-64.so.2')
SYSTEM_SONAMES = {'libc.so.6','libm.so.6','libmvec.so.1','libgmp.so.10','libstdc++.so.6','libgcc_s.so.1',
                  'libpthread.so.0','libdl.so.2','librt.so.1','ld-linux-x86-64.so.2'}
SDK_SHARED_NAMES = ('libInit_shared.so','libleanshared_1.so','libleanshared_2.so','libleanshared.so')
STUB_OUTPUTS = {'lib/lean/'+name for name in SDK_SHARED_NAMES[:3]}

LINK_ORDER = ('lib/lean/libInit_shared.so','lib/lean/libleanshared_1.so','lib/lean/libleanshared_2.so',
              'lib/lean/libleanshared.so','lib/lean/libLake_shared.so','bin/lean','bin/lake','bin/leanc')


def require(value, message):
    if not value: raise ValueError(message)


def canonical(value): return json.dumps(value,sort_keys=True,separators=(',',':')).encode()
def sha(data): return hashlib.sha256(data).hexdigest()
def file_hash(path):
    result=hashlib.sha256()
    with Path(path).open('rb') as handle:
        for chunk in iter(lambda:handle.read(1024*1024),b''): result.update(chunk)
    return result.hexdigest()


def load_helper(name):
    path=HERE/name
    require(file_hash(path)==HELPERS[name], 'changed helper before import: '+name)
    spec=importlib.util.spec_from_file_location('hybrid_'+name.replace('-','_'),path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module


# Hashes are checked BEFORE executable helper code is imported, including _step.
old=load_helper('build-u01-instrumented-lean.py')
package=load_helper('package-u01-sdk.py')


def regular(path):
    require(path.is_file() and not path.is_symlink() and stat.S_ISREG(path.stat().st_mode),
            'regular nonsymlink file required: '+str(path))


def identity(path):
    path=Path(path).absolute()
    record=old.file_identity(path)
    chain=[]
    # Bind symlinked ancestors and leaf, in addition to the final resolution.
    cursor=Path(path.anchor)
    for component in path.parts[1:]:
        cursor=cursor/component
        if cursor.is_symlink(): chain.append([str(cursor),os.readlink(cursor)])
    record['symlinks']=chain
    return record


def stock_inputs(stock):
    stock=stock.resolve(strict=True);root=stock/'lib/lean'
    require(root.is_dir() and not root.is_symlink(),'stock module root missing/symlinked')
    result={}
    for path in sorted(root.rglob('*')):
        require(not path.is_symlink(),'stock module symlink: '+str(path))
        if path.is_dir(): continue
        relative=str(path.relative_to(stock));name=path.name
        selected=(name in ARCHIVES and path.parent==root) or name.endswith(MODULE_SUFFIXES)
        if path.parent==root and (name in {'LakeMain'+suffix for suffix in MODULE_SUFFIXES}
                                  or name in ('Leanc.olean','Leanc.ilean')): selected=False
        if selected:
            regular(path)
            result[relative]={'bytes':path.stat().st_size,'sha256':file_hash(path),
                              'role':'reused-archive' if name in ARCHIVES else 'reused-module'}
    require(len(result)==9419 and sha(canonical(result))==STOCK_DIGEST,'unapproved stock module/archive set')
    return result


def bounded(data, offset, size, label):
    require(isinstance(offset,int) and isinstance(size,int) and offset>=0 and size>=0
            and offset<=len(data) and size<=len(data)-offset,'out-of-range '+label)
    return data[offset:offset+size]


def elf_symbols(data):
    """Strict ELF64 LE x86_64 relocatable symbol reader; no native execution."""
    header=bounded(data,0,64,'ELF header')
    require(header[:7]==b'\x7fELF\x02\x01\x01','unsupported ELF encoding')
    fields=struct.unpack('<16sHHIQQQIHHHHHH',header)
    require(fields[1]==1 and fields[2]==62 and fields[3]==1 and fields[8]==64,'unsupported ELF object')
    offset,entry_size,count=fields[6],fields[11],fields[12]
    require(entry_size==64 and 0<count<65536,'unsupported ELF section table')
    table=bounded(data,offset,count*entry_size,'ELF sections')
    sections=[struct.unpack_from('<IIQQQQIIQQ',table,index*64) for index in range(count)]
    result=[]
    for section in sections:
        if section[1]!=8: bounded(data,section[4],section[5],'ELF section payload')
        if section[1]!=2: continue
        require(section[9]==24 and section[5]%24==0 and section[6]<count,'malformed ELF symbols')
        strings=sections[section[6]]
        require(strings[1]==3,'ELF symbols need a string table')
        names=bounded(data,strings[4],strings[5],'ELF strings')
        symbols=bounded(data,section[4],section[5],'ELF symbol payload')
        for index in range(0,len(symbols),24):
            name,info,visibility,defined,_,_=struct.unpack_from('<IBBHQQ',symbols,index)
            require(name<len(names),'ELF symbol name out of bounds')
            end=names.find(b'\0',name)
            require(end>=0,'unterminated ELF symbol')
            symbol=names[name:end].decode('utf8')
            require(defined<count or defined in (0xfff1,0xfff2),'ELF symbol section out of bounds')
            require(visibility & ~3 == 0,'unsupported ELF symbol visibility bits')
            if 0<defined<count and info>>4==1 and info&15==2:
                result.append({'name':symbol,'visibility':visibility&3})
    return result


def archive_members(data):
    require(data[:8]==b'!<arch>\n','regular ar archive required (thin rejected)')
    offset=8;strings=None;result=[];indexes=[];seen_special=set()
    while offset<len(data):
        start=offset;header=bounded(data,start,60,'ar header')
        require(header[58:]==b'`\n','malformed ar header')
        raw=header[:16].decode('ascii').strip()
        size_text=header[48:58].decode('ascii').strip()
        require(size_text.isdecimal(),'invalid ar size')
        size=int(size_text);payload=bounded(data,start+60,size,'ar member')
        offset=start+60+size
        if size%2:
            require(bounded(data,offset,1,'ar padding')==b'\n','invalid ar alignment');offset+=1
        if raw in ('/','//','/SYM64/'):
            require(raw not in seen_special,'duplicate ar special member');seen_special.add(raw)
            if raw=='//': strings=payload
            else:
                width=8 if raw=='/SYM64/' else 4
                require(len(payload)>=width,'truncated ar index')
                count=int.from_bytes(payload[:width],'big')
                index_data=bounded(payload,width,count*width,'ar symbol index')
                indexes.extend(int.from_bytes(index_data[i:i+width],'big') for i in range(0,len(index_data),width))
                names=payload[width+count*width:]
                require(names.count(b'\0')==count,'ar symbol strings mismatch')
            continue
        if raw.startswith('/'):
            require(raw[1:].isdecimal() and strings is not None,'invalid ar long name')
            name_offset=int(raw[1:]);require(name_offset<len(strings),'ar long name out of bounds')
            end=strings.find(b'/\n',name_offset);require(end>=0,'unterminated ar long name')
            name=strings[name_offset:end].decode('utf8')
        else:
            require(raw.endswith('/'),'invalid ar short name');name=raw[:-1]
        require(name and '\0' not in name and not name.startswith('/') and '..' not in Path(name).parts,'invalid ar object name')
        result.append({'memberOrdinal':len(result)+1,'headerOffset':start,'dataOffset':start+60,
                       'bytes':size,'name':name,'payload':payload})
    require(offset==len(data) and result,'unexplained/truncated archive bytes')
    headers={member['headerOffset'] for member in result}
    require(all(index in headers for index in indexes),'ar index points outside a member')
    return result


def select_lean_root(archive, expected):
    regular(archive)
    require(archive.stat().st_size==ROOT_ARCHIVE_BYTES and file_hash(archive)==ROOT_ARCHIVE,'unapproved root archive')
    members=archive_members(archive.read_bytes());require(len(members)==ROOT_MEMBER_COUNT,'root archive member count')
    matches=[]
    for member in members:
        symbols=[symbol for symbol in elf_symbols(member['payload']) if symbol['name']=='initialize_Lean']
        if symbols:
            require(len(symbols)==1 and symbols[0]['visibility']==0,'ambiguous/hidden root definition')
            matches.append(member)
    require(len(matches)==1,'missing or duplicate initialize_Lean definition')
    root=matches[0]
    observed={key:root[key] for key in ('memberOrdinal','headerOffset','dataOffset','bytes','name')}
    observed.update(sha256=sha(root['payload']),definedGlobalFunction='initialize_Lean')
    require(expected==ROOT_MEMBER and observed==expected,'root selection identity mismatch')
    return root['payload']


def system_inputs():
    result={}
    for path,expected in PINNED_TOOLS.items():
        record=identity(path);require(record['sha256']==expected,'unapproved system input: '+path);result[path]=record
    std=Path(old.run(['/usr/bin/c++','-print-file-name=libstdc++.so']))
    record=identity(std);require(record['sha256']==STDCXX_HASH,'unapproved libstdc++')
    result['libstdc++']=record
    linker=old.run(['/usr/bin/cc','-print-prog-name=ld'])
    linker_path=Path(shutil.which(linker) or linker) if '/' not in linker else Path(linker)
    require(linker_path.resolve()==Path('/usr/bin/ld').resolve(),'unexpected GCC linker')
    return result


def linker_script_operands(data):
    """Finite GNU GROUP/INPUT grammar used by the bound distro scripts."""
    text=re.sub(r'/\*.*?\*/','',data.decode('ascii'),flags=re.S)
    tokens=re.findall(r'[^\s()]+|[()]',text);result=[];index=0;depth=0
    while index<len(tokens):
        token=tokens[index]
        if token=='OUTPUT_FORMAT':
            require(tokens[index+1:index+4]==['(','elf64-x86-64',')'],'unexpected linker script format')
            index+=4;continue
        if token in ('GROUP','INPUT','AS_NEEDED'):
            require(index+1<len(tokens) and tokens[index+1]=='(','malformed linker script group')
            depth+=1;index+=2;continue
        if token==')':
            require(depth>0,'unbalanced linker script');depth-=1;index+=1;continue
        require(depth>0 and token!='(' and (token.startswith('/') or re.fullmatch(r'[A-Za-z0-9_.+-]+',token)),
                'unsupported linker script directive/operand')
        result.append(token);index+=1
    require(depth==0 and result,'empty/unbalanced linker script')
    return result


def discover_link_inputs():
    """Read-only compiler queries; no trial link or candidate execution."""
    readelf=identity(Path(shutil.which('readelf') or '/nonexistent/readelf'))
    files={};unavailable=[]
    for name in (*SYSTEM_LINK_NAMES,'libstdc++.so','libgmp.so'):
        compiler='/usr/bin/c++' if name=='libstdc++.so' else '/usr/bin/cc'
        answer=old.run([compiler,'-print-file-name='+name])
        if answer==name:
            unavailable.append(name);continue
        require(Path(answer).is_absolute(),'compiler returned relative link input')
        record=identity(answer);data=Path(record['resolvedPath']).read_bytes()
        if data.startswith(b'\x7fELF'):
            dynamic=old.run([readelf['path'],'-d',record['resolvedPath']])
            sonames=re.findall(r'\(SONAME\).*?\[([^\]]+)\]',dynamic)
            require(len(sonames)<=1,'ambiguous input SONAME')
            record.update(kind='elf',soname=sonames[0] if sonames else None)
        elif data.startswith(b'!<arch>\n'):record.update(kind='archive')
        else:record.update(kind='linker-script',operands=linker_script_operands(data))
        files[name]=record
    require({'libstdc++.so','libgmp.so','libc.so','libgcc.a'}.issubset(files),'required compiler link inputs unavailable')
    require(files['libstdc++.so']['sha256']==STDCXX_HASH and files['libgmp.so']['sha256']==PINNED_TOOLS['/usr/lib/x86_64-linux-gnu/libgmp.so'],
            'linker libraries differ from approved system identity')
    paths={record['resolvedPath'] for record in files.values()}
    for record in files.values():
        if record['kind']!='linker-script':continue
        for operand in record['operands']:
            if operand.startswith('/'):
                require(str(Path(operand).resolve(strict=True)) in paths,'linker script escapes staged input set')
            else:
                name='libgcc.a' if operand=='-lgcc' else operand
                require(name in files and not name.startswith('-'),'undeclared linker script input')
    tools={}
    for name in ('cc1','collect2','as','ld','lto-wrapper'):
        answer=old.run(['/usr/bin/cc','-print-prog-name='+name])
        invocation=Path(shutil.which(answer) or answer) if '/' not in answer else Path(answer)
        tools[name]=identity(invocation)
    plugin=old.run(['/usr/bin/cc','-print-file-name=liblto_plugin.so'])
    require(plugin!='liblto_plugin.so','GCC LTO plugin identity unavailable')
    tools['liblto_plugin']=identity(plugin)
    require(tools['ld']['sha256']==PINNED_TOOLS['/usr/bin/ld'],'compiler linker changed')
    return {'files':files,'unavailable':unavailable,'tools':tools,'readelf':readelf}


def recheck_link_inputs(inputs):
    for record in [*inputs['files'].values(),*inputs['tools'].values(),inputs['readelf']]:
        current=identity(record['path'])
        require(all(record.get(key)==value for key,value in current.items()),'staged system link input changed: '+record['path'])


def needed_policy(relative, dynamic_text, inputs):
    needed=re.findall(r'\(NEEDED\).*?\[([^\]]+)\]',dynamic_text)
    require(len(needed)==len(set(needed)) and all('/' not in name and re.fullmatch(r'[A-Za-z0-9_.+-]+',name) for name in needed),
            'duplicate/path-bearing DT_NEEDED')
    require(not re.search(r'\((?:FILTER|AUXILIARY|AUDIT|DEPAUDIT)\)',dynamic_text),'unexpected dynamic loading directive')
    allowed_system={record.get('soname') for record in inputs['files'].values() if record.get('kind')=='elf'}&SYSTEM_SONAMES
    sdk=set(SDK_SHARED_NAMES) if relative in ('lib/lean/libLake_shared.so','bin/lean','bin/leanc','bin/lake') else set()
    if relative=='bin/lake':sdk.add('libLake_shared.so')
    require(set(needed)<=allowed_system|sdk,'unexpected DT_NEEDED library')
    if relative in ('lib/lean/libLake_shared.so','bin/lean','bin/leanc'):
        require('libleanshared.so' in needed,'missing SDK runtime dependency')
    if relative=='bin/lake':require('libLake_shared.so' in needed,'missing Lake runtime dependency')
    return needed


def interpreter_policy(relative, text, inputs):
    interpreters=re.findall(r'\[Requesting program interpreter: ([^\]]+)\]',text)
    if relative.startswith('bin/'):
        require(len(interpreters)==1,'missing/ambiguous ELF interpreter')
        expected=inputs['files'].get('ld-linux-x86-64.so.2')
        require(expected is not None and Path(interpreters[0]).is_absolute()
                and str(Path(interpreters[0]).resolve(strict=True))==expected['resolvedPath'],
                'unexpected ELF interpreter')
    else:
        require(not interpreters,'shared library unexpectedly has an interpreter')


def link_candidate_names(relative):
    if relative in STUB_OUTPUTS:return []
    if relative=='lib/lean/libleanshared.so':
        return ['lib/temp/Lean.c.o.export','lib/temp/libleanshell.a','lib/lean/libInit.a','lib/lean/libStd.a',
                'lib/lean/libLean.a','lib/lean/libleancpp.a','runtime/libleanrt_initial-exec.a']
    shared=['lib/lean/'+name for name in SDK_SHARED_NAMES]
    if relative=='lib/lean/libLake_shared.so':return ['lib/lean/libLake.a',*shared]
    if relative=='bin/lean':return ['lib/temp/libleanmain.a',*shared]
    if relative=='bin/lake':return ['lib/temp/LakeMain.c.o.export','lib/lean/libLake_shared.so',*shared]
    if relative=='bin/leanc':return ['lib/lean/libLeanc.a',*shared]
    raise ValueError('unknown link artifact')


def phase_detail(output, descriptor, phase):
    path=output/'receipts'/('phase-'+phase+'.json');regular(path)
    record=json.loads(path.read_text())
    require(record['sdkId']==sha(canonical(descriptor)) and record['phase']==phase,'producer phase identity changed')
    return record['detail']


def approved_link_snapshot(output, descriptor, relative):
    """Use producing receipts, never bless newly observed candidate hashes."""
    b=output/'build/stage1';native=phase_detail(output,descriptor,'native')
    entry=phase_detail(output,descriptor,'entrypoints');known=dict(native['archives'])
    known.update({item['path']:item['sha256'] for item in native['objects']})
    known.update(entry);known.update({name:record['sha256'] for name,record in descriptor['stockFiles'].items()})
    known['lib/temp/Lean.c.o.export']=ROOT_MEMBER['sha256']
    result={}
    for name in link_candidate_names(relative):
        if name in LINK_ORDER:
            path=output/'receipts/link-results'/name.replace('/','_')
            record=json.loads(path.read_text())
            require(record['sdkId']==sha(canonical(descriptor)) and record['artifact']==name,'linked producer identity changed')
            expected=record['sha256']
        else:
            require(name in known,'undeclared candidate link input');expected=known[name]
        path=b/name;regular(path);require(file_hash(path)==expected,'candidate changed since producing phase: '+name)
        result[str(path.resolve())]=expected
    uv=descriptor['nativeDescriptor']['buildConfig']['libuvArchive']
    require(old.file_identity(Path(uv['path']))==uv,'stock libuv link input changed')
    result[uv['resolvedPath']]=uv['sha256']
    for record in descriptor['linkInputs']['files'].values():result[record['resolvedPath']]=record['sha256']
    recheck_link_inputs(descriptor['linkInputs'])
    return result


def driver_commands(log_text, tools):
    commands={name:[] for name in ('cc1','as','collect2')}
    for line in log_text.splitlines():
        tokens=shlex.split(line.strip()) if line.strip().startswith('/') or line.strip().startswith('as ') else []
        if not tokens:continue
        name=Path(tokens[0]).name
        if name not in commands:continue
        path=Path(shutil.which(tokens[0]) or tokens[0]) if '/' not in tokens[0] else Path(tokens[0])
        require(str(path.resolve())==tools[name]['resolvedPath'],'unexpected GCC subprocess')
        require(not any(token.startswith('@') for token in tokens),'unbound response file in GCC command')
        commands[name].append(tokens)
    return commands


def ephemeral_stub_object(relative, log_text, empty_source, tools):
    commands=driver_commands(log_text,tools)
    require(len(commands['collect2'])==1,'missing/ambiguous GCC link driver')
    if relative not in STUB_OUTPUTS:
        require(not commands['cc1'] and not commands['as'],'unexpected compilation during persistent-object link')
        return None
    require(len(commands['cc1'])==1 and len(commands['as'])==1,'stub compiler/assembler trace incomplete')
    cc1=commands['cc1'][0];assembler=commands['as'][0];collect=commands['collect2'][0]
    require([token for token in cc1 if token.startswith('/') and token.endswith('.c')]==[str(empty_source)],'stub source is not exact empty helper')
    regular(empty_source);require(empty_source.read_bytes()==b'','stub source is not empty')
    assembly=old.flag_value(cc1,'-o');obj=old.flag_value(assembler,'-o')
    require(re.fullmatch(r'/tmp/cc[A-Za-z0-9]+\.s',assembly) and re.fullmatch(r'/tmp/cc[A-Za-z0-9]+\.o',obj),
            'unexpected GCC ephemeral output path')
    require(assembler.count(assembly)==1 and collect.count(obj)==1,'stub compiler/assembler/link correlation failed')
    require([token for token in assembler if token.endswith('.s')]==[assembly],'additional assembler source')
    return {'path':obj,'assembly':assembly,'source':str(empty_source),'sourceSha256':sha(b''),
            'class':'fresh-ephemeral-empty-helper','objectHashAvailable':False}


def validate_link_map(relative, map_text, log_text, empty_source, inputs, snapshot, candidate_paths):
    ephemeral=ephemeral_stub_object(relative,log_text,empty_source,inputs['tools'])
    loads=[line.removeprefix('LOAD ').strip() for line in map_text.splitlines() if line.startswith('LOAD ')]
    require(loads,'missing linker LOAD records');observed={};ephemeral_count=0
    for value in loads:
        if ephemeral is not None and value==ephemeral['path']:
            ephemeral_count+=1;continue
        path=Path(value);require(path.is_absolute(),'relative/unbound linker LOAD input')
        resolved=str(path.resolve(strict=True))
        require(resolved in snapshot,'unexpected linker LOAD input: '+value)
        require(file_hash(path)==snapshot[resolved],'linker LOAD input changed: '+value)
        observed[value]={'resolvedPath':resolved,'sha256':snapshot[resolved]}
    if ephemeral is not None:require(ephemeral_count==1,'stub ephemeral object missing/duplicated in link map')
    require(set(candidate_paths)<={record['resolvedPath'] for record in observed.values()},'required candidate input missing from LOAD records')
    return {'loads':observed,'ephemeral':ephemeral,'runtimeClosureValidated':False}


def finish_link_input_check(output, descriptor, relative, snapshot):
    b=output/'build/stage1';label=relative.replace('/','_')
    for path,expected in snapshot.items():require(file_hash(path)==expected,'link input changed during command')
    recheck_link_inputs(descriptor['linkInputs'])
    mapping=output/'receipts/maps'/label;log=output/'receipts/commands'/('link-'+label+'.log')
    result=validate_link_map(relative,mapping.read_text(),log.read_text(),b/'lib/temp/empty.c',descriptor['linkInputs'],snapshot,
                             {str((b/name).resolve()) for name in link_candidate_names(relative)})
    result.update(sdkId=sha(canonical(descriptor)),artifact=relative,sha256=file_hash(b/relative),linkMapSha256=file_hash(mapping))
    write_json(output/'receipts/link-results'/label,result)
    return result


def source_check(source):
    for relative,expected in SOURCE_HASHES.items():
        require(file_hash(source/relative)==expected,'changed pinned build source: '+relative)


def inspect_inputs(args):
    old.reject_build_overrides(os.environ)
    require(platform.system()=='Linux' and platform.machine()=='x86_64','hybrid requires Linux x86_64')
    source=old.verify_pristine(args.source);source_check(source)
    stock=args.stock.resolve(strict=True)
    require(old.run([str(stock/'bin/lean'),'--githash'])==old.PIN,'stock revision mismatch')
    return {'stockFiles':stock_inputs(stock),'supportFiles':package.inventory(stock),'systemInputs':system_inputs(),
            'mimalloc':old.dependency_identity(args.mimalloc_source),'libuv':old.libuv_identity(args.libuv_source),
            'linkInputs':discover_link_inputs()}


def configure_command(output, descriptor, sdk_id):
    native=descriptor['nativeDescriptor'];cmd=old.commands(output,native,sdk_id)[0]
    return cmd+['-DUSE_LAKE=ON','-DLEAN_EXTRA_LAKEFILE_TOML=','-DBSYMBOLIC=ON','-DLLVM=OFF',
                '-DCMAKE_EXPORT_COMPILE_COMMANDS=ON','-DCMAKE_VERBOSE_MAKEFILE=ON',
                '-DGMP_INCLUDE_DIR=/usr/include/x86_64-linux-gnu',
                '-DGMP_LIBRARIES=/usr/lib/x86_64-linux-gnu/libgmp.so']


def hybrid_commands(output, descriptor, sdk_id):
    return [[descriptor['python']['path'],'-B',str(Path(__file__).resolve()),'_step',str(output),phase,sdk_id]
            for phase in PHASES]


def validate_output_location(output, roots):
    for ancestor in (output,*output.parents):require(not ancestor.is_symlink(),'symlinked output ancestor')
    resolved=output.resolve()
    for root in roots:
        source=root.resolve(strict=True)
        require(not resolved.is_relative_to(source) and not source.is_relative_to(resolved),'output overlaps protected input')
    require(not resolved.exists(),'output must not exist')
    return resolved


def descriptor_policy(descriptor):
    native=descriptor['nativeDescriptor'];cfg=native['buildConfig']
    require(set(native['patchedSources'])==set(old.HASHES) and set(native['observerSources'])==set(old.OBSERVER),
            'native source/observer map incomplete')
    require(set(native['dependencies'])=={'mimalloc','libuv'},'exact native dependency set required')
    expected={'generator':'Unix Makefiles','buildType':'Release','cxxStandard':14,'target':'all','stage':1,
              'jobs':1,'observer':True,'useMimalloc':True,'ccache':False}
    for key,value in expected.items():require(cfg.get(key)==value,'native policy changed: '+key)
    require(cfg['bootstrapSdk']==descriptor['stock'],'bootstrap and approved stock differ')
    require(set(cfg['tools'])=={'cmake','make','cc','c++','pkg-config','bash'},'native tool set changed')
    for key in ('cc','c++'):
        item=cfg['tools'][key]
        require(item['path']=='/usr/bin/'+key and item['sha256']==PINNED_TOOLS[item['path']], 'native compiler violates fixed identity')
    for key,name in (('bootstrapLean','lean'),('bootstrapLake','lake'),('cadical','cadical')):
        require(cfg[key]['path']==str(Path(descriptor['stock'])/'bin'/name),'bootstrap invocation changed')
    require(cfg['libuvArchive']['path']==str(Path(descriptor['stock'])/'lib/libuv.a'),'libuv archive selection changed')
    require(descriptor['platform']=='Linux-x86_64' and set(descriptor['extraTools'])=={'ar','readelf','nm'},'platform/tool policy changed')
    for name in old.OBSERVER:require(native['observerSources'][name]==file_hash(HERE/'native'/name),'observer differs from approved source')
    require(descriptor['linkInputs']['readelf']==descriptor['extraTools']['readelf'],'link inspection tool differs')
    require(set(descriptor['linkInputs']['files'])|set(descriptor['linkInputs']['unavailable'])==set(SYSTEM_LINK_NAMES)|{'libstdc++.so','libgmp.so'},'link input discovery set changed')
    old.build_environment(cfg)


def stage(args):
    validate_output_location(args.output,[args.source,args.stock,args.mimalloc_source,args.libuv_source,args.observer])
    approved=inspect_inputs(args)
    output=args.output.absolute();require(not output.exists() and not output.is_symlink(),'destination must be new')
    native_args=SimpleNamespace(source=args.source,output=output,observer=args.observer,bootstrap_sdk=args.stock,
                               mimalloc_source=args.mimalloc_source,libuv_source=args.libuv_source)
    old.stage(native_args)
    native=json.loads((output/'descriptor.json').read_text())
    cfg=native['buildConfig']
    for key in ('cc','c++'): require(cfg['tools'][key]['path']=='/usr/bin/'+key,'compiler path changed')
    tools={key:identity(Path(shutil.which(key) or '/nonexistent/'+key)) for key in ('ar','readelf','nm')}
    descriptor={'kind':KIND,'schemaVersion':1,'builderSha256':file_hash(Path(__file__)),
                'helperSha256':HELPERS,'nativeDescriptor':native,'sourceTree':old.git(output/'source','rev-parse','HEAD^{tree}'),
                'platform':'Linux-x86_64','stock':str(args.stock.resolve()),'stockContentSha256':STOCK_DIGEST,
                'rootMember':ROOT_MEMBER,'nativeTargets':list(NATIVE_TARGETS),'python':identity(sys.executable),
                'extraTools':tools,**approved}
    descriptor_policy(descriptor)
    descriptor['configureTemplate']=configure_command(output,descriptor,'SDK_ID')
    descriptor['commandTemplates']=hybrid_commands(output,descriptor,'SDK_ID')
    descriptor['recipe']=recipe(output,descriptor)
    (output/'descriptor.json').write_bytes(canonical(descriptor)+b'\n')
    sdk_id=sha(canonical(descriptor));(output/'sdk-id').write_text(sdk_id+'\n')
    (output/'receipts').mkdir()
    print(json.dumps({'status':'HYBRID_STAGED_NOT_BUILT','sdkId':sdk_id,'stage':str(output)}))


def read_descriptor(output):
    regular(output/'descriptor.json');regular(output/'sdk-id')
    descriptor=json.loads((output/'descriptor.json').read_text());sdk_id=sha(canonical(descriptor))
    require(descriptor.get('kind')==KIND and descriptor.get('schemaVersion')==1,'wrong descriptor kind/version')
    require((output/'sdk-id').read_text()==sdk_id+'\n','descriptor identity changed')
    require(descriptor['builderSha256']==file_hash(Path(__file__)) and descriptor['helperSha256']==HELPERS,'builder/helper changed')
    for name,value in HELPERS.items():require(file_hash(HERE/name)==value,'helper changed')
    require(descriptor['stockContentSha256']==STOCK_DIGEST and sha(canonical(descriptor['stockFiles']))==STOCK_DIGEST,'stock map changed')
    descriptor_policy(descriptor)
    require(descriptor['nativeTargets']==list(NATIVE_TARGETS) and descriptor['rootMember']==ROOT_MEMBER,'hybrid recipe selection changed')
    require(descriptor['commandTemplates']==hybrid_commands(output,descriptor,'SDK_ID'),'command templates changed')
    require(descriptor['configureTemplate']==configure_command(output,descriptor,'SDK_ID'),'configure template changed')
    require(descriptor['recipe']==recipe(output,descriptor),'recipe changed')
    return descriptor,sdk_id


def verify_stage(output):
    output=output.resolve(strict=True);descriptor,sdk_id=read_descriptor(output)
    native=descriptor['nativeDescriptor'];cfg=native['buildConfig'];source=output/'source'
    require(native['kind']=='u01-instrumented-sdk-source' and native['builderSha256']==HELPERS['build-u01-instrumented-lean.py'],
            'native source staging descriptor changed')
    require(old.generated_c_profile(cfg) is None,'hybrid cannot select O0/O2')
    require(native['upstreamCommit']==old.PIN and native['originalSources']==old.HASHES,'native pin changed')
    require(old.git(source,'rev-parse','HEAD')==old.PIN and old.git(source,'rev-parse','HEAD^{tree}')==descriptor['sourceTree'],'source tree changed')
    require(set(old.git(source,'diff','HEAD','--name-only').splitlines())==set(old.HASHES),'unexpected source changes')
    untracked={'src/runtime/'+name for name in old.OBSERVER}
    generated=source/'src/lakefile.toml'
    if generated.exists():
        regular(generated);regular(output/'build/stage1/lakefile.toml')
        require(generated.read_bytes()==(output/'build/stage1/lakefile.toml').read_bytes(),'configured source TOML changed')
        validate_config(output,descriptor,sdk_id)
        untracked.add('src/lakefile.toml')
    require(set(old.git(source,'ls-files','--others').splitlines())==untracked,'unexpected untracked source')
    source_check(source)
    for relative,expected in native['patchedSources'].items():
        original=subprocess.check_output(['git','-C',str(source),'show',old.PIN+':'+relative])
        require((source/relative).read_bytes()==old.transform(relative,original) and file_hash(source/relative)==expected,'native patch changed')
    for name,expected in native['observerSources'].items():require(file_hash(source/'src/runtime'/name)==expected,'observer changed')
    require(old.dependency_identity(output/old.MIMALLOC_REL)==native['dependencies']['mimalloc'],'mimalloc changed')
    require(old.libuv_identity(output/old.LIBUV_REL)==native['dependencies']['libuv'],'libuv changed')
    require(system_inputs()==descriptor['systemInputs'],'system identity changed')
    recheck_link_inputs(descriptor['linkInputs'])
    for record in [descriptor['python'],*descriptor['extraTools'].values()]:require(identity(record['path'])==record,'extra tool changed')
    for record in [*cfg['tools'].values(),cfg['bootstrapLean'],cfg['bootstrapLake'],cfg['cadical'],cfg['libuvArchive']]:
        require(old.file_identity(Path(record['path']))==record,'native tool/bootstrap changed')
    require((output/'pkgconfig/libuv.pc').read_bytes()==old.libuv_pc(output,cfg)
            and file_hash(output/'pkgconfig/libuv.pc')==cfg['libuvPkgConfigSha256'],'pkg-config input changed')
    require(sorted(p.name for p in (output/'pkgconfig').iterdir())==['libuv.pc'],'unexpected pkg-config input')
    require(cfg['environment']['PKG_CONFIG_LIBDIR']==str(output/'pkgconfig'),'pkg-config selection changed')
    return descriptor,sdk_id


def recipe(output, descriptor):
    b=output/'build/stage1';cfg=descriptor['nativeDescriptor']['buildConfig'];tools=cfg['tools']
    temp=b/'lib/temp';lib=b/'lib/lean';receipts=output/'receipts'
    cc=['/usr/bin/cc'];cflags=['-I',str(b/'include'),'-fstack-clash-protection','-fwrapv','-fPIC',
                           '-fvisibility=hidden','-Wno-unused-command-line-argument','-O3','-DNDEBUG','-DLEAN_EXPORTING']
    modules={}
    for name,source,root in [('LakeMain',output/'source/src/lake/LakeMain.lean',output/'source/src/lake'),
                             ('Leanc',b/'leanc/Leanc.lean',b/'leanc')]:
        base=[cfg['bootstrapLean']['path'],'-j1','-Dexperimental.module=true','--root='+str(root),str(source)]
        modules[name]={'imports':base+['--deps'],
                       'lean':base+['-o',str(lib/(name+'.olean')),'-i',str(lib/(name+'.ilean')),'-c',str(temp/(name+'.c'))],
                       'cc':cc+['-c','-o',str(temp/(name+'.c.o.export')),str(temp/(name+'.c'))]+cflags}
    wrap=[tools['bash']['path'],str(b/'leanc.sh'),'-v']
    shared=['-lstdc++','-Wl,--gc-sections','-Wl,-Bsymbolic','-Wl,-rpath=$ORIGIN/..:$ORIGIN']
    executable=['-lstdc++','-Wl,-rpath=$ORIGIN/../lib:$ORIGIN/../lib/lean','-rdynamic',
                '-lInit_shared','-lleanshared_2','-lleanshared_1','-lleanshared']
    release=['-I'+str(b/'include'),'-O3','-DNDEBUG']
    links={}
    for name in ('libInit_shared.so','libleanshared_1.so','libleanshared_2.so'):
        links['lib/lean/'+name]=wrap+['-shared','-o',str(lib/name),str(temp/'empty.c')]+shared+release
    links['lib/lean/libleanshared.so']=wrap+['-shared','-o',str(lib/'libleanshared.so'),
        '-Wl,--whole-archive',str(temp/'Lean.c.o.export'),str(temp/'libleanshell.a'),'-Wl,--no-whole-archive',
        '-Wl,--start-group','-lInit','-lStd','-lLean','-lleancpp','-Wl,--end-group',str(b/'runtime/libleanrt_initial-exec.a')]+shared+release
    links['lib/lean/libLake_shared.so']=wrap+['-shared','-o',str(lib/'libLake_shared.so'),
        '-Wl,--whole-archive',str(lib/'libLake.a'),'-Wl,--no-whole-archive',
        '-lleanshared','-lleanshared_2','-lleanshared_1','-lInit_shared']+shared+release
    links['bin/lean']=wrap+[str(temp/'libleanmain.a')]+executable+release+['-o',str(b/'bin/lean')]
    links['bin/lake']=wrap+[str(temp/'LakeMain.c.o.export'),'-lLake_shared']+executable+release+['-o',str(b/'bin/lake')]
    links['bin/leanc']=wrap+[str(lib/'libLeanc.a')]+executable+release+['-o',str(b/'bin/leanc')]
    for name,command in links.items():command.append('-Wl,-Map='+str(receipts/'maps'/name.replace('/','_')))
    return {'native':[tools['cmake']['path'],'--build',str(b),'--parallel','1','--verbose','--target',*NATIVE_TARGETS],
            'modules':modules,'archiveLeanc':[descriptor['extraTools']['ar']['path'],'rcs',str(lib/'libLeanc.a'),str(temp/'Leanc.c.o.export')],
            'links':links}


def write_json(path, value):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as handle:handle.write(canonical(value)+b'\n')


def run_command(output, descriptor, label, command, *, env=None, cwd=None):
    require(re.fullmatch(r'[A-Za-z0-9_-]+(?:\.[A-Za-z0-9_-]+)*',label),'invalid command label')
    records=output/'receipts/commands';records.mkdir(parents=True,exist_ok=True)
    logfile=records/(label+'.log');recordfile=records/(label+'.json')
    require(not logfile.exists() and not recordfile.exists(),'command already attempted: '+label)
    start=time.monotonic()
    attempt=json.loads((output/'attempt.json').read_text())
    require(attempt['sdkId']==sha(canonical(descriptor)) and attempt['deadline']==attempt['startMonotonic']+3600,
            'command attempt identity changed')
    require(attempt['startMonotonic']<=start<attempt['deadline'],'command deadline expired before launch')
    environment=env if env is not None else old.build_environment(descriptor['nativeDescriptor']['buildConfig'])
    with logfile.open('xb') as handle:
        require(time.monotonic()<attempt['deadline'],'command deadline expired before launch')
        result=subprocess.run(command,cwd=cwd,env=environment,stdout=handle,stderr=subprocess.STDOUT)
    record={'argv':command,'cwd':str(cwd) if cwd else None,'environment':environment,
            'startMonotonic':start,'endMonotonic':time.monotonic(),'exitCode':result.returncode,'logSha256':file_hash(logfile)}
    write_json(recordfile,record)
    require(result.returncode==0,'hybrid command failed '+label+'; preserved '+str(logfile))
    print(json.dumps({'command':label,'exitCode':0,'receipt':str(recordfile)}),flush=True)
    return logfile


def command_receipt(output, descriptor, label, command, *, env=None, cwd=None):
    directory=output/'receipts/commands';path=directory/(label+'.json');regular(path)
    record=json.loads(path.read_text());log=directory/(label+'.log');regular(log)
    expected_env=env if env is not None else old.build_environment(descriptor['nativeDescriptor']['buildConfig'])
    require(record['argv']==command and record['exitCode']==0 and record['logSha256']==file_hash(log)
            and record['environment']==expected_env and record['cwd']==(str(cwd) if cwd else None),
            'missing/changed executed command receipt: '+label)
    attempt=json.loads((output/'attempt.json').read_text())
    require(attempt['startMonotonic']<=record['startMonotonic']<=record['endMonotonic']<attempt['deadline'],
            'command outside original attempt deadline')
    return log


def verify_copies(output, descriptor):
    b=output/'build/stage1'
    for relative,record in descriptor['stockFiles'].items():
        destination=b/relative
        regular(destination)
        require(destination.stat().st_size==record['bytes'] and file_hash(destination)==record['sha256'],'reused output changed: '+relative)
    modules={str(path.relative_to(b)) for path in (b/'lib/lean').rglob('*')
             if path.is_file() and path.name.endswith(MODULE_SUFFIXES)}
    entry={'lib/lean/LakeMain'+suffix for suffix in MODULE_SUFFIXES}|{'lib/lean/Leanc.olean','lib/lean/Leanc.ilean'}
    expected={name for name,record in descriptor['stockFiles'].items() if record['role']=='reused-module'}
    require(modules-entry==expected,'reused module set changed')
    root=b/'lib/temp/Lean.c.o.export';regular(root)
    require(file_hash(root)==ROOT_MEMBER['sha256'] and root.stat().st_size==ROOT_MEMBER['bytes'],'reused root changed')


def validate_config(output, descriptor, sdk_id):
    b=output/'build/stage1';cfg=descriptor['nativeDescriptor']['buildConfig'];cache=old.cmake_cache(b/'CMakeCache.txt')
    expected={'USE_LAKE':'ON','CCACHE':'OFF','CMAKE_BUILD_TYPE':'Release','STAGE':'1','PREV_STAGE':cfg['bootstrapSdk'],
              'CMAKE_C_COMPILER':'/usr/bin/cc','CMAKE_CXX_COMPILER':'/usr/bin/c++','LEANC_CC':'/usr/bin/cc',
              'CMAKE_C_FLAGS':'','CMAKE_CXX_FLAGS':'','CMAKE_C_FLAGS_RELEASE':'-O3 -DNDEBUG','CMAKE_CXX_FLAGS_RELEASE':'-O3 -DNDEBUG',
              'LEAN_EXTRA_LAKEFILE_TOML':'','BSYMBOLIC':'ON','LLVM':'OFF','USE_MIMALLOC':'ON','LEAN_STANDALONE':'OFF',
              'CMAKE_EXPORT_COMPILE_COMMANDS':'ON','SOLKEY_U01_KERNEL_OBSERVER':'ON','SOLKEY_U01_SDK_ID':sdk_id,
              'GMP_INCLUDE_DIR':'/usr/include/x86_64-linux-gnu','GMP_LIBRARIES':'/usr/lib/x86_64-linux-gnu/libgmp.so'}
    for key,value in expected.items():require(cache.get(key)==value,'configured hybrid mismatch: '+key)
    package_config=old.tomllib.loads((b/'lakefile.toml').read_text())
    require(package_config.get('defaultTargets')==['Init','Std','Lean','Lake','LakeMain','Leanc']
            and not any(key in package_config for key in ('moreLeancArgs','enableArtifactCache','buildType','weakLeancArgs')),
            'unexpected Lake configuration')
    require(package_config.get('srcDir')==str(output/'source/src') and package_config.get('buildDir')==str(b),'configured Lake paths changed')
    script=(b/'leanc.sh').read_text()
    for marker in ('${LEAN_CC:-/usr/bin/cc}','-fstack-clash-protection -fwrapv -fPIC -fvisibility=hidden',
                   '/usr/lib/x86_64-linux-gnu/libgmp.so',cfg['libuvArchive']['path'],'-lpthread -ldl -lrt -lm -ldl -pthread'):
        require(marker in script,'configured linker wrapper changed: '+marker)
    require('LD_PRELOAD' not in script and 'ccache' not in script.replace("# ccache doesn't like linker flags being passed here",''),
            'unexpected linker wrapper')
    require('"/usr/bin/cc"' in (b/'leanc/Leanc.lean').read_text(),'configured Leanc compiler changed')
    for relative in ('kernel/CMakeFiles/kernel.dir/flags.make','runtime/CMakeFiles/leanrt.dir/flags.make','runtime/CMakeFiles/leanrt_initial-exec.dir/flags.make'):
        flags=(b/relative).read_text()
        require('# compile CXX with /usr/bin/c++' in flags and '-O3 -DNDEBUG' in flags
                and '-fPIC' in flags and '-fvisibility=hidden' in flags and '-fvisibility-inlines-hidden' in flags,'native C++ flags changed')
    headers={}
    for path in sorted((b/'include/lean').rglob('*')):
        require(not path.is_symlink(),'configured header symlink')
        if path.is_file():
            regular(path);headers[str(path.relative_to(b/'include/lean'))]=file_hash(path)
    require({'lean.h','config.h','version.h','mimalloc.h'}.issubset(headers),'configured headers incomplete')
    result={'cacheSha256':file_hash(b/'CMakeCache.txt'),'wrapperSha256':file_hash(b/'leanc.sh'),
            'headers':headers,'leancSourceSha256':file_hash(b/'leanc/Leanc.lean'),'githashHeaderSha256':file_hash(b/'githash.h')}
    previous=output/'receipts/phase-configure.json'
    if previous.exists():
        regular(previous)
        require(json.loads(previous.read_text())['detail']==result,'configured files changed after validation')
    return result


def native_archives(b):
    return [b/'lib/lean'/name for name in ('libleancpp.a','libleanrt.a','libleanmanifest.a')]+[
        b/'lib/temp'/name for name in ('libleancpp_1.a','libleanshell.a','libleaninitialize.a','libleanmain.a')]+[b/'runtime/libleanrt_initial-exec.a']


def normalize_native_argv(argv, directory, build_root):
    """Only CMake's exact dependency-file block may differ from its database."""
    if '-MD' not in argv:
        require('-MT' not in argv and '-MF' not in argv,'partial compiler dependency flags')
        return tuple(argv)
    require(all(argv.count(flag)==1 for flag in ('-MD','-MT','-MF')),'duplicate compiler dependency flags')
    obj=old.flag_value(argv,'-o')
    target=str((Path(directory)/obj).relative_to(build_root))
    index=argv.index('-MD')
    require(argv[index:index+5]==['-MD','-MT',target,'-MF',obj+'.d'],'unexpected compiler dependency paths/order')
    return tuple(argv[:index]+argv[index+5:])


def validate_native(output, descriptor):
    b=output/'build/stage1';command=descriptor['recipe']['native']
    log=command_receipt(output,descriptor,'native',command)
    executed={}
    for line in log.read_text(errors='strict').splitlines():
        parts=line.split(' && ');text=parts[-1]
        if text.startswith(('/usr/bin/cc ','/usr/bin/c++ ')):
            directory=b
            if len(parts)>1:
                change=shlex.split(parts[-2])
                require(len(change)==2 and change[0]=='cd','unexpected native compiler shell prefix')
                directory=Path(change[1])
            require(directory.is_absolute() and directory.is_relative_to(b),'native compiler directory outside build')
            actual=shlex.split(text)
            executed[(str(directory),normalize_native_argv(actual,directory,b))]=actual
    records=json.loads((b/'compile_commands.json').read_text());objects=[];seen=set();targets=set();observers=set()
    for entry in records:
        argv=entry.get('arguments') or shlex.split(entry['command'])
        target=re.search(r'CMakeFiles/([^/]+)\.dir/',old.flag_value(argv,'-o'))
        require(target is not None,'unrecognized native compiler output')
        if target.group(1) not in OBJECT_TARGETS:continue
        target=target.group(1);targets.add(target)
        key=(entry['directory'],normalize_native_argv(argv,entry['directory'],b))
        require(key in executed,'native command not executed: '+entry['file'])
        require(argv[0]==('/usr/bin/cc' if entry['file'].endswith('/empty.c') else '/usr/bin/c++'),'native compiler changed')
        optimization=[arg for arg in argv if arg.startswith('-O')]
        require(optimization and set(optimization)=={'-O3'} and '-DNDEBUG' in argv,'native optimization changed')
        if argv[0]=='/usr/bin/c++':
            require({'-fPIC','-fvisibility=hidden','-fvisibility-inlines-hidden'}.issubset(argv),'native PIC/visibility changed')
        else:
            require(target=='leanmanifest' and Path(entry['file'])==b/'temp/empty.c'
                    and Path(entry['file']).read_bytes()==b'','unexpected native C helper')
        if target=='leanrt':require('-ftls-model=local-exec' in argv,'static runtime TLS changed')
        elif target=='leanrt_initial-exec':require('-ftls-model=initial-exec' in argv and '-ftls-model=local-exec' not in argv,'shared runtime TLS changed')
        source=Path(entry['file']);require(source.is_relative_to(output/'source') or source.is_relative_to(output/'build'),'native source outside candidate')
        obj=Path(entry['directory'])/old.flag_value(argv,'-o');regular(obj);elf_symbols(obj.read_bytes())
        require(obj not in seen,'duplicate native object');seen.add(obj)
        if source.name=='u01_kernel_observer.cpp':observers.add(target)
        objects.append({'path':str(obj.relative_to(b)),'source':str(source),'sha256':file_hash(obj),'argv':executed[key],'databaseArgv':argv})
    require(targets==OBJECT_TARGETS and observers=={'leanrt','leanrt_initial-exec'},'native target/observer coverage incomplete')
    actual={p for p in b.rglob('*.o') if '/CMakeFiles/' in str(p) and any('/'+name+'.dir/' in str(p) for name in OBJECT_TARGETS)}
    require(actual==seen,'native object coverage differs')
    for path in native_archives(b):regular(path);require(path.read_bytes()[:8]==b'!<arch>\n','missing native archive')
    return {'objects':objects,'archives':{str(path.relative_to(b)):file_hash(path) for path in native_archives(b)}}


def validate_entrypoints(output, descriptor):
    b=output/'build/stage1';verify_copies(output,descriptor)
    env=old.build_environment(descriptor['nativeDescriptor']['buildConfig']);env['LEAN_PATH']=str(b/'lib/lean')
    companions={'LakeMain':MODULE_SUFFIXES,'Leanc':('.olean','.ilean')}
    result={}
    for name,commands in descriptor['recipe']['modules'].items():
        for kind,command in commands.items():command_receipt(output,descriptor,name+'-'+kind,command,env=env)
        for suffix in MODULE_SUFFIXES:
            path=b/'lib/lean'/(name+suffix)
            require(path.exists()==(suffix in companions[name]),'entrypoint companion mismatch: '+str(path))
            if path.exists():regular(path);result[str(path.relative_to(b))]=file_hash(path)
        for suffix in ('.c','.c.o.export'):
            path=b/'lib/temp'/(name+suffix);regular(path);result[str(path.relative_to(b))]=file_hash(path)
        elf_symbols((b/'lib/temp'/(name+'.c.o.export')).read_bytes())
    command_receipt(output,descriptor,'archive-Leanc',descriptor['recipe']['archiveLeanc'])
    regular(b/'lib/lean/libLeanc.a');result['lib/lean/libLeanc.a']=file_hash(b/'lib/lean/libLeanc.a')
    return result


def elf_dynamic(output, descriptor, path, label):
    command=[descriptor['extraTools']['readelf']['path'],'-h','-l','-d',str(path)]
    log=run_command(output,descriptor,label,command);text=log.read_text()
    require('Advanced Micro Devices X86-64' in text and 'ELF64' in text and 'TEXTREL' not in text,'invalid linked ELF/PIC')
    return text


def observer_symbols(output, descriptor, path, label):
    command=[descriptor['extraTools']['nm']['path'],'-C','--defined-only',str(path)]
    text=run_command(output,descriptor,label,command).read_text()
    for name in ('ensure_initialized','begin','end'):
        matches=[line for line in text.splitlines() if re.search(r' [Tt] lean::u01_kernel_observer_'+name+r'\(',line)]
        require(len(matches)==1,'observer definition missing/duplicate in '+str(path)+': '+name)
    return file_hash(path)


def validate_links(output, descriptor):
    b=output/'build/stage1';result={}
    for relative in LINK_ORDER:
        command=descriptor['recipe']['links'][relative]
        label=relative.replace('/','_');command_receipt(output,descriptor,'link-'+label,command)
        path=b/relative;regular(path)
        text=elf_dynamic(output,descriptor,path,'elf-'+label)
        interpreter_policy(relative,text,descriptor['linkInputs'])
        needed=needed_policy(relative,text,descriptor['linkInputs'])
        link_inputs=json.loads((output/'receipts/link-results'/label).read_text())
        require(link_inputs['sdkId']==sha(canonical(descriptor)) and link_inputs['artifact']==relative
                and link_inputs['sha256']==file_hash(path),'linked producer receipt changed')
        expected='$ORIGIN/..:$ORIGIN' if relative.startswith('lib/') else '$ORIGIN/../lib:$ORIGIN/../lib/lean'
        require('['+expected+']' in text,'linked RPATH changed')
        if relative.startswith('lib/'):
            require('SYMBOLIC' in text,'shared symbol binding changed')
        mapping=output/'receipts/maps'/label;regular(mapping);maptext=mapping.read_text()
        require(file_hash(mapping)==link_inputs['linkMapSha256'],'link map changed after input validation')
        require(str(descriptor['stock'])+'/lib/lean/' not in maptext,'stock native/shared linker resolution')
        require(str(output/'source')+'/../' not in maptext,'unexpected linker source resolution')
        if relative=='lib/lean/libleanshared.so':
            for name in ARCHIVES[:3]:require(str(b/'lib/lean'/name) in maptext,'missing reused archive in link map')
            require(str(b/'runtime/libleanrt_initial-exec.a') in maptext and str(b/'lib/lean/libleancpp.a') in maptext,'missing fresh native library')
        if relative=='lib/lean/libLake_shared.so':require(str(b/'lib/lean/libLake.a') in maptext,'Lake archive missing from link map')
        # -v exposes the actual final compiler command, not only the wrapper invocation.
        log=(output/'receipts/commands'/('link-'+label+'.log')).read_text()
        require('/usr/bin/cc ' in log and '-fstack-clash-protection' in log and '-fwrapv' in log and '-fPIC' in log,'actual linker compiler flags missing')
        result[relative]={'sha256':file_hash(path),'linkMapSha256':file_hash(mapping),'readelfSha256':sha(text.encode()),'needed':needed,
                          'linkInputsSha256':sha(canonical(link_inputs)),'runtimeClosureValidated':False}
    for relative in ('lib/lean/libleanshared.so','lib/lean/libleanrt.a','runtime/libleanrt_initial-exec.a'):
        observer_symbols(output,descriptor,b/relative,'observer-'+relative.replace('/','_'))
    exports=run_command(output,descriptor,'kernel-exports',[descriptor['extraTools']['nm']['path'],'-D','--defined-only',str(b/'lib/lean/libleanshared.so')]).read_text()
    for name in ('lean_add_decl','lean_add_decl_without_checking','lean_initialize_runtime_module'):
        require(len([line for line in exports.splitlines() if line.split()[-1:]==[name]])==1,'kernel export missing/duplicate: '+name)
    return result


def expected_entry_files():
    return {'lib/lean/LakeMain'+suffix for suffix in MODULE_SUFFIXES}|{
        'lib/lean/Leanc.olean','lib/lean/Leanc.ilean','lib/lean/libLeanc.a',
        'lib/temp/LakeMain.c','lib/temp/LakeMain.c.o.export','lib/temp/Leanc.c','lib/temp/Leanc.c.o.export'}


def construction_inventory(output, descriptor, native):
    b=output/'build/stage1';records={}
    support=json.loads((output/'receipts/support.json').read_text())
    require(support['files']==descriptor['supportFiles'],'support receipt changed')
    native_objects={item['path'] for item in native['objects']}
    native_libraries=set(native['archives'])
    final_links=set(descriptor['recipe']['links'])
    entries=expected_entry_files()
    for path in sorted(b.rglob('*')):
        relative=str(path.relative_to(b))
        if path.is_symlink():
            require(relative=='src/lean' and path.resolve()==(output/'source/src').resolve(),'unexpected construction symlink')
            records[relative]={'class':'configured-source-header','symlink':os.readlink(path)}
            continue
        if path.is_dir():continue
        regular(path)
        roles=[]
        if relative in descriptor['stockFiles']:roles.append(descriptor['stockFiles'][relative]['role'])
        if relative in descriptor['supportFiles'] or relative=='bin/cadical':roles.append('unchanged-support')
        if relative=='lib/temp/Lean.c.o.export':roles.append('reused-member')
        if relative in native_objects or relative in native_libraries:roles.append('fresh-native')
        if relative in final_links:roles.append('freshly-linked')
        if relative in entries:roles.append('fresh-entrypoint')
        if relative=='bin/leanmake':
            require(path.read_bytes()==(output/'source/src/bin/leanmake').read_bytes(),'configured leanmake changed')
            roles.append('configured-source-header')
        if not roles:
            # CMake's generated control files and fresh headers are bound too;
            # compiled SDK outputs cannot hide in this administrative class.
            require(not (relative.startswith(('bin/','lib/lean/','lib/temp/')) and relative!='lib/temp/empty.c')
                    and not relative.endswith(('.o','.a','.so','.olean','.ir')),'unclassified compiled output: '+relative)
            roles.append('configured-source-header')
        require(len(roles)==1,'multiply classified output: '+relative)
        records[relative]={'class':roles[0],'bytes':path.stat().st_size,'sha256':file_hash(path)}
    required=set(descriptor['stockFiles'])|set(descriptor['supportFiles'])|native_objects|native_libraries|final_links|entries|{'lib/temp/Lean.c.o.export','lib/temp/empty.c','bin/cadical'}
    require(required.issubset(records),'construction artifact set incomplete')
    require((b/'lib/temp/empty.c').read_bytes()==b'','nonempty linker helper')
    for relative,record in descriptor['supportFiles'].items():
        path=b/relative
        require(file_hash(path)==record['sha256'] and path.stat().st_size==record['bytes']
                and stat.S_IMODE(path.stat().st_mode)==record['mode'],'packaged support changed')
    require(file_hash(b/'bin/cadical')==descriptor['nativeDescriptor']['buildConfig']['cadical']['sha256'],'cadical changed')
    return records


def validate_step(output, step):
    descriptor,sdk_id=verify_stage(output)
    if step=='configure':
        command_receipt(output,descriptor,'configure',configure_command(output,descriptor,sdk_id))
        return validate_config(output,descriptor,sdk_id)
    if step=='native':return validate_native(output,descriptor)
    if step=='copy':
        verify_copies(output,descriptor)
        return {'stockContentSha256':STOCK_DIGEST,'rootSha256':ROOT_MEMBER['sha256']}
    if step=='entrypoints':return validate_entrypoints(output,descriptor)
    if step=='link':return validate_links(output,descriptor)
    if step=='revalidate':
        stock=Path(descriptor['stock']);cfg=descriptor['nativeDescriptor']['buildConfig']
        require(stock_inputs(stock)==descriptor['stockFiles'],'stock input changed')
        require(package.inventory(stock)==descriptor['supportFiles'],'support input changed')
        require({str(p.relative_to(stock)):old.digest_file(p) for p in sorted((stock/'lib').rglob('*')) if p.is_file()}==cfg['bootstrapLibraryInputs'],
                'bootstrap library changed')
        select_lean_root(stock/'lib/lean/libLean.a',descriptor['rootMember'])
        return {'stockContentSha256':STOCK_DIGEST,'sdkId':sdk_id}
    raise ValueError('unknown validation step: '+step)


def copy_inputs(output, descriptor):
    stock=Path(descriptor['stock']);b=output/'build/stage1'
    require(stock_inputs(stock)==descriptor['stockFiles'],'stock changed before copy')
    for relative,record in descriptor['stockFiles'].items():
        destination=package.check_destination(b,relative);destination.parent.mkdir(parents=True,exist_ok=True)
        with (stock/relative).open('rb') as source,destination.open('xb') as target:shutil.copyfileobj(source,target,1024*1024)
        require(file_hash(destination)==record['sha256'],'stock copy mismatch')
    root=b/'lib/temp/Lean.c.o.export';root.parent.mkdir(parents=True,exist_ok=True)
    with root.open('xb') as handle:handle.write(select_lean_root(stock/'lib/lean/libLean.a',descriptor['rootMember']))
    require(package.inventory(stock)==descriptor['supportFiles'],'support changed before copy')
    package.package(stock,b,output/'receipts/support.json')
    require(package.inventory(stock)==descriptor['supportFiles'],'support changed after copy')
    require(stock_inputs(stock)==descriptor['stockFiles'],'stock changed after copy')
    # copy-cadical is a native target dependency. Require its exact output;
    # do not overwrite or import another executable.
    regular(b/'bin/cadical')
    require(file_hash(b/'bin/cadical')==descriptor['nativeDescriptor']['buildConfig']['cadical']['sha256'],'cadical missing/changed')


def require_guard(output, sdk_id):
    regular(output/'attempt.json');attempt=json.loads((output/'attempt.json').read_text())
    require(attempt['sdkId']==sdk_id and attempt['deadline']==attempt['startMonotonic']+3600,'invalid single-use attempt')
    require(time.monotonic()<attempt['deadline'],'hybrid deadline expired')
    parent=os.getppid();arguments=(Path('/proc')/str(parent)/'cmdline').read_bytes().split(b'\0')
    require(len(arguments)>=7 and arguments[2]==os.fsencode(str(HERE/'build-u01-instrumented-lean.py'))
            and arguments[3]==b'_u01-supervisor','step requires independent supervisor')
    require(float(arguments[5])==attempt['deadline'],'step deadline differs from supervisor')
    fd=int(arguments[4]);held=Path('/proc')/str(parent)/'fd'/str(fd)
    require(held.resolve()==old.LOCK.resolve(),'supervisor does not retain repository lock descriptor')
    return attempt


def internal_step(output, step, sdk_id):
    output=output.resolve(strict=True);require(step in PHASES,'unknown internal phase')
    attempt=require_guard(output,sdk_id)
    descriptor,actual_id=verify_stage(output);require(actual_id==sdk_id,'wrong step identity')
    index=PHASES.index(step);receipt=output/'receipts'/('phase-'+step+'.json')
    require(not receipt.exists() and not receipt.is_symlink(),'phase already completed/attempted')
    completed=[name for name in PHASES if (output/'receipts'/('phase-'+name+'.json')).exists()]
    require(completed==list(PHASES[:index]),'phase order mismatch')
    for name in completed:
        previous=json.loads((output/'receipts'/('phase-'+name+'.json')).read_text())
        require(previous['sdkId']==sdk_id and previous['phase']==name,'previous phase identity changed')
    # An interrupted step has a durable poison marker even before its first command.
    with (output/'receipts'/('started-'+step)).open('x') as marker:marker.write(sdk_id+'\n')
    b=output/'build/stage1';cfg=descriptor['nativeDescriptor']['buildConfig']
    if step=='revalidate':
        require(not b.exists() and not b.is_symlink(),'candidate build directory already exists')
        detail=validate_step(output,step)
    elif step=='configure':
        require(not b.exists() and not b.is_symlink(),'candidate configuration is not fresh')
        run_command(output,descriptor,'configure',configure_command(output,descriptor,sdk_id))
        detail=validate_step(output,step)
        require(not any((b/'lib').rglob('*.o')) and not any((b/'lib').rglob('*.olean')),'configure reused candidate outputs')
    elif step=='native':
        run_command(output,descriptor,'native',descriptor['recipe']['native'])
        detail=validate_step(output,step)
    elif step=='copy':
        copy_inputs(output,descriptor);detail=validate_step(output,step)
    elif step=='entrypoints':
        verify_copies(output,descriptor)
        env=old.build_environment(cfg);env['LEAN_PATH']=str(b/'lib/lean')
        for name,commands in descriptor['recipe']['modules'].items():
            for suffix in MODULE_SUFFIXES:require(not (b/'lib/lean'/(name+suffix)).exists(),'stale entrypoint companion')
            require(not (b/'lib/temp'/(name+'.c')).exists() and not (b/'lib/temp'/(name+'.c.o.export')).exists(),'stale entrypoint C/object')
            imports=run_command(output,descriptor,name+'-imports',commands['imports'],env=env)
            paths=[line.strip() for line in imports.read_text().splitlines() if line.strip()]
            require(paths,'bootstrap import discovery returned no dependencies')
            for line in paths:
                path=Path(line)
                require(path.is_absolute() and path.is_relative_to(b/'lib/lean') and str(path.relative_to(b)) in descriptor['stockFiles'],
                        'bootstrap import outside complete verified module set: '+line)
                regular(path)
            run_command(output,descriptor,name+'-lean',commands['lean'],env=env)
            run_command(output,descriptor,name+'-cc',commands['cc'],env=env)
        require(not (b/'lib/lean/libLeanc.a').exists(),'stale Leanc archive')
        run_command(output,descriptor,'archive-Leanc',descriptor['recipe']['archiveLeanc'])
        detail=validate_step(output,step)
    elif step=='link':
        (output/'receipts/maps').mkdir()
        with (b/'lib/temp/empty.c').open('xb'):pass
        for relative in LINK_ORDER:
            command=descriptor['recipe']['links'][relative]
            require(not (b/relative).exists() and not (b/relative).is_symlink(),'stale linked output')
            snapshot=approved_link_snapshot(output,descriptor,relative)
            run_command(output,descriptor,'link-'+relative.replace('/','_'),command)
            finish_link_input_check(output,descriptor,relative,snapshot)
        detail=validate_step(output,step)
    else:
        validate_step(output,'revalidate')
        validate_config(output,descriptor,sdk_id)
        native=validate_native(output,descriptor);entrypoints=validate_entrypoints(output,descriptor)
        require(native==phase_detail(output,descriptor,'native'),'native artifacts changed after producing phase')
        require(entrypoints==phase_detail(output,descriptor,'entrypoints'),'entrypoints changed after producing phase')
        link_receipt=json.loads((output/'receipts/phase-link.json').read_text())['detail']
        for relative,record in link_receipt.items():
            require(file_hash(b/relative)==record['sha256'],'linked output changed before seal')
            require(file_hash(output/'receipts/maps'/relative.replace('/','_'))==record['linkMapSha256'],'link map changed before seal')
            stored=json.loads((output/'receipts/link-results'/relative.replace('/','_')).read_text())
            require(sha(canonical(stored))==record['linkInputsSha256'],'link input receipt changed before seal')
            snapshot=approved_link_snapshot(output,descriptor,relative)
            for path,expected in snapshot.items():require(file_hash(path)==expected,'link input changed before seal')
        files=construction_inventory(output,descriptor,native)
        detail={'status':'HYBRID_BUILT_NOT_ACCEPTED','sdkId':sdk_id,'files':files,
                'fileManifestSha256':sha(canonical(files)),'abiValidated':False,'observerValidated':False,'measurementAccepted':False}
        require(time.monotonic()<attempt['deadline'],'construction validation exceeded budget')
    require(time.monotonic()<attempt['deadline'],'phase exceeded original budget')
    write_json(receipt,{'phase':step,'sdkId':sdk_id,'completedMonotonic':time.monotonic(),'detail':detail})
    print(json.dumps({'phase':step,'status':'PASS_NOT_SDK_ACCEPTANCE','sdkId':sdk_id}),flush=True)


def build(args):
    require(args.timeout_seconds==3600,'hybrid requires original 3600-second maximum')
    require(platform.system()=='Linux' and platform.machine()=='x86_64','hybrid requires Linux x86_64')
    require(len(os.sched_getaffinity(0))==1,'hybrid requires one CPU affinity')
    old.reject_build_overrides(os.environ)
    require(len(Path('/proc/swaps').read_text().splitlines())==1,'swap must be disabled')
    memory={line.split(':')[0]:int(line.split()[1]) for line in Path('/proc/meminfo').read_text().splitlines()}
    require(memory['MemTotal']>=16*1024*1024 and memory['MemAvailable']>=14*1024*1024,'host/OS memory headroom gate failed')
    output=args.output.resolve(strict=True)
    old.LOCK.parent.mkdir(parents=True,exist_ok=True)
    with old.LOCK.open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        start=time.monotonic();deadline=start+3600
        descriptor,sdk_id=read_descriptor(output)
        require(not (output/'build/stage1').exists() and not (output/'build/stage1').is_symlink(),'candidate already configured')
        require(not any((output/'receipts').iterdir()),'candidate has previous receipts')
        write_json(output/'attempt.json',{'sdkId':sdk_id,'startMonotonic':start,'deadline':deadline})
        environment=old.build_environment(descriptor['nativeDescriptor']['buildConfig'])
        old.execute_profile_commands(hybrid_commands(output,descriptor,sdk_id),environment,deadline,lock.fileno(),None)
        final=json.loads((output/'receipts/phase-seal.json').read_text())
        require(final['sdkId']==sdk_id and final['detail']['status']=='HYBRID_BUILT_NOT_ACCEPTED' and time.monotonic()<deadline,
                'hybrid construction did not finish within original deadline')
        print(json.dumps({'status':'HYBRID_BUILT_NOT_ACCEPTED','sdkId':sdk_id,'sdk':str(output/'build/stage1'),
                          'receipt':str(output/'receipts/phase-seal.json')}))


def main():
    if len(sys.argv)==5 and sys.argv[1]=='_step':
        internal_step(Path(sys.argv[2]),sys.argv[3],sys.argv[4]);return
    parser=argparse.ArgumentParser(description=__doc__);sub=parser.add_subparsers(dest='operation',required=True)
    for action in ('inspect-inputs','stage'):
        cmd=sub.add_parser(action)
        for key in ('source','stock','mimalloc-source','libuv-source'):cmd.add_argument('--'+key,type=Path,required=True)
        if action=='stage':
            cmd.add_argument('--observer',type=Path,required=True);cmd.add_argument('--output',type=Path,required=True)
    cmd=sub.add_parser('inspect');cmd.add_argument('--output',type=Path,required=True)
    cmd=sub.add_parser('build');cmd.add_argument('--output',type=Path,required=True);cmd.add_argument('--timeout-seconds',type=int,required=True)
    args=parser.parse_args()
    if args.operation=='build':build(args)
    elif args.operation=='inspect':
        descriptor,sdk_id=verify_stage(args.output)
        print(json.dumps({'sdkId':sdk_id,'commands':hybrid_commands(args.output.resolve(),descriptor,sdk_id)}))
    elif args.operation=='inspect-inputs':
        result=inspect_inputs(args);print(json.dumps({'status':'INPUT_IDENTITIES_NOT_ABI_VALIDATED','stockFiles':len(result['stockFiles']),
                                                     'stockContentSha256':STOCK_DIGEST,'supportFiles':len(result['supportFiles'])}))
    else:
        old.LOCK.parent.mkdir(parents=True,exist_ok=True)
        with old.LOCK.open('a') as lock:
            fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB);stage(args)


if __name__=='__main__':main()
