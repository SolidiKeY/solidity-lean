// Test worker for WorkerPool scheduling tests: real child process and IPC, no
// compiler or verifier. A task waits `delayMs`, then answers with its label,
// process id and wall-clock interval, or fails when `fail` is set. A task with
// `results` answers a verifier-shaped report for its selected obligation.
'use strict';
process.on('message',task=>{
  if(task.action==='shutdown'){process.exit(0);}
  const start=Date.now();
  setTimeout(()=>{
    if(task.fail){process.send({id:task.id,error:{message:String(task.fail)}});return;}
    const base={label:task.label,pid:process.pid,start,end:Date.now(),directory:task.directory,requestDeadline:task.requestDeadline};
    if(task.action==='verify'){
      const {contract,function:fn,listing}=task.options||{};
      // Without explicit rows, one obligation per `function name(` of the first contract in the text.
      const text=task.text||'',name=/contract (\w+)/.exec(text)?.[1],sourceHash=require('node:crypto').createHash('sha256').update(text).digest('hex');
      const derived=[...text.matchAll(/function (\w+)\(/g)].map((m,i)=>({source:task.source,sourceHash,contract:name,function:m[1],signature:m[1]+'()',sourceId:i+2}));
      const rows=(task.rows||derived).filter(row=>(!contract||row.contract===contract)&&(!fn||(row.signature||row.function)===fn));
      process.send({id:task.id,result:{results:rows.map(row=>({...row,status:listing?'ready':row.answer||'proved',answer:undefined,workerPid:process.pid,startedAt:start,endedAt:Date.now()})),errors:task.errors||[],backend:{workerPid:process.pid,kind:'stub'}}});
    }else process.send({id:task.id,result:base});
  },task.delayMs||0);
});
process.on('disconnect',()=>process.exit(0));
