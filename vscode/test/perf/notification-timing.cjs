'use strict';
const {performance}=require('node:perf_hooks');

// Stop at client receipt, not at a later promise continuation: paired streams
// allow the server to do more synchronous work after delivering a notification.
function notificationTiming({waiters,accept,send,now=()=>performance.now(),timeoutMs=5000}){
  const startedAt=now();
  return new Promise((resolve,reject)=>{
    const cleanup=()=>{clearTimeout(timer);waiters.delete(receive);};
    const receive=params=>{
      try{
        if(!accept(params))return;
        const receivedAt=now();cleanup();
        resolve({params,startedAt,receivedAt,elapsedMs:receivedAt-startedAt});
      }catch(error){cleanup();reject(error);}
    };
    const timer=setTimeout(()=>{cleanup();reject(new Error('No post-analysis diagnostics'));},timeoutMs);
    waiters.add(receive);
    try{send();}catch(error){cleanup();reject(error);}
  });
}
module.exports={notificationTiming};
