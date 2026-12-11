'use strict';
const {failure,cancellable}=require('../rpc.cjs');
const {counterExampleItems,DEFAULT_DEPTH}=require('../counterexample.cjs');

// Wire request: dafny/counterExample (Dafny's DafnyCounterExampleHandler).
// {textDocument:{uri,version?},counterExampleDepth?} -> [{position,variables}]
// Like Dafny, the handler waits for verification of the current document
// version that is already running, then reads its latest results; it never
// starts verification. An unknown document or a document without refuted,
// validated model evidence yields []. Evidence exists only when the
// solidityLean.counterexamples setting (or a verify request) asked for it.
function createHandler(service){
  return async (params,id)=>{
    const controller=new AbortController(),signal=controller.signal;
    service.requests.set(id,controller);
    try{
      if(service.closed)throw failure('Server is not initialized',-32002);
      const ref=params?.textDocument;
      if(!ref||typeof ref.uri!=='string')throw failure('Invalid counterexample request',-32602);
      const depth=params.counterExampleDepth??DEFAULT_DEPTH;
      if(!Number.isSafeInteger(depth)||depth<0)throw failure('Invalid counterexample depth',-32602);
      const doc=service.docs.get(ref.uri);if(!doc)return [];
      if(ref.version!==undefined&&ref.version!==null&&ref.version!==doc.version)throw failure('Document content changed',-32801);
      const version=doc.version,generation=service.generation;
      for(let pending=doc.verifyPromise;pending;){
        try{await cancellable(pending,signal);}catch(error){if(signal.aborted)throw failure('Request cancelled',-32800);}
        if(doc.verifyPromise===pending)break;pending=doc.verifyPromise;
      }
      if(signal.aborted)throw failure('Request cancelled',-32800);
      if(!service.current(doc,version,generation))throw failure('Document content changed',-32801);
      return counterExampleItems(doc.report,{depth});
    }finally{service.requests.delete(id);}
  };
}
function register(server){server.onRequest('dafny/counterExample',createHandler(server.service));}
module.exports={register,createHandler};
