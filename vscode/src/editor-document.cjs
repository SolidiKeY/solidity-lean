// Shared editor eligibility; compiler/RPC source admission is unchanged.
'use strict';
const {extname,basename}=require('node:path');
const selector={scheme:'file',language:'solidity',pattern:'**/*.sol'};
// Project files that own Solidity sources (see project.cjs discover). Clients
// watch them so an edit re-resolves includes, remappings and solver options.
const projectFiles=['foundry.toml','remappings.txt'];
const projectWatchPattern=`**/{${projectFiles.join(',')}}`;
function isSolidityFile(doc){return !!doc&&!doc.isClosed&&doc.languageId==='solidity'&&doc.uri?.scheme==='file'&&typeof doc.uri.fsPath==='string'&&extname(doc.uri.fsPath).toLowerCase()==='.sol';}
function isProjectFile(uri){return uri?.scheme==='file'&&typeof uri.fsPath==='string'&&projectFiles.includes(basename(uri.fsPath));}
module.exports={selector,isSolidityFile,projectFiles,projectWatchPattern,isProjectFile};
