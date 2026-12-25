'use strict';
const {isDeepStrictEqual}=require('node:util');
const {bindFeatures}=require('./feature-bindings.cjs');
const specs=[
  {
    "id": "callsite:src/extension.ts:21:24:createOutputChannel",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "createOutputChannel",
      "line": 21,
      "column": 24,
      "expression": "window.createOutputChannel(ExtensionConstants.ChannelName)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/extension.ts",
        "sha256": "80c155c3e3d688310563d1f08de30a3f57f7be9a1fdc480fc6bd84a5e33ee16e"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "ordinary output preserves unrelated-folder picker ownership"
      }
    ]
  },
  {
    "id": "callsite:src/extension.ts:48:5:registerTextDocumentContentProvider",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerTextDocumentContentProvider",
      "line": 48,
      "column": 5,
      "expression": "workspace.registerTextDocumentContentProvider('dafny', {\n      // eslint-disable-next-line @typescript-eslint/no-unused-vars\n      provideTextDocumentContent: function(uri: Uri, token: CancellationToken) {\n        return '// Viewing Dafny libraries in the Dafny IDE is not yet supported.';\n      }\n    })"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/extension.ts",
        "sha256": "80c155c3e3d688310563d1f08de30a3f57f7be9a1fdc480fc6bd84a5e33ee16e"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/code-lens.test.cjs",
        "name": "client routes current selections through extension controller without a second provider"
      }
    ]
  },
  {
    "id": "callsite:src/extension.ts:57:5:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 57,
      "column": 5,
      "expression": "commands.registerCommand(DafnyCommands.RestartServer, restartServer)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/extension.ts",
        "sha256": "80c155c3e3d688310563d1f08de30a3f57f7be9a1fdc480fc6bd84a5e33ee16e"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "rapid server configuration changes reopen only the newest generation and disposal suppresses delayed opens"
      }
    ]
  },
  {
    "id": "callsite:src/language/customPathInstaller.ts:73:7:showInformationMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showInformationMessage",
      "line": 73,
      "column": 7,
      "expression": "window.showInformationMessage(`Using ${acopyofDafny} as Dafny executable`)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/customPathInstaller.ts",
        "sha256": "650109ac9501be32d720c5593131d0d3f7de2b130fd1723cab3d67b0c6639d34"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyInstallation.ts:42:24:showInformationMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showInformationMessage",
      "line": 42,
      "column": 24,
      "expression": "window.showInformationMessage(\n          `Dafny ${newToolVersion} is out! You are using the ${versionDescription.toLowerCase()}, `\n          + 'but because this is a major change, we want you to confirm the switch.',\n          seeMigrationInstructions,\n          accept,\n          decline\n        )"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyInstallation.ts",
        "sha256": "4a7f6e3c58005c0c75d5b832bd2c76de43f13340c4dbdd54bc0ecdae5299d1d7"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:130:5:onNotification",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onNotification",
      "line": 130,
      "column": 5,
      "expression": "this.onNotification('dafny/textDocument/symbolStatus', params => this._onVerificationSymbolStatus.fire(params))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "compiler rejection terminates document compilation status instead of leaving it spinning"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:134:12:sendRequest",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "sendRequest",
      "line": 134,
      "column": 12,
      "expression": "this.sendRequest<IVerificationTraceItem[]>('dafny/counterExample', param)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "production without a positioned producer is unavailable and never decorates or copies model reports"
      },
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "a producer becoming unavailable clears a prior display, and request errors do not publish traces"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:174:12:onNotification",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onNotification",
      "line": 174,
      "column": 12,
      "expression": "this.onNotification('dafny/ghost/diagnostics', callback)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:178:12:onNotification",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onNotification",
      "line": 178,
      "column": 12,
      "expression": "this.onNotification('dafny/verification/status/gutter', callback)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "compiler rejection terminates document compilation status instead of leaving it spinning"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:186:12:onNotification",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onNotification",
      "line": 186,
      "column": 12,
      "expression": "this.onNotification('dafny/compilation/status', callback)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "compiler rejection terminates document compilation status instead of leaving it spinning"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:190:12:onNotification",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onNotification",
      "line": 190,
      "column": 12,
      "expression": "this.onNotification('dafnyLanguageServerVersionReceived', callback)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/version-lifecycle.test.cjs",
        "name": "native server produces actual version after initialized and identity follows the notification"
      },
      {
        "file": "vscode/test/version-lifecycle.test.cjs",
        "name": "notification registration disposal preserves replacements and transport close releases handlers"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:199:12:onNotification",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onNotification",
      "line": 199,
      "column": 12,
      "expression": "this.onNotification('dafny/verification/started', callback)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "compiler rejection terminates document compilation status instead of leaving it spinning"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:204:12:onNotification",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onNotification",
      "line": 204,
      "column": 12,
      "expression": "this.onNotification('dafny/verification/completed', callback)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "compiler rejection terminates document compilation status instead of leaving it spinning"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:208:12:sendRequest",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "sendRequest",
      "line": 208,
      "column": 12,
      "expression": "this.sendRequest<boolean>('dafny/textDocument/verifySymbol', params)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyLanguageClient.ts:212:12:sendRequest",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "sendRequest",
      "line": 212,
      "column": 12,
      "expression": "this.sendRequest<boolean>('dafny/textDocument/cancelVerifySymbol', params)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyLanguageClient.ts",
        "sha256": "28ddc7c27828f719f25d1357be324022c6e3950540764eb37a31b6e28eeb9c00"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyToolInstaller.ts:46:7:showInformationMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showInformationMessage",
      "line": 46,
      "column": 7,
      "expression": "window.showInformationMessage(Messages.Installation.Start)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyToolInstaller.ts",
        "sha256": "6ec933eab9a6d344ca94351625ee8a1d5f14a5689fb74d2a09598ccba7fed8ee"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyToolInstaller.ts:50:7:showInformationMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showInformationMessage",
      "line": 50,
      "column": 7,
      "expression": "window.showInformationMessage(Messages.Installation.Completed)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyToolInstaller.ts",
        "sha256": "6ec933eab9a6d344ca94351625ee8a1d5f14a5689fb74d2a09598ccba7fed8ee"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyToolInstaller.ts:53:7:showErrorMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showErrorMessage",
      "line": 53,
      "column": 7,
      "expression": "window.showErrorMessage(Messages.Installation.Error)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyToolInstaller.ts",
        "sha256": "6ec933eab9a6d344ca94351625ee8a1d5f14a5689fb74d2a09598ccba7fed8ee"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyToolInstaller.ts:101:9:showInformationMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showInformationMessage",
      "line": 101,
      "column": 9,
      "expression": "window.showInformationMessage(`Using latest stable version: ${toolVersion}`)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyToolInstaller.ts",
        "sha256": "6ec933eab9a6d344ca94351625ee8a1d5f14a5689fb74d2a09598ccba7fed8ee"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/language/dafnyToolInstaller.ts:112:9:showInformationMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showInformationMessage",
      "line": 112,
      "column": 9,
      "expression": "window.showInformationMessage(`Using latest nightly version: ${toolVersion}`)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/dafnyToolInstaller.ts",
        "sha256": "6ec933eab9a6d344ca94351625ee8a1d5f14a5689fb74d2a09598ccba7fed8ee"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/language/githubReleaseInstaller.ts:128:5:showInformationMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showInformationMessage",
      "line": 128,
      "column": 5,
      "expression": "window.showInformationMessage(startMessage)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/githubReleaseInstaller.ts",
        "sha256": "3415791fb62520d63dfd9378b1706bae0cf8d170beef0afc5cfc7e6b6b0c3a11"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/language/githubReleaseInstaller.ts:138:7:showInformationMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showInformationMessage",
      "line": 138,
      "column": 7,
      "expression": "window.showInformationMessage(finishMessage)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/githubReleaseInstaller.ts",
        "sha256": "3415791fb62520d63dfd9378b1706bae0cf8d170beef0afc5cfc7e6b6b0c3a11"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/language/githubReleaseInstaller.ts:304:7:showWarningMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showWarningMessage",
      "line": 304,
      "column": 7,
      "expression": "window.showWarningMessage('Failed to install latest nightly version of Dafny. Using latest stable version instead.\\n'\n        + (name !== undefined ? `The name of the nightly release we found was: ${name}` : ''))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/language/githubReleaseInstaller.ts",
        "sha256": "3415791fb62520d63dfd9378b1706bae0cf8d170beef0afc5cfc7e6b6b0c3a11"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/startupCheck.ts:15:29:showErrorMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showErrorMessage",
      "line": 15,
      "column": 29,
      "expression": "window.showErrorMessage(\n      answer,\n      Messages.Dotnet.ChangeConfiguration,\n      Messages.Dotnet.VisitDownload\n    )"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/startupCheck.ts",
        "sha256": "2c593cdca22ad968b8bdcabe54400d0d91d42f2f80d265867b769fb37948f8f8"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal"
      }
    ]
  },
  {
    "id": "callsite:src/test/suite/extension.test.ts:27:14:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 27,
      "column": 14,
      "expression": "mockedCommands.registerCommand(command, callback)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/test/suite/extension.test.ts",
        "sha256": "920e95abf7c04ba58aa6bc631da86cc723a950b038e065ada0e47d6194880b57"
      }
    ],
    "bindings": []
  },
  {
    "id": "callsite:src/test/suite/extension.test.ts:101:3:showInformationMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showInformationMessage",
      "line": 101,
      "column": 3,
      "expression": "vscode.window.showInformationMessage('Start all tests.')"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/test/suite/extension.test.ts",
        "sha256": "920e95abf7c04ba58aa6bc631da86cc723a950b038e065ada0e47d6194880b57"
      }
    ],
    "bindings": []
  },
  {
    "id": "callsite:src/test/verification.test.ts:12:7:onDidChangeDiagnostics",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeDiagnostics",
      "line": 12,
      "column": 7,
      "expression": "vscode.languages.onDidChangeDiagnostics(() => {\n        const diagnostics = vscode.languages.getDiagnostics(document.uri);\n        assert.equal(diagnostics.length, 1);\n        assert.equal(diagnostics[0].message.includes('postcondition'), true);\n        resolve();\n      })"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/test/verification.test.ts",
        "sha256": "0322864fc2fdd868f3aa82e155ae29e9af163e591d677825ee6f16d201f25a97"
      }
    ],
    "bindings": []
  },
  {
    "id": "callsite:src/tools/visibility.ts:13:10:onDidChangeActiveTextEditor",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeActiveTextEditor",
      "line": 13,
      "column": 10,
      "expression": "window.onDidChangeActiveTextEditor(() => updateVisibility(element))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/tools/visibility.ts",
        "sha256": "035c090f06481c5bb0d2638cf59c7f74fc4435dc5948f60126f8112971024cfb"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compilationStatusView.ts:64:27:createStatusBarItem",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "createStatusBarItem",
      "line": 64,
      "column": 27,
      "expression": "window.createStatusBarItem(StatusBarAlignment.Left, StatusBarPriority)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compilationStatusView.ts",
        "sha256": "26e9bfea14f196d404271fbc9529565f2ba49fa49dbc1df4e61a79b32263901b"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compilationStatusView.ts:69:7:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 69,
      "column": 7,
      "expression": "commands.registerCommand(DafnyCommands.OpenStatusBarMenu, () => statusBarActionView.openStatusBarMenu())"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compilationStatusView.ts",
        "sha256": "26e9bfea14f196d404271fbc9529565f2ba49fa49dbc1df4e61a79b32263901b"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status action selection dispatches local commands; cancellation and disposed pickers do nothing"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compilationStatusView.ts:70:7:onDidCloseTextDocument",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidCloseTextDocument",
      "line": 70,
      "column": 7,
      "expression": "workspace.onDidCloseTextDocument(document => view.documentClosed(document))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compilationStatusView.ts",
        "sha256": "26e9bfea14f196d404271fbc9529565f2ba49fa49dbc1df4e61a79b32263901b"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compilationStatusView.ts:71:7:onDidChangeTextDocument",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeTextDocument",
      "line": 71,
      "column": 7,
      "expression": "workspace.onDidChangeTextDocument(() => view.updateActiveDocumentStatus())"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compilationStatusView.ts",
        "sha256": "26e9bfea14f196d404271fbc9529565f2ba49fa49dbc1df4e61a79b32263901b"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compilationStatusView.ts:72:7:onDidChangeActiveTextEditor",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeActiveTextEditor",
      "line": 72,
      "column": 7,
      "expression": "window.onDidChangeActiveTextEditor(() => view.updateActiveDocumentStatus())"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compilationStatusView.ts",
        "sha256": "26e9bfea14f196d404271fbc9529565f2ba49fa49dbc1df4e61a79b32263901b"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compileCommands.ts:23:7:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 23,
      "column": 7,
      "expression": "commands.registerCommand(DafnyCommands.Build, () =>\n        buildRunOrTest(installer, CommandType.Build, false))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compileCommands.ts",
        "sha256": "461b636d946398863ba166ed68c7382810b13d63933370319f734b3017d2731e"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/source-commands.test.cjs",
        "name": "native compiler Build writes an actual source-bound artifact without proof work"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compileCommands.ts:25:7:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 25,
      "column": 7,
      "expression": "commands.registerCommand(DafnyCommands.BuildCustomArgs, () =>\n        buildRunOrTest(installer, CommandType.Build, true))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compileCommands.ts",
        "sha256": "461b636d946398863ba166ed68c7382810b13d63933370319f734b3017d2731e"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/source-commands.test.cjs",
        "name": "custom compiler arguments accept only existing import options, never proof/runtime flags"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compileCommands.ts:27:7:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 27,
      "column": 7,
      "expression": "commands.registerCommand(DafnyCommands.Run, () =>\n        buildRunOrTest(installer, CommandType.Run, false))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compileCommands.ts",
        "sha256": "461b636d946398863ba166ed68c7382810b13d63933370319f734b3017d2731e"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/source-commands.test.cjs",
        "name": "concrete selection and arguments preserve exact words and reject ambiguous inputs"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compileCommands.ts:29:7:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 29,
      "column": 7,
      "expression": "commands.registerCommand(DafnyCommands.Test, () =>\n        buildRunOrTest(installer, CommandType.Test, false))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compileCommands.ts",
        "sha256": "461b636d946398863ba166ed68c7382810b13d63933370319f734b3017d2731e"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/source-commands.test.cjs",
        "name": "concrete tests execute every case and compare exact outcomes without proof passes"
      }
    ]
  },
  {
    "id": "callsite:src/ui/compileCommands.ts:102:7:showErrorMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showErrorMessage",
      "line": 102,
      "column": 7,
      "expression": "window.showErrorMessage(Messages.Compiler.NoArgumentsGiven)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/compileCommands.ts",
        "sha256": "461b636d946398863ba166ed68c7382810b13d63933370319f734b3017d2731e"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/source-commands.test.cjs",
        "name": "custom Build option rejection records a pre-admission source-bound failure"
      }
    ]
  },
  {
    "id": "callsite:src/ui/dafnyVersionView.ts:14:27:createStatusBarItem",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "createStatusBarItem",
      "line": 14,
      "column": 27,
      "expression": "window.createStatusBarItem(StatusBarAlignment.Right, StatusBarPriority)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/dafnyVersionView.ts",
        "sha256": "a2cde727144552fe1db39386aae4c20169ce15b7d686f7d60fcb1494c8c5303f"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "actual server identity status is per document, unknown stays unknown and subscriptions dispose"
      }
    ]
  },
  {
    "id": "callsite:src/ui/ghostDiagnosticsView.ts:20:33:createTextEditorDecorationType",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "createTextEditorDecorationType",
      "line": 20,
      "column": 33,
      "expression": "window.createTextEditorDecorationType(GhostDecoration)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/ghostDiagnosticsView.ts",
        "sha256": "0320b0f774cdfb8f7c71fd4a59990f402002362a45817bbf925c3a02f1c50eef"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "callsite:src/ui/ghostDiagnosticsView.ts:27:7:onDidCloseTextDocument",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidCloseTextDocument",
      "line": 27,
      "column": 7,
      "expression": "workspace.onDidCloseTextDocument(document => instance.clearGhostDiagnostics(document.uri.toString()))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/ghostDiagnosticsView.ts",
        "sha256": "0320b0f774cdfb8f7c71fd4a59990f402002362a45817bbf925c3a02f1c50eef"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "callsite:src/ui/ghostDiagnosticsView.ts:28:7:onDidChangeActiveTextEditor",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeActiveTextEditor",
      "line": 28,
      "column": 7,
      "expression": "window.onDidChangeActiveTextEditor(editor => instance.refreshDisplayedGhostDiagnostics(editor))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/ghostDiagnosticsView.ts",
        "sha256": "0320b0f774cdfb8f7c71fd4a59990f402002362a45817bbf925c3a02f1c50eef"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "callsite:src/ui/ghostDiagnosticsView.ts:29:7:onDidChangeTextDocument",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeTextDocument",
      "line": 29,
      "column": 7,
      "expression": "workspace.onDidChangeTextDocument(() => instance.refreshDisplayedGhostDiagnostics(window.activeTextEditor))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/ghostDiagnosticsView.ts",
        "sha256": "0320b0f774cdfb8f7c71fd4a59990f402002362a45817bbf925c3a02f1c50eef"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "callsite:src/ui/ghostDiagnosticsView.ts:54:5:setDecorations",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "setDecorations",
      "line": 54,
      "column": 5,
      "expression": "editor.setDecorations(this.decoration, decorators)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/ghostDiagnosticsView.ts",
        "sha256": "0320b0f774cdfb8f7c71fd4a59990f402002362a45817bbf925c3a02f1c50eef"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "callsite:src/ui/relatedErrorView.ts:27:38:createTextEditorDecorationType",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "createTextEditorDecorationType",
      "line": 27,
      "column": 38,
      "expression": "window.createTextEditorDecorationType(RelatedErrorDecoration)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/relatedErrorView.ts",
        "sha256": "128a85e81fef91cdff8c762f987fbf304175366f7fe76357e9fae1089e23cf41"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/relatedErrorView.ts:36:7:onDidCloseTextDocument",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidCloseTextDocument",
      "line": 36,
      "column": 7,
      "expression": "workspace.onDidCloseTextDocument(document => RelatedErrorView.instance.clearRelatedErrors(document.uri.toString()))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/relatedErrorView.ts",
        "sha256": "128a85e81fef91cdff8c762f987fbf304175366f7fe76357e9fae1089e23cf41"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/relatedErrorView.ts:37:7:onDidChangeActiveTextEditor",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeActiveTextEditor",
      "line": 37,
      "column": 7,
      "expression": "window.onDidChangeActiveTextEditor(editor => RelatedErrorView.instance.refreshRelatedErrors(editor))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/relatedErrorView.ts",
        "sha256": "128a85e81fef91cdff8c762f987fbf304175366f7fe76357e9fae1089e23cf41"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/relatedErrorView.ts:67:5:setDecorations",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "setDecorations",
      "line": 67,
      "column": 5,
      "expression": "editor.setDecorations(this.errorDecoration, decorators)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/relatedErrorView.ts",
        "sha256": "128a85e81fef91cdff8c762f987fbf304175366f7fe76357e9fae1089e23cf41"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationGutterStatusView.ts:118:7:onDidCloseTextDocument",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidCloseTextDocument",
      "line": 118,
      "column": 7,
      "expression": "workspace.onDidCloseTextDocument(document => instance.clearVerificationDiagnostics(document.uri.toString()))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationGutterStatusView.ts",
        "sha256": "b6acc91ebc6ce3eda2722214f786ea08780a0560433f5981d5042b5964472d10"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationGutterStatusView.ts:119:7:onDidChangeActiveTextEditor",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeActiveTextEditor",
      "line": 119,
      "column": 7,
      "expression": "window.onDidChangeActiveTextEditor(editor => instance.refreshDisplayedVerificationGutterStatuses(editor))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationGutterStatusView.ts",
        "sha256": "b6acc91ebc6ce3eda2722214f786ea08780a0560433f5981d5042b5964472d10"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationGutterStatusView.ts:128:12:createTextEditorDecorationType",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "createTextEditorDecorationType",
      "line": 128,
      "column": 12,
      "expression": "window.createTextEditorDecorationType({\n      isWholeLine: true,\n      rangeBehavior: 1,\n      gutterIconPath: icon,\n      overviewRulerColor:\n        grayMode ? (path === 'resolution-error' ? ScrollColor.Error : ScrollColor.Unknown)\n          : path.startsWith('error-range')\n            ? ScrollColor.ErrorRange\n            : path.startsWith('error')\n              ? ScrollColor.Error\n              : path.startsWith('verified')\n                ? ScrollColor.Verified\n                : ScrollColor.Unknown\n    })"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationGutterStatusView.ts",
        "sha256": "b6acc91ebc6ce3eda2722214f786ea08780a0560433f5981d5042b5964472d10"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationGutterStatusView.ts:164:7:setDecorations",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "setDecorations",
      "line": 164,
      "column": 7,
      "expression": "editor.setDecorations(iconFrames[i], this.animationFrame === i ? ranges : [])"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationGutterStatusView.ts",
        "sha256": "b6acc91ebc6ce3eda2722214f786ea08780a0560433f5981d5042b5964472d10"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationGutterStatusView.ts:210:7:setDecorations",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "setDecorations",
      "line": 210,
      "column": 7,
      "expression": "editor.setDecorations(decorationType.icon, ranges)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationGutterStatusView.ts",
        "sha256": "b6acc91ebc6ce3eda2722214f786ea08780a0560433f5981d5042b5964472d10"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationTraceView.ts:41:7:onDidChangeActiveTextEditor",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeActiveTextEditor",
      "line": 41,
      "column": 7,
      "expression": "window.onDidChangeActiveTextEditor(editor => instance.updateVerificationTrace(editor))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationTraceView.ts",
        "sha256": "b520f7c1dab01017a34e562bf5f763db368d8aa7270ceb8a0da68d7cd9c5ede5"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "hide, cancel/reset, close/reopen identical source, switch, trust loss and disposal refuse late completions"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationTraceView.ts:42:7:onDidChangeTextDocument",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "onDidChangeTextDocument",
      "line": 42,
      "column": 7,
      "expression": "workspace.onDidChangeTextDocument(() => instance.updateVerificationTrace(window.activeTextEditor))"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationTraceView.ts",
        "sha256": "b520f7c1dab01017a34e562bf5f763db368d8aa7270ceb8a0da68d7cd9c5ede5"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "edit debounce clears immediately, aborts stale requests and accepts only the latest exact UTF16 source"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationTraceView.ts:43:7:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 43,
      "column": 7,
      "expression": "commands.registerCommand(DafnyCommands.ShowVerificationTrace, () => instance.enableVerificationTraceForActiveEditor())"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationTraceView.ts",
        "sha256": "b520f7c1dab01017a34e562bf5f763db368d8aa7270ceb8a0da68d7cd9c5ede5"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "production without a positioned producer is unavailable and never decorates or copies model reports"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationTraceView.ts:44:7:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 44,
      "column": 7,
      "expression": "commands.registerCommand(DafnyCommands.HideVerificationTrace, () => instance.disableVerificationTraceForActiveEditor())"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationTraceView.ts",
        "sha256": "b520f7c1dab01017a34e562bf5f763db368d8aa7270ceb8a0da68d7cd9c5ede5"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "hide, cancel/reset, close/reopen identical source, switch, trust loss and disposal refuse late completions"
      },
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "normalization matches pinned assumptions while copy preserves exact original text"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationTraceView.ts:45:7:registerCommand",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "registerCommand",
      "line": 45,
      "column": 7,
      "expression": "commands.registerCommand(DafnyCommands.CopyVerificationTrace, () => instance.CopyVerificationTraceForActiveEditor())"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationTraceView.ts",
        "sha256": "b520f7c1dab01017a34e562bf5f763db368d8aa7270ceb8a0da68d7cd9c5ede5"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "copy uses double-newline exact assumptions and rejects late clipboard requests"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationTraceView.ts:88:9:showErrorMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showErrorMessage",
      "line": 88,
      "column": 9,
      "expression": "window.showErrorMessage(`Counter-example request failed: ${error}`)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationTraceView.ts",
        "sha256": "b520f7c1dab01017a34e562bf5f763db368d8aa7270ceb8a0da68d7cd9c5ede5"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "a producer becoming unavailable clears a prior display, and request errors do not publish traces"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationTraceView.ts:112:9:showErrorMessage",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "showErrorMessage",
      "line": 112,
      "column": 9,
      "expression": "window.showErrorMessage(`VerificationTrace request failed: ${error}`)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationTraceView.ts",
        "sha256": "b520f7c1dab01017a34e562bf5f763db368d8aa7270ceb8a0da68d7cd9c5ede5"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "a producer becoming unavailable clears a prior display, and request errors do not publish traces"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationTraceView.ts:144:5:setDecorations",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "setDecorations",
      "line": 144,
      "column": 5,
      "expression": "editor.setDecorations(decoration, decorators)"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationTraceView.ts",
        "sha256": "b520f7c1dab01017a34e562bf5f763db368d8aa7270ceb8a0da68d7cd9c5ede5"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "normalization matches pinned assumptions while copy preserves exact original text"
      }
    ]
  },
  {
    "id": "callsite:src/ui/verificationTraceView.ts:186:12:createTextEditorDecorationType",
    "kind": "mechanical-callsite",
    "detail": {
      "api": "createTextEditorDecorationType",
      "line": 186,
      "column": 12,
      "expression": "window.createTextEditorDecorationType({\n      dark:{\n        after: {\n          backgroundColor: customOptions.backgroundColor ?? DefaultDarkBackgroundColor,\n          color: customOptions.fontColor ?? DefaultDarkFontColor,\n          margin: DefaultMargin\n        }\n      },\n      light: {\n        after: {\n          backgroundColor: customOptions.backgroundColor ?? DefaultLightBackgroundColor,\n          color: customOptions.fontColor ?? DefaultLightFontColor,\n          margin: DefaultMargin\n        }\n      }\n    })"
    },
    "upstream": [
      {
        "repository": "dafny-lang/ide-vscode",
        "path": "src/ui/verificationTraceView.ts",
        "sha256": "b520f7c1dab01017a34e562bf5f763db368d8aa7270ceb8a0da68d7cd9c5ede5"
      }
    ],
    "bindings": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "resource configuration invalidates only owned traces and uses configured theme colors"
      }
    ]
  },
  {
    "id": "lifecycle:open",
    "kind": "lifecycle",
    "detail": {
      "scope": "lifecycle:open"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ]
  },
  {
    "id": "lifecycle:edit",
    "kind": "lifecycle",
    "detail": {
      "scope": "lifecycle:edit"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      }
    ]
  },
  {
    "id": "lifecycle:save",
    "kind": "lifecycle",
    "detail": {
      "scope": "lifecycle:save"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "stale saves and cancelled operations cannot clear healthy verification state"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "compiler rejection terminates document compilation status instead of leaving it spinning"
      }
    ]
  },
  {
    "id": "lifecycle:configuration-change",
    "kind": "lifecycle",
    "detail": {
      "scope": "lifecycle:configuration-change"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "rapid server configuration changes reopen only the newest generation and disposal suppresses delayed opens"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "stale saves and cancelled operations cannot clear healthy verification state"
      }
    ]
  },
  {
    "id": "lifecycle:server-crash",
    "kind": "lifecycle",
    "detail": {
      "scope": "lifecycle:server-crash"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "close and crash discard tests, diagnostics, gutter and status; late notifications cannot revive a closed file"
      },
      {
        "file": "vscode/test/version-lifecycle.test.cjs",
        "name": "notification registration disposal preserves replacements and transport close releases handlers"
      }
    ]
  },
  {
    "id": "visual:open:gutter",
    "kind": "visual",
    "detail": {
      "scope": "visual:open:gutter"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:open:squiggles",
    "kind": "visual",
    "detail": {
      "scope": "visual:open:squiggles"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "visual:open:status-bar",
    "kind": "visual",
    "detail": {
      "scope": "visual:open:status-bar"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "visual:open:hover",
    "kind": "visual",
    "detail": {
      "scope": "visual:open:hover"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/hover-provider.test.cjs",
        "name": "service Markdown hover preserves markup at the real production provider boundary"
      }
    ]
  },
  {
    "id": "visual:open:code-lenses",
    "kind": "visual",
    "detail": {
      "scope": "visual:open:code-lenses"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/code-lens.test.cjs",
        "name": "client routes current selections through extension controller without a second provider"
      }
    ]
  },
  {
    "id": "visual:open:colours",
    "kind": "visual",
    "detail": {
      "scope": "visual:open:colours"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:open:icons",
    "kind": "visual",
    "detail": {
      "scope": "visual:open:icons"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:first-feedback:gutter",
    "kind": "visual",
    "detail": {
      "scope": "visual:first-feedback:gutter"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:first-feedback:squiggles",
    "kind": "visual",
    "detail": {
      "scope": "visual:first-feedback:squiggles"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "visual:first-feedback:status-bar",
    "kind": "visual",
    "detail": {
      "scope": "visual:first-feedback:status-bar"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "visual:first-feedback:hover",
    "kind": "visual",
    "detail": {
      "scope": "visual:first-feedback:hover"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/hover-provider.test.cjs",
        "name": "service Markdown hover preserves markup at the real production provider boundary"
      }
    ]
  },
  {
    "id": "visual:first-feedback:code-lenses",
    "kind": "visual",
    "detail": {
      "scope": "visual:first-feedback:code-lenses"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/code-lens.test.cjs",
        "name": "client routes current selections through extension controller without a second provider"
      }
    ]
  },
  {
    "id": "visual:first-feedback:colours",
    "kind": "visual",
    "detail": {
      "scope": "visual:first-feedback:colours"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:first-feedback:icons",
    "kind": "visual",
    "detail": {
      "scope": "visual:first-feedback:icons"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "finished proofs cannot be relabeled as open or first-feedback captures"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:verified:gutter",
    "kind": "visual",
    "detail": {
      "scope": "visual:verified:gutter"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:verified:squiggles",
    "kind": "visual",
    "detail": {
      "scope": "visual:verified:squiggles"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "visual:verified:status-bar",
    "kind": "visual",
    "detail": {
      "scope": "visual:verified:status-bar"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "visual:verified:hover",
    "kind": "visual",
    "detail": {
      "scope": "visual:verified:hover"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/hover-provider.test.cjs",
        "name": "service Markdown hover preserves markup at the real production provider boundary"
      }
    ]
  },
  {
    "id": "visual:verified:code-lenses",
    "kind": "visual",
    "detail": {
      "scope": "visual:verified:code-lenses"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/code-lens.test.cjs",
        "name": "client routes current selections through extension controller without a second provider"
      }
    ]
  },
  {
    "id": "visual:verified:colours",
    "kind": "visual",
    "detail": {
      "scope": "visual:verified:colours"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:verified:icons",
    "kind": "visual",
    "detail": {
      "scope": "visual:verified:icons"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:proof-broken:gutter",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-broken:gutter"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "renderer success without a screenshot and renderer failures remain failing evidence"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:proof-broken:squiggles",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-broken:squiggles"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "renderer success without a screenshot and renderer failures remain failing evidence"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "visual:proof-broken:status-bar",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-broken:status-bar"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "renderer success without a screenshot and renderer failures remain failing evidence"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "visual:proof-broken:hover",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-broken:hover"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "renderer success without a screenshot and renderer failures remain failing evidence"
      },
      {
        "file": "vscode/test/hover-provider.test.cjs",
        "name": "service Markdown hover preserves markup at the real production provider boundary"
      }
    ]
  },
  {
    "id": "visual:proof-broken:code-lenses",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-broken:code-lenses"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "renderer success without a screenshot and renderer failures remain failing evidence"
      },
      {
        "file": "vscode/test/code-lens.test.cjs",
        "name": "client routes current selections through extension controller without a second provider"
      }
    ]
  },
  {
    "id": "visual:proof-broken:colours",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-broken:colours"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "renderer success without a screenshot and renderer failures remain failing evidence"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:proof-broken:icons",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-broken:icons"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "renderer success without a screenshot and renderer failures remain failing evidence"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:proof-fixed:gutter",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-fixed:gutter"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:proof-fixed:squiggles",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-fixed:squiggles"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "native diagnostic related information preserves foreign URI/range and rejects stale or closed-document batches"
      }
    ]
  },
  {
    "id": "visual:proof-fixed:status-bar",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-fixed:status-bar"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "visual:proof-fixed:hover",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-fixed:hover"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/hover-provider.test.cjs",
        "name": "service Markdown hover preserves markup at the real production provider boundary"
      }
    ]
  },
  {
    "id": "visual:proof-fixed:code-lenses",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-fixed:code-lenses"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/code-lens.test.cjs",
        "name": "client routes current selections through extension controller without a second provider"
      }
    ]
  },
  {
    "id": "visual:proof-fixed:colours",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-fixed:colours"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "visual:proof-fixed:icons",
    "kind": "visual",
    "detail": {
      "scope": "visual:proof-fixed:icons"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/phase-capture.test.cjs",
        "name": "verified/fixed captures reject cancellation, errors, failed proofs and changed final symbol states"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs"
      }
    ]
  },
  {
    "id": "capability:/textDocumentSync/openClose",
    "kind": "live-capability",
    "detail": {
      "pointer": "/textDocumentSync/openClose",
      "value": true
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/textDocumentSync/change",
    "kind": "live-capability",
    "detail": {
      "pointer": "/textDocumentSync/change",
      "value": 2
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/textDocumentSync/save/includeText",
    "kind": "live-capability",
    "detail": {
      "pointer": "/textDocumentSync/save/includeText",
      "value": true
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/hoverProvider",
    "kind": "live-capability",
    "detail": {
      "pointer": "/hoverProvider",
      "value": {}
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/completionProvider/triggerCharacters/0",
    "kind": "live-capability",
    "detail": {
      "pointer": "/completionProvider/triggerCharacters/0",
      "value": "."
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/completionProvider/triggerCharacters/1",
    "kind": "live-capability",
    "detail": {
      "pointer": "/completionProvider/triggerCharacters/1",
      "value": "@"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/signatureHelpProvider/triggerCharacters/0",
    "kind": "live-capability",
    "detail": {
      "pointer": "/signatureHelpProvider/triggerCharacters/0",
      "value": "("
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/definitionProvider",
    "kind": "live-capability",
    "detail": {
      "pointer": "/definitionProvider",
      "value": {}
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/referencesProvider",
    "kind": "live-capability",
    "detail": {
      "pointer": "/referencesProvider",
      "value": {}
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/documentSymbolProvider",
    "kind": "live-capability",
    "detail": {
      "pointer": "/documentSymbolProvider",
      "value": {}
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/workspaceSymbolProvider",
    "kind": "live-capability",
    "detail": {
      "pointer": "/workspaceSymbolProvider",
      "value": {}
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/codeActionProvider/codeActionKinds/0",
    "kind": "live-capability",
    "detail": {
      "pointer": "/codeActionProvider/codeActionKinds/0",
      "value": "quickfix"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/codeActionProvider/resolveProvider",
    "kind": "live-capability",
    "detail": {
      "pointer": "/codeActionProvider/resolveProvider",
      "value": true
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/documentFormattingProvider",
    "kind": "live-capability",
    "detail": {
      "pointer": "/documentFormattingProvider",
      "value": {}
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/renameProvider",
    "kind": "live-capability",
    "detail": {
      "pointer": "/renameProvider",
      "value": {}
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/experimental",
    "kind": "live-capability",
    "detail": {
      "pointer": "/experimental",
      "value": {}
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/workspace/workspaceFolders/changeNotifications",
    "kind": "live-capability",
    "detail": {
      "pointer": "/workspace/workspaceFolders/changeNotifications",
      "value": false
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "capability:/workspace/fileOperations",
    "kind": "live-capability",
    "detail": {
      "pointer": "/workspace/fileOperations",
      "value": {}
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      },
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "incremental edits use sequential UTF-16 ranges and reject invalid changes atomically"
      }
    ]
  },
  {
    "id": "live-method:dafny/compilation/status",
    "kind": "live-custom-method",
    "detail": {
      "method": "dafny/compilation/status"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "compiler rejection terminates document compilation status instead of leaving it spinning"
      }
    ]
  },
  {
    "id": "live-method:dafny/textDocument/symbolStatus",
    "kind": "live-custom-method",
    "detail": {
      "method": "dafny/textDocument/symbolStatus"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "compiler rejection terminates document compilation status instead of leaving it spinning"
      }
    ]
  },
  {
    "id": "live-method:dafny/verification/status/gutter",
    "kind": "live-custom-method",
    "detail": {
      "method": "dafny/verification/status/gutter"
    },
    "upstream": [],
    "bindings": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "same URI/version/text reopen rejects delayed status from the previous synchronization"
      },
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "compiler rejection terminates document compilation status instead of leaving it spinning"
      }
    ]
  }
];
const sourceFiles=["vscode/src/automatic-testing.cjs","vscode/src/backend.cjs","vscode/src/build-launcher.cjs","vscode/src/child-lifetime.cjs","vscode/src/counterexample.cjs","vscode/src/diagnostic-state.cjs","vscode/src/direct-model.cjs","vscode/src/direct-runtime.cjs","vscode/src/editor-document.cjs","vscode/src/editor-services.cjs","vscode/src/extension.cjs","vscode/src/features/code-lens.cjs","vscode/src/features/counterexample-view.cjs","vscode/src/features/index.cjs","vscode/src/features/run-function.cjs","vscode/src/features/show-obligation.cjs","vscode/src/language-services.cjs","vscode/src/lean-session.cjs","vscode/src/lookup-state.cjs","vscode/src/lsp-client.cjs","vscode/src/lsp-frames.cjs","vscode/src/lsp-server.cjs","vscode/src/lsp-worker.cjs","vscode/src/model.cjs","vscode/src/native-plugin.cjs","vscode/src/process-state.cjs","vscode/src/project.cjs","vscode/src/report.cjs","vscode/src/rpc.cjs","vscode/src/server-features/code-lens.cjs","vscode/src/server-features/index.cjs","vscode/src/server-features/run-function.cjs","vscode/src/server-features/show-obligation.cjs","vscode/src/solidity-text.cjs","vscode/src/source-commands.cjs","vscode/src/startup.cjs","vscode/src/status-summary.cjs","vscode/src/testing-tree.cjs","vscode/src/trace-presentation.cjs","vscode/src/worker-pool.cjs"];
const {traceInstall,traceUnmet}=require('./capabilities.cjs');
const featureBindings = bindFeatures(specs, {
  'vscode/test/features/compile/compile-commands.test.cjs': {
    'Build, Build with custom arguments, Run and Test are registered and each runs on the active saved document': [
      'callsite:src/ui/compileCommands.ts:23:7:registerCommand', 'callsite:src/ui/compileCommands.ts:25:7:registerCommand',
      'callsite:src/ui/compileCommands.ts:27:7:registerCommand', 'callsite:src/ui/compileCommands.ts:29:7:registerCommand'],
    'custom Build with no arguments shows the NoArgumentsGiven error before admission; a cancelled prompt stays silent': ['callsite:src/ui/compileCommands.ts:102:7:showErrorMessage'],
  },
  'vscode/test/features/compile/compile-status.test.cjs': {
    'a real document service emits dafny/compilation/status after each core status, per version': ['live-method:dafny/compilation/status'],
    'verification phases and a recompile that keeps a report close every spinner with ResolutionSucceeded': ['live-method:dafny/compilation/status'],
    'status bar shows the active document compilation status and ignores stale, foreign and closed packets': [
      'callsite:src/language/dafnyLanguageClient.ts:186:12:onNotification', 'callsite:src/ui/compilationStatusView.ts:64:27:createStatusBarItem',
      'callsite:src/ui/compilationStatusView.ts:70:7:onDidCloseTextDocument', 'callsite:src/ui/compilationStatusView.ts:72:7:onDidChangeActiveTextEditor',
      'visual:open:status-bar', 'visual:first-feedback:status-bar'],
  },
  'vscode/test/features/contributions/commands.test.cjs': {
    'every contributed command is registered at activation and every registered solidityLean command is contributed': [
      'callsite:src/extension.ts:57:5:registerCommand', 'callsite:src/ui/compilationStatusView.ts:69:7:registerCommand',
      'callsite:src/ui/verificationTraceView.ts:44:7:registerCommand'],
  },
  'vscode/test/features/diagnostics/ghost-highlighting.test.cjs': {
    'client: ghost ranges decorate only their document version, follow edits and clear on close': [
      'callsite:src/language/dafnyLanguageClient.ts:174:12:onNotification', 'callsite:src/ui/ghostDiagnosticsView.ts:20:33:createTextEditorDecorationType',
      'callsite:src/ui/ghostDiagnosticsView.ts:27:7:onDidCloseTextDocument', 'callsite:src/ui/ghostDiagnosticsView.ts:28:7:onDidChangeActiveTextEditor',
      'callsite:src/ui/ghostDiagnosticsView.ts:29:7:onDidChangeTextDocument', 'callsite:src/ui/ghostDiagnosticsView.ts:54:5:setDecorations'],
    'client: the decoration type and listeners are owned by the feature registry': ['callsite:src/language/dafnyLanguageClient.ts:174:12:onNotification', 'callsite:src/ui/ghostDiagnosticsView.ts:20:33:createTextEditorDecorationType'],
  },
  'vscode/test/features/diagnostics/related-errors.test.cjs': {
    'related errors decorate same-file locations, expand foreign ones into their own editor, and ignore other sources': [
      'callsite:src/ui/relatedErrorView.ts:27:38:createTextEditorDecorationType', 'callsite:src/ui/relatedErrorView.ts:36:7:onDidCloseTextDocument',
      'callsite:src/ui/relatedErrorView.ts:37:7:onDidChangeActiveTextEditor', 'callsite:src/ui/relatedErrorView.ts:67:5:setDecorations'],
  },
  'vscode/test/features/diagnostics/squiggles.test.cjs': {
    'open, first feedback, verified, proof broken and proof fixed publish exactly the expected squiggles': [
      'visual:open:squiggles', 'visual:first-feedback:squiggles', 'visual:verified:squiggles', 'visual:proof-broken:squiggles',
      'visual:proof-fixed:squiggles'],
  },
  'vscode/test/features/gutter/code-lens.test.cjs': {
    'an analysed document without a report offers Verify per compiler symbol, addressed by position': ['visual:open:code-lenses', 'visual:first-feedback:code-lenses'],
    'a running job replaces Verify by Cancel only on the declarations it covers': ['visual:verified:code-lenses', 'visual:proof-broken:code-lenses', 'visual:proof-fixed:code-lenses'],
    'symbol lenses are served by the one client command pair, with the lens target as sent': ['callsite:src/language/dafnyLanguageClient.ts:208:12:sendRequest', 'callsite:src/language/dafnyLanguageClient.ts:212:12:sendRequest'],
  },
  'vscode/test/features/gutter/gutter-view.test.cjs': {
    'icon mapping covers every line status and unknown codes draw nothing': ['visual:open:icons', 'visual:first-feedback:icons', 'visual:verified:icons', 'visual:proof-broken:icons', 'visual:proof-fixed:icons'],
    'decoration types follow the original contract: whole line, closed range, gutter icon and ruler colour': [
      'callsite:src/ui/verificationGutterStatusView.ts:128:12:createTextEditorDecorationType', 'visual:open:colours', 'visual:open:icons',
      'visual:first-feedback:colours', 'visual:first-feedback:icons', 'visual:verified:colours', 'visual:verified:icons', 'visual:proof-broken:colours',
      'visual:proof-broken:icons', 'visual:proof-fixed:colours', 'visual:proof-fixed:icons'],
    'line statuses draw per icon; closed, foreign, stale and malformed notifications change nothing': [
      'callsite:src/language/dafnyLanguageClient.ts:178:12:onNotification', 'callsite:src/ui/verificationGutterStatusView.ts:210:7:setDecorations',
      'visual:verified:gutter', 'visual:proof-broken:gutter', 'visual:proof-fixed:gutter'],
    'verifying lines animate between two frames and the timer stops when nothing is verifying': ['callsite:src/ui/verificationGutterStatusView.ts:164:7:setDecorations', 'visual:first-feedback:gutter'],
    'edit, close, editor switches and the display setting redraw without losing other files': [
      'callsite:src/ui/verificationGutterStatusView.ts:118:7:onDidCloseTextDocument',
      'callsite:src/ui/verificationGutterStatusView.ts:119:7:onDidChangeActiveTextEditor', 'lifecycle:configuration-change'],
    'the feature registry owns the listener and every decoration type': ['callsite:src/language/dafnyLanguageClient.ts:178:12:onNotification'],
  },
  'vscode/test/features/gutter/server-protocol.test.cjs': {
    'open publishes the server version once, stale symbols and an empty gutter': ['visual:open:gutter', 'live-method:dafny/textDocument/symbolStatus'],
    'verifySymbol replies once scheduled; only the named function reports Running, then its outcome': ['visual:verified:gutter', 'live-method:dafny/textDocument/symbolStatus'],
    'a document job queues every symbol without fabricating Running, and a failure marks its context': ['visual:first-feedback:gutter', 'visual:proof-broken:gutter', 'live-method:dafny/textDocument/symbolStatus'],
    'an edit keeps earlier outcomes as obsolete lines and stale symbols; re-verification shows verifying': ['visual:proof-fixed:gutter', 'live-method:dafny/verification/status/gutter'],
    'a compiler failure reports resolution-error lines, and no symbol can be verified': ['live-method:dafny/verification/status/gutter'],
    'only reported failures are errors; undecided rows stay stale and draw no error': ['live-method:dafny/verification/status/gutter'],
    'after one symbol is verified the other declarations keep their lens, and a running job shows Cancel': ['visual:verified:code-lenses', 'visual:proof-fixed:code-lenses'],
  },
  'vscode/test/features/gutter/symbol-status.test.cjs': {
    'the client subscribes to the original notification methods and sends the original requests': [
      'callsite:src/language/dafnyLanguageClient.ts:130:5:onNotification', 'callsite:src/language/dafnyLanguageClient.ts:190:12:onNotification',
      'callsite:src/language/dafnyLanguageClient.ts:199:12:onNotification', 'callsite:src/language/dafnyLanguageClient.ts:204:12:onNotification',
      'callsite:src/language/dafnyLanguageClient.ts:208:12:sendRequest', 'callsite:src/language/dafnyLanguageClient.ts:212:12:sendRequest'],
    'reported state is recorded per open document version and never from closed, stale or malformed packets': [
      'callsite:src/language/dafnyLanguageClient.ts:130:5:onNotification', 'callsite:src/language/dafnyLanguageClient.ts:199:12:onNotification',
      'callsite:src/language/dafnyLanguageClient.ts:204:12:onNotification'],
  },
  'vscode/test/features/hover/hover-lifecycle.test.cjs': {
    'a configuration reset retires pending hover, the report and the index, then answers afresh': ['lifecycle:configuration-change'],
  },
  'vscode/test/features/hover/hover-provider.test.cjs': {
    'hover content through the visual phases: open, first feedback, verified, proof broken, proof fixed': ['visual:open:hover', 'visual:first-feedback:hover', 'visual:verified:hover', 'visual:proof-broken:hover', 'visual:proof-fixed:hover'],
  },
  'vscode/test/features/navigation/capabilities.test.cjs': {
    'handler:DafnyDocumentSymbolHandler, handler:DafnyDefinitionHandler, handler:DafnyReferencesHandler, handler:DafnyRenameHandler, handler:DafnyWorkspaceSymbolHandler: the initialize reply of the production server declares each provider as {} and keeps every other capability': [
      'capability:/textDocumentSync/openClose', 'capability:/textDocumentSync/change', 'capability:/textDocumentSync/save/includeText',
      'capability:/completionProvider/triggerCharacters/0', 'capability:/signatureHelpProvider/triggerCharacters/0', 'capability:/definitionProvider',
      'capability:/referencesProvider', 'capability:/documentSymbolProvider', 'capability:/workspaceSymbolProvider',
      'capability:/codeActionProvider/codeActionKinds/0', 'capability:/codeActionProvider/resolveProvider', 'capability:/renameProvider'],
  },
  'vscode/test/features/project/document-lifecycle.test.cjs': {
    'open compiles the document within its discovered project and publishes versioned state': ['lifecycle:open'],
    'edits apply in order, require increasing versions and drop stale compilation': ['lifecycle:edit'],
    'save checks the saved text and verifies on save only when configured': ['lifecycle:save'],
  },
  'vscode/test/features/startup/install.test.cjs': {
    'latest installs the newest release tag with the Dafny installer message sequence, once': [
      'callsite:src/language/dafnyToolInstaller.ts:46:7:showInformationMessage',
      'callsite:src/language/dafnyToolInstaller.ts:101:9:showInformationMessage',
      'callsite:src/language/githubReleaseInstaller.ts:128:5:showInformationMessage',
      'callsite:src/language/githubReleaseInstaller.ts:138:7:showInformationMessage'],
    'an exact version installs its tag; latest-nightly installs the default branch head': ['callsite:src/language/dafnyToolInstaller.ts:112:9:showInformationMessage'],
    'a failed nightly lookup warns and falls back to the latest stable release': ['callsite:src/language/githubReleaseInstaller.ts:304:7:showWarningMessage'],
    'a custom backend path is reported once, and the install command can switch to the installed backend': [
      'callsite:src/language/customPathInstaller.ts:73:7:showInformationMessage',
      'callsite:src/language/dafnyToolInstaller.ts:50:7:showInformationMessage'],
    'a pinned major version change asks for confirmation before installing; a failure is an error message': [
      'callsite:src/language/dafnyInstallation.ts:42:24:showInformationMessage', 'callsite:src/language/dafnyToolInstaller.ts:50:7:showInformationMessage',
      'callsite:src/language/dafnyToolInstaller.ts:53:7:showErrorMessage'],
  },
  'vscode/test/features/startup/status-bar-recovery.test.cjs': {
    'a crashed server is restarted for the open documents it owned': ['lifecycle:server-crash'],
    'a killed native server is replaced by a fresh server for its open document': ['lifecycle:server-crash'],
  },
  'vscode/test/features/startup/version.test.cjs': {
    'an agreeing alias is recorded; a disagreeing one is logged and the identity kept': ['callsite:src/language/dafnyLanguageClient.ts:190:12:onNotification'],
    'the alias is subscribed through LanguageServers.onNotification and released on disposal': ['callsite:src/language/dafnyLanguageClient.ts:190:12:onNotification'],
  },
  'vscode/test/features/testing/automatic.test.cjs': {
    'scenario:testing-automatic-config-restart': ['lifecycle:configuration-change'],
  },
  'vscode/test/features/testing/hierarchy.test.cjs': {
    'scenario:testing-hierarchy-config-restart': ['lifecycle:configuration-change'],
  },
  'vscode/test/features/trace/extension-error-channel.test.cjs': {
    'showVerificationTrace failure reaches the output channel and showErrorMessage': ['callsite:src/extension.ts:21:24:createOutputChannel', 'callsite:src/ui/verificationTraceView.ts:88:9:showErrorMessage'],
    'copyVerificationTrace failure reaches the output channel and showErrorMessage': ['callsite:src/ui/verificationTraceView.ts:112:9:showErrorMessage'],
  },
  'vscode/test/features/trace/trace-wiring.test.cjs': {
    'a refuted function gives positioned items that validate() accepts and the view shows': [
      'callsite:src/language/dafnyLanguageClient.ts:134:12:sendRequest', 'callsite:src/ui/verificationTraceView.ts:43:7:registerCommand',
      'callsite:src/ui/verificationTraceView.ts:45:7:registerCommand', 'callsite:src/ui/verificationTraceView.ts:144:5:setDecorations',
      'callsite:src/ui/verificationTraceView.ts:186:12:createTextEditorDecorationType'],
    'a proved function gives null and shows the absent-producer notice': ['callsite:src/language/dafnyLanguageClient.ts:134:12:sendRequest'],
  },
  'vscode/test/features/trace/verification-trace-errors.test.cjs': {
    'show request failure is reported through showErrorMessage and publishes nothing': ['callsite:src/ui/verificationTraceView.ts:88:9:showErrorMessage'],
    'copy request failure is reported through showErrorMessage and writes nothing': ['callsite:src/ui/verificationTraceView.ts:112:9:showErrorMessage'],
    'absent producer stays an informational notice, never an error': ['callsite:src/ui/verificationTraceView.ts:43:7:registerCommand'],
  },
});
const byId=new Map(specs.map(row=>[row.id,row]));
const files=[...new Set(specs.flatMap(row=>row.bindings.map(binding=>binding.file)))].sort();
const allSourceCache=new WeakMap();
function sources(ctx){
 if(!allSourceCache.has(ctx))allSourceCache.set(ctx,(ctx.sourceFiles||sourceFiles).map(file=>({file,text:ctx.source(file)})));
 return allSourceCache.get(ctx);
}
function sourceQuery(ctx,pattern){
 const regex=new RegExp(pattern,'g');
 const matches=[];
 for(const source of sources(ctx)){
  let match;while((match=regex.exec(source.text))!==null){
   matches.push({file:source.file,line:source.text.slice(0,match.index).split('\n').length,text:match[0]});
   if(!match[0].length)regex.lastIndex++;
  }
 }
 return {kind:'production-source-query',pattern,files:sources(ctx).map(source=>source.file),matches};
}
function providerRows(registry,api){return (registry?.providers||[]).filter(row=>String(row.api).endsWith(api));}
function eventRows(registry,api){return (registry?.events||[]).filter(row=>String(row?.api||row).endsWith(api));}
function at(object,pointer){
 let value=object,present=true;
 for(const key of pointer.split('/').slice(1).map(key=>key.replace(/~1/g,'/').replace(/~0/g,'~'))){if(value===null||typeof value!=='object'||!Object.hasOwn(value,key)){present=false;value=undefined;break;}value=value[key];}
 return {present,value:present?value:null};
}
function nativeRequirements(row,ctx){
 const requirements=[];
 if(!ctx.nativePrerequisites?.pairedSession)requirements.push(row.id+': current paired reference/candidate session evidence not available');
 if(!ctx.nativePrerequisites?.independentJudgments)requirements.push(row.id+': both independent original row judgments bound to current candidate not available');
 // Tool availability and related local assertions never constitute a receipt for the original row.
 requirements.push(row.id+': this bounded observer does not validate original native/default/lifecycle/appearance evidence or candidate-bound independent judgments; no full-row admission is supported');
 return requirements;
}
function finish(row,ctx,detail,{missing=false,reason,mode='injected',unmet=[]}={}){
 const assertionEvidence=[...row.bindings,...(featureBindings.get(row.id)||[])].map(binding=>({kind:'named-assertion',...ctx.requireAssertion(binding.file,binding.name)}));
 const controlGaps=assertionEvidence.filter(observation=>observation.status!=='pass').map(observation=>`${row.id}: substitute ${observation.file} :: ${observation.name} was ${observation.status}, not pass`);
 const gaps=[...controlGaps,...unmet,...nativeRequirements(row,ctx)];
 const status=missing?'missing':gaps.length?'fail':'pass';
 return {status,mode,reason:reason||(missing?'Current candidate lacks the specifically queried original interface/producer.':'Current row observations do not establish its complete original parity contract.'),
  evidence:[...detail,...assertionEvidence,{kind:'native-prerequisites',row:row.id,observation:ctx.nativePrerequisites||null}],unmet:gaps,observationComplete:true};
}
function settings(manifest){return (Array.isArray(manifest.contributes?.configuration)?manifest.contributes.configuration:[manifest.contributes?.configuration]).flatMap(section=>Object.keys(section?.properties||{}));}
function methods(ctx){
 const found=new Set();for(const source of sources(ctx))for(const match of source.text.matchAll(/['"]((?:solidityLean|dafny)\/[^'"\s]+|dafnyLanguageServerVersionReceived)['"]/g))found.add(match[1]);
 return [...found].sort();
}
function candidateSource(row){
 if(/dafnyLanguageClient/.test(row.id))return ['vscode/src/lsp-client.cjs','vscode/src/lsp-server.cjs'];
 if(/Installer|dafnyInstallation|startupCheck/.test(row.id))return ['vscode/src/startup.cjs','vscode/src/extension.cjs'];
 if(/compileCommands/.test(row.id))return ['vscode/src/source-commands.cjs'];
 if(/verificationTrace/.test(row.id))return ['vscode/src/trace-presentation.cjs'];
 if(/compilationStatus|dafnyVersion|verificationGutter|relatedError|visibility/.test(row.id))return ['vscode/src/editor-services.cjs','vscode/src/diagnostic-state.cjs'];
 return ['vscode/src/extension.cjs'];
}
function registration(row,ctx){
 const registry=ctx.registrations,api=row.detail.api;
 if(api==='registerCommand'){
  const symbolic=row.detail.expression.match(/DafnyCommands\.(\w+)/)?.[1];
  const candidate=symbolic?'solidityLean.'+symbolic[0].toLowerCase()+symbolic.slice(1):null;
  return {kind:'activated-command-query',expectedSymbol:symbolic||null,candidateCommand:candidate,present:!!candidate&&!!registry?.commands?.includes(candidate),registered:registry?.commands||null,scope:registry?.scope||null};
 }
 if(api==='registerTextDocumentContentProvider'){
  const providers=providerRows(registry,api),schemes=providers.map(provider=>provider.args?.[0]);
  return {kind:'activated-content-provider-query',expectedScheme:'dafny',providers,matchingScheme:schemes.includes('dafny'),anyProvider:providers.length>0,scope:registry?.scope||null};
 }
 if(api==='createOutputChannel')return{kind:'activated-output-channel-query',outputChannels:registry?.outputChannels||null,scope:registry?.scope||null};
 if(api==='createStatusBarItem'){
  const expectedAlignment=row.id.includes('dafnyVersionView')?'Right':'Left',candidateAlignment=expectedAlignment==='Right'?2:1;
  return {kind:'activated-status-bar-query',originalAlignment:expectedAlignment,candidateAlignment,actual:registry?.statusBars||null,scope:registry?.scope||null};
 }
 if(api.startsWith('onDid'))return {kind:'activated-event-query',api,registrations:eventRows(registry,api),scope:registry?.scope||null};
 if(api==='createTextEditorDecorationType'||api==='setDecorations')return {kind:'activated-decoration-query',api,decorations:registry?.decorations||null,scope:registry?.scope||null,lazyDisplayNotExercisedByRegistration:true};
 return {kind:'source-api-query',api,files:candidateSource(row),lines:candidateSource(row).flatMap(file=>ctx.source(file).split('\n').flatMap((text,index)=>text.includes(api)?[{file,line:index+1,text}]:[]))};
}
async function probe(input,ctx){
 const row=byId.get(input.id);if(!row)throw Error('Unknown mechanical probe '+input.id);
 if(input.kind&&input.kind!==row.kind)throw Error('Mechanical probe kind changed '+input.id);
 if(input.detail&&!isDeepStrictEqual(input.detail,row.detail))throw Error('Frozen mechanical row contract changed '+input.id);
 if(/^callsite:src\/test\//.test(row.id))return {status:'notApplicable',mode:'offline',reason:'The immutable reference source path identifies test-only mock/start-tests/diagnostic-listener scaffolding, not production extension behavior.',
  evidence:[{kind:'pinned-upstream-test-callsite',id:row.id,expression:row.detail.expression,upstream:row.upstream}],unmet:[],observationComplete:true};
 if(row.kind==='live-capability'){
  if(!ctx.capabilities||typeof ctx.capabilities!=='object')throw Error('Actual current initialize capabilities required');
  const actual=at(ctx.capabilities,row.detail.pointer),equal=actual.present&&isDeepStrictEqual(actual.value,row.detail.value);
  return finish(row,ctx,[{kind:'actual-stdio-initialize-pointer',pointer:row.detail.pointer,expected:row.detail.value,actual,equal,comparison:'raw values; no option/boolean, namespace, ordering or default normalization'}],
   {mode:'native',reason:equal?'The current stdio server matches this exact declared capability value; declaration equality alone does not establish the original full row contract.':'The current stdio server capability value is absent or differs from the frozen reference value.',unmet:equal?[]:[row.id+': actual initialize pointer mismatch']});
 }
 if(row.kind==='live-custom-method'){
  const actual=methods(ctx),present=actual.includes(row.detail.method);
  return finish(row,ctx,[{kind:'wire-method-declaration-query',expected:row.detail.method,actual,present,scope:'all current production CJS source declarations; native notification sequencing not inferred'}],{mode:'injected',reason:present?'Original method string is present, but original wire payload/sequencing and paired native evidence still require execution.':'Actual production protocol declares local Solidity methods rather than the frozen Dafny wire method.',unmet:[row.id+': original method payload and native sequencing not established']});
 }
 if(row.kind==='lifecycle'){
  const event={open:'onDidOpenTextDocument',edit:'onDidChangeTextDocument',save:'onDidSaveTextDocument','configuration-change':'onDidChangeConfiguration','server-crash':null}[row.id.slice(10)];
  return finish(row,ctx,[{kind:'lifecycle-event-query',phase:row.id.slice(10),event,registrations:event?eventRows(ctx.registrations,event):null,scope:ctx.registrations?.scope||null}],{unmet:[row.id+': designated injected lifecycle assertions do not establish native reference/candidate lifecycle equivalence']});
 }
 if(row.kind==='visual'){
  const [,phase,aspect]=row.id.split(':');
  const observation={kind:'phase-specific-visual-attempt',phase,aspect,pairedSession:ctx.nativePrerequisites?.pairedSession===true,receipt:null,substituteScope:'exact phase-validator and actual aspect-controller assertions; no synthetic image is native evidence'};
  const registry={kind:'actual-visual-registration',aspect,scope:ctx.registrations?.scope||null};
  if(['gutter','colours','icons'].includes(aspect))registry.decorations=ctx.registrations?.decorations||null;
  if(aspect==='status-bar')registry.statusBars=ctx.registrations?.statusBars||null;
  if(aspect==='hover')registry.providers=providerRows(ctx.registrations,'registerHoverProvider');
  if(aspect==='code-lenses')registry.providers=providerRows(ctx.registrations,'registerCodeLensProvider');
  if(aspect==='squiggles')registry.query=sourceQuery(ctx,'createDiagnosticCollection|relatedInformation');
  return finish(row,ctx,[observation,registry],{unmet:[`${row.id}: current native ${phase}/${aspect} screenshot, DOM, accessibility and source/state-bracket receipt absent`,`${row.id}: original phase-specific rendered appearance cannot be inferred from injected state/validator controls`]});
 }
 if(row.kind!=='mechanical-callsite')throw Error('Unsupported mechanical kind '+row.kind);
 const original={kind:'original-callsite-contract',api:row.detail.api,expression:row.detail.expression,upstream:row.upstream};
 if(/ghostDiagnostics/.test(row.id)||row.detail.expression.includes('dafny/ghost')){
  const query=sourceQuery(ctx,'markGhostStatements|dafny/ghost/diagnostics|GhostDecoration|ghostDiagnostics'),keys=settings(ctx.manifest).filter(key=>/ghost/i.test(key));
  const absent=query.matches.length===0&&keys.length===0;
  return finish(row,ctx,[original,query,{kind:'ghost-setting-query',settings:keys},registration(row,ctx)],{missing:absent,reason:absent?'No ghost setting, notification producer or ghost-specific decoration/lifecycle declaration exists in current production sources; unrelated proof gutters are separate.':'Ghost-related candidate declarations were observed; complete original ghost behavior still lacks required evidence.'});
 }
 if(/Installer|dafnyInstallation/.test(row.id)){
  const query=sourceQuery(ctx,'latest stable version|latest nightly version|newToolVersion|Dafny executable|Dafny.*installation'),keys=settings(ctx.manifest).filter(key=>/install|nightly|migration|download/i.test(key)),commands=(ctx.registrations?.commands||[]).filter(command=>/install|nightly|migration|download/i.test(command));
  const absent=query.matches.length===0&&keys.length===0&&commands.length===0;
  return finish(row,ctx,[original,query,{kind:'installer-interface-query',settings:keys,commands,scope:ctx.registrations?.scope||null}],{missing:absent,reason:absent?'The original runtime installer/version/migration notification path is absent; the observed local startup actions validate configured Node/backend paths instead.':'Possible installer declarations were observed; the original downloader/migration branch requires targeted runtime validation.'});
 }
 if(row.detail.api==='registerTextDocumentContentProvider'){
  const found=registration(row,ctx);
  return finish(row,ctx,[original,found,sourceQuery(ctx,'registerTextDocumentContentProvider|SCHEME\\s*=')],{missing:!found.anyProvider&&!!ctx.registrations,reason:found.anyProvider?'An activated virtual-content provider exists, but its local obligation-document scheme/content differs from the original Dafny library placeholder provider.':'No activated virtual-content provider was observed; source/provider registration evidence remains explicit.',unmet:found.matchingScheme?[]:[row.id+': original Dafny library scheme/content not reproduced']});
 }
 if(row.id.includes('dafnyLanguageClient')){
  const wire=row.detail.expression.match(/['"](dafny[^'"]+)['"]/)?.[1],actual=methods(ctx),present=wire?actual.includes(wire):false;
  const detail=[original,{kind:'exact-protocol-query',expected:wire||null,present,actual}];
  if(row.detail.expression.includes('counterExample')){
   const install=traceInstall(ctx.source('vscode/src/extension.cjs'));
   detail.push({kind:'positioned-trace-producer-query',...install});
   return finish(row,ctx,detail,{missing:!install.requestAdapter,unmet:install.requestAdapter?[]:[traceUnmet],reason:'The production trace installation and exact unavailable-producer control distinguish absent positioned producer from the existing trace consumer.'});
  }
  return finish(row,ctx,detail,{reason:present?'The original wire method is declared; original payload and lifecycle evidence remains unmet.':'Current protocol methods differ from the original Dafny notification/request contract.',unmet:[row.id+': exact original wire method/schema and native ordering are not established']});
 }
 const actual=registration(row,ctx),detail=[original,actual];
 if(row.id.includes('relatedError')){
  const query=sourceQuery(ctx,'RelatedErrorDecoration|relatedErrorDecoration|clearRelatedErrors|refreshRelatedErrors');
  detail.push(query);
  return finish(row,ctx,detail,{missing:query.matches.length===0,reason:'Current related-information diagnostics and exact linked-range controls are observed separately from the absent dedicated inline related-error decoration/lifecycle declaration.'});
 }
 if(row.id.includes('compileCommands'))return finish(row,ctx,detail,{reason:'Activated local compiler/concrete command and exact operation assertion are observed; compiler AST/typed-model runtime and finite import JSON differ from original Dafny compile/run/test semantics.',unmet:[row.id+': original CLI arguments, runtime semantics and native error/action correspondence differ or remain unproved']});
 if(row.id.includes('verificationTraceView')){
  const query=sourceQuery(ctx,'Verification trace request failed|createTextEditorDecorationType|hideVerificationTrace');detail.push(query,{kind:'positioned-trace-producer-query',...traceInstall(ctx.source('vscode/src/extension.cjs'))});
  return finish(row,ctx,detail,{reason:'Actual trace command/event/consumer declarations and the exact named consumer assertion are observed. Existing Hide is retained as implemented; native positioned-producer/display/error correspondence is not established.'});
 }
 return finish(row,ctx,detail,{reason:'The exact activated API/command/event observation and named production-controller assertion were checked; original full native/default/lifecycle/appearance and independent judgments remain unmet.'});
}
module.exports={specs,featureBindings,files,probe};
