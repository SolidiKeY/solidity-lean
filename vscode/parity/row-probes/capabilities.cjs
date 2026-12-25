'use strict';
// Executable capability observations. Expected rows are fixtures, not prior verdicts.
const assert = require('node:assert/strict');
const {bindFeatures} = require('./feature-bindings.cjs');
const specs = [
  {
    "id": "submenus:dafny.context",
    "kind": "submenus",
    "detail": {
      "id": "dafny.context",
      "label": "Dafny"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope"
      }
    ]
  },
  {
    "id": "menus:editor/context",
    "kind": "menus",
    "detail": [
      {
        "when": "editorTextFocus && editorLangId == dafny",
        "submenu": "dafny.context",
        "group": "7_Dafny@5"
      }
    ],
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope"
      }
    ]
  },
  {
    "id": "menus:dafny.context",
    "kind": "menus",
    "detail": [
      {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.build",
        "group": "7_Dafny@5"
      },
      {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.buildCustomArgs",
        "group": "7_Dafny@6"
      },
      {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.run",
        "group": "7_Dafny@7"
      },
      {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.test",
        "group": "7_Dafny@8"
      },
      {
        "when": "editorTextFocus && editorLangId == dafny && dafny.verificationTraceMenu.CanShowVerificationTrace",
        "command": "dafny.showVerificationTrace",
        "group": "7_Dafny@1"
      },
      {
        "when": "editorTextFocus && editorLangId == dafny && !dafny.verificationTraceMenu.CanShowVerificationTrace",
        "command": "dafny.hideVerificationTrace",
        "group": "7_Dafny@2"
      },
      {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.copyVerificationTrace",
        "group": "7_Dafny@2"
      }
    ],
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope"
      }
    ]
  },
  {
    "id": "keybindings:dafny.build",
    "kind": "keybindings",
    "detail": {
      "command": "dafny.build",
      "key": "ctrl+shift+b",
      "mac": "⇧⌘B",
      "when": "editorTextFocus && editorLangId == dafny"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands"
      }
    ],
    "command": "solidityLean.build"
  },
  {
    "id": "keybindings:dafny.run",
    "kind": "keybindings",
    "detail": {
      "command": "dafny.run",
      "key": "f5",
      "mac": "f5",
      "when": "editorTextFocus && editorLangId == dafny"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands"
      }
    ],
    "command": "solidityLean.run"
  },
  {
    "id": "keybindings:dafny.test",
    "kind": "keybindings",
    "detail": {
      "command": "dafny.test",
      "key": "shift+f5",
      "mac": "⇧f5",
      "when": "editorTextFocus && editorLangId == dafny"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands"
      }
    ],
    "command": "solidityLean.test"
  },
  {
    "id": "keybindings:dafny.buildCustomArgs",
    "kind": "keybindings",
    "detail": {
      "command": "dafny.buildCustomArgs",
      "key": "f6",
      "mac": "f6",
      "when": "editorTextFocus && editorLangId == dafny"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands"
      }
    ],
    "command": "solidityLean.buildCustomArgs"
  },
  {
    "id": "keybindings:dafny.showVerificationTrace",
    "kind": "keybindings",
    "detail": {
      "command": "dafny.showVerificationTrace",
      "key": "f7",
      "when": "editorTextFocus && editorLangId == dafny"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/trace-presentation.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests"
      }
    ],
    "command": "solidityLean.showVerificationTrace"
  },
  {
    "id": "keybindings:dafny.hideVerificationTrace",
    "kind": "keybindings",
    "detail": {
      "command": "dafny.hideVerificationTrace",
      "key": "f8",
      "when": "editorTextFocus && editorLangId == dafny"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/trace-presentation.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests"
      }
    ],
    "command": "solidityLean.hideVerificationTrace"
  },
  {
    "id": "languages:dafny",
    "kind": "languages",
    "detail": {
      "id": "dafny",
      "aliases": [
        "Dafny",
        "dafny"
      ],
      "extensions": [
        ".dfy",
        ".dfyi"
      ],
      "configuration": "./dafny-language-configuration.json"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/syntaxes/solidity.tmLanguage.json",
      "vscode/language-configuration.json"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope"
      }
    ]
  },
  {
    "id": "grammars:dafny",
    "kind": "grammars",
    "detail": {
      "language": "dafny",
      "scopeName": "text.dfy.dafny",
      "path": "./syntaxes/Dafny.tmLanguage"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/syntaxes/solidity.tmLanguage.json",
      "vscode/language-configuration.json"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope"
      }
    ]
  },
  {
    "id": "setting:dafny.automaticVerification",
    "kind": "setting",
    "detail": {
      "type": "string",
      "default": "onchange",
      "enum": [
        "never",
        "onchange",
        "onsave"
      ],
      "description": "When Dafny should run verification automatically (requires restart). Notes:\n* If set on 'never', it is always possible to trigger verification of individual declarations manually using the test interface of VSCode if the option 'Display Verification As Tests' is checked\n* In any case but especially if using 'onchange', with versions of Dafny published after June 11, 2023, you can use the `{:only}` attribute on assertions and declarations to restrict verification temporarily"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/parity/configuration-lifecycle.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "rapid server configuration changes reopen only the newest generation and disposal suppresses delayed opens"
      }
    ],
    "setting": "automaticVerification"
  },
  {
    "id": "setting:dafny.verificationTimeLimit",
    "kind": "setting",
    "detail": {
      "type": "number",
      "default": "20",
      "description": "Maximum number of time in seconds to verify a document, 0=infinite (requires restart)"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/parity/verification-limit.cjs"
    ],
    "setting": "timeoutMs"
  },
  {
    "id": "setting:dafny.verificationVirtualCores",
    "kind": "setting",
    "detail": {
      "type": "number",
      "default": "0",
      "description": "Maximum number of virtual cores that may be used for verification, 0=auto (requires restart)"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/worker-pool.cjs"
    ],
    "setting": "workers"
  },
  {
    "id": "setting:dafny.verificationCachingPolicy",
    "kind": "setting",
    "detail": {
      "type": "string",
      "enum": [
        "No caching",
        "Basic caching",
        "Advanced caching"
      ],
      "enumDescriptions": [
        "Reverifies the whole file after each change",
        "Keeps a per-procedure cache of verification results",
        "Keeps a per-assertion cache of verification results"
      ],
      "default": "No caching",
      "description": "EXPERIMENTAL: How Dafny reuses previous verification results as a source file is being edited (requires restart)."
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ],
    "setting": "verificationCachingPolicy"
  },
  {
    "id": "setting:dafny.markGhostStatements",
    "kind": "setting",
    "detail": {
      "type": "boolean",
      "default": "true",
      "description": "Mark ghost statements in the code (requires restart and Dafny 3.4.0+)"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/diagnostic-state.cjs"
    ],
    "setting": "markGhostStatements"
  },
  {
    "id": "setting:dafny.displayGutterStatus",
    "kind": "setting",
    "detail": {
      "type": "boolean",
      "default": "true",
      "description": "Display verification status in the gutter (requires restart and Dafny 3.7.0+)"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/automatic-testing.cjs",
      "vscode/src/testing-tree.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/hierarchy.test.cjs",
        "name": "accepted rows form contract/function hierarchy without inventing parent proof results or source ranges"
      }
    ],
    "setting": "displayGutterStatus"
  },
  {
    "id": "setting:dafny.displayVerificationAsTests",
    "kind": "setting",
    "detail": {
      "type": "boolean",
      "default": "true",
      "description": "Display verification status both in the test panel, and as actionable buttons next to top-level symbols in the editor (requires restart and Dafny 3.8.1+)"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/automatic-testing.cjs",
      "vscode/src/testing-tree.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/hierarchy.test.cjs",
        "name": "accepted rows form contract/function hierarchy without inventing parent proof results or source ranges"
      }
    ],
    "setting": "displayVerificationAsTests"
  },
  {
    "id": "setting:dafny.dafnyPlugins",
    "kind": "setting",
    "detail": {
      "type": "array",
      "items": {
        "type": "string"
      },
      "default": [],
      "description": "(Deprecated, use repeated --plugin:<path> in Language Server Launch Args) Absolute paths to assemblies to be used as plugins (requires restart and Dafny 3.4.0+).\nExample 1: /user/home/dafnyplugin.dll\nExample 2: /user/home/dafnyplugin.dll,oneArgument\nExample 3: /user/home/dafnyplugin.dll,\"argument with space and \\\" escaped quote\" secondArgument"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs",
      "vscode/src/lean-session.cjs"
    ],
    "setting": "dafnyPlugins"
  },
  {
    "id": "setting:dafny.dafnyServerArguments",
    "kind": "setting",
    "detail": {
      "type": "array",
      "items": {
        "type": "string"
      },
      "default": [],
      "description": "Optional array of strings to use an options when starting 'dafny server', the language server that powers this extension. Only works if the Dafny version is 3.10 or greater. Available options can be seen using 'dafny server --help'. Note that for project specific options, it is better to configure them in a Dafny project file, which the Dafny extension then automatically finds and uses."
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs",
      "vscode/src/lean-session.cjs"
    ],
    "setting": "dafnyServerArguments"
  },
  {
    "id": "setting:dafny.cliPath",
    "kind": "setting",
    "detail": {
      "type": "string",
      "default": null,
      "description": "Path to Dafny.exe, Dafny.dll or a Dafny executable. Only used when 'custom' is the chosen Dafny version. The Dafny version must be 3.10 or greater."
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/startup.cjs"
    ],
    "setting": "backendPath"
  },
  {
    "id": "setting:dafny.compilerOutputDir",
    "kind": "setting",
    "detail": {
      "type": "string",
      "default": "bin",
      "description": "Absolute or relative path to the compilation output directory."
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands"
      }
    ],
    "setting": "compilerOutputDir"
  },
  {
    "id": "setting:dafny.dafnyRunArguments",
    "kind": "setting",
    "detail": {
      "type": "array",
      "items": {
        "type": "string"
      },
      "default": [],
      "description": "Optional array of strings to pass as options when invoking `dafny run` and `dafny build`. Available options can be seen using 'dafny run --help'"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs",
      "vscode/src/lean-session.cjs"
    ],
    "setting": "dafnyRunArguments"
  },
  {
    "id": "setting:dafny.version",
    "kind": "setting",
    "detail": {
      "type": "string",
      "enum": [
        "latest stable release",
        "4.11.0",
        "4.10.0",
        "4.9.1",
        "4.9.0",
        "4.8.1",
        "4.8.0",
        "4.7.0",
        "4.6.0",
        "4.5.0",
        "4.4.0",
        "4.3.0",
        "4.2.0",
        "4.1.0",
        "4.0.0",
        "3.13.1",
        "3.12.0",
        "3.11.0",
        "3.10.0",
        "3.9.1",
        "3.9.0",
        "3.8.1",
        "3.8.0",
        "3.7.3",
        "3.6.0",
        "3.5.0",
        "3.4.2",
        "3.3.0",
        "3.2.0",
        "custom",
        "latest nightly"
      ],
      "default": "latest stable release",
      "description": "The preferred Dafny version to use (requires restart). Select 'custom' and configure the option 'Cli Path' to use the Dafny binary at that location."
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs",
      "vscode/src/lean-session.cjs"
    ],
    "setting": "version"
  },
  {
    "id": "setting:dafny.dotnetExecutablePath",
    "kind": "setting",
    "detail": {
      "type": "string",
      "description": "The absolute path of the dotnet binary. Only necessary if dotnet is not in system PATH (you'll get an error if that's the case)."
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/startup.cjs"
    ],
    "setting": "nodePath"
  },
  {
    "id": "setting:dafny.colorVerificationTrace",
    "kind": "setting",
    "detail": {
      "type": "object",
      "default": {
        "backgroundColor": null,
        "fontColor": null
      },
      "description": "Customize the color (HEX) of failing contexts. There are two default colors: for dark theme (#0d47a1, #e3f2fd) and light theme (#bbdefb, #102027). This color setting will override both defaults."
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/trace-presentation.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests"
      }
    ],
    "setting": "verificationTraceColor"
  },
  {
    "id": "setting:dafny.terminalCommandPrefix",
    "kind": "setting",
    "detail": {
      "type": "string",
      "default": null,
      "description": "The prefix to use when executing a command in the VS Code terminal. Defaults to & on windows."
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs",
      "vscode/src/lean-session.cjs"
    ],
    "setting": "terminalCommandPrefix"
  },
  {
    "id": "commands:dafny.build",
    "kind": "commands",
    "detail": {
      "command": "dafny.build",
      "title": "Dafny: Build"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands"
      }
    ],
    "command": "solidityLean.build"
  },
  {
    "id": "commands:dafny.buildCustomArgs",
    "kind": "commands",
    "detail": {
      "command": "dafny.buildCustomArgs",
      "title": "Dafny: Build with Custom Arguments"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands"
      }
    ],
    "command": "solidityLean.buildCustomArgs"
  },
  {
    "id": "commands:dafny.test",
    "kind": "commands",
    "detail": {
      "command": "dafny.test",
      "title": "Dafny: Test"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands"
      }
    ],
    "command": "solidityLean.test"
  },
  {
    "id": "commands:dafny.run",
    "kind": "commands",
    "detail": {
      "command": "dafny.run",
      "title": "Dafny: Run"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/source-commands.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands"
      }
    ],
    "command": "solidityLean.run"
  },
  {
    "id": "commands:dafny.showVerificationTrace",
    "kind": "commands",
    "detail": {
      "command": "dafny.showVerificationTrace",
      "title": "Dafny: Show verification trace (experimental)"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/trace-presentation.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests"
      }
    ],
    "command": "solidityLean.showVerificationTrace"
  },
  {
    "id": "commands:dafny.hideVerificationTrace",
    "kind": "commands",
    "detail": {
      "command": "dafny.hideVerificationTrace",
      "title": "Dafny: Hide verification trace (experimental)"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/trace-presentation.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests"
      }
    ],
    "command": "solidityLean.hideVerificationTrace"
  },
  {
    "id": "commands:dafny.copyVerificationTrace",
    "kind": "commands",
    "detail": {
      "command": "dafny.copyVerificationTrace",
      "title": "Dafny: Copy verification trace as Dafny (experimental)"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/trace-presentation.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests"
      }
    ],
    "command": "solidityLean.copyVerificationTrace"
  },
  {
    "id": "commands:dafny.restartServer",
    "kind": "commands",
    "detail": {
      "command": "dafny.restartServer",
      "title": "Dafny: Restart server"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/editor-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "rapid server configuration changes reopen only the newest generation and disposal suppresses delayed opens"
      }
    ],
    "command": "solidityLean.restartServer"
  },
  {
    "id": "protocol:dafny/textDocument/symbolStatus",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafny/textDocument/symbolStatus"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "protocol:dafny/counterExample",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafny/counterExample"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "protocol:dafny/ghost/diagnostics",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafny/ghost/diagnostics"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "protocol:dafny/verification/status/gutter",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafny/verification/status/gutter"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "protocol:dafny/compilation/status",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafny/compilation/status"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "protocol:dafnyLanguageServerVersionReceived",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafnyLanguageServerVersionReceived"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "protocol:dafny/verification/started",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafny/verification/started"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "protocol:dafny/verification/completed",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafny/verification/completed"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "protocol:dafny/textDocument/verifySymbol",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafny/textDocument/verifySymbol"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "protocol:dafny/textDocument/cancelVerifySymbol",
    "kind": "custom-protocol",
    "detail": {
      "method": "dafny/textDocument/cancelVerifySymbol"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs"
    ]
  },
  {
    "id": "handler:DafnyTextDocumentHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyTextDocumentHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/editor-document.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/diagnostic-state.test.cjs",
        "name": "diagnostics and same-document related ranges move through UTF16/CRLF edits; foreign ranges stay fixed"
      }
    ],
    "method": "textDocument/didOpen"
  },
  {
    "id": "handler:DafnyDocumentSymbolHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyDocumentSymbolHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ],
    "method": "textDocument/documentSymbol"
  },
  {
    "id": "handler:DafnyHoverHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyHoverHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs",
      "vscode/parity/proof-help.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/hover-provider.test.cjs",
        "name": "service Markdown hover preserves markup at the real production provider boundary"
      }
    ],
    "method": "textDocument/hover"
  },
  {
    "id": "handler:DafnyDefinitionHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyDefinitionHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ],
    "method": "textDocument/definition"
  },
  {
    "id": "handler:DafnyReferencesHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyReferencesHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ],
    "method": "textDocument/references"
  },
  {
    "id": "handler:DafnyRenameHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyRenameHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ],
    "method": "textDocument/rename"
  },
  {
    "id": "handler:DafnyCompletionHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyCompletionHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ],
    "method": "textDocument/completion"
  },
  {
    "id": "handler:DafnySignatureHelpHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnySignatureHelpHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ],
    "method": "textDocument/signatureHelp"
  },
  {
    "id": "handler:DafnyCounterExampleHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyCounterExampleHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/counterexample.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/counterexample.test.cjs",
        "name": "requires certified source-goal evidence and audited certificate metadata"
      }
    ],
    "method": "solidityLean/verify"
  },
  {
    "id": "handler:DafnyCodeActionHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyCodeActionHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ],
    "method": "textDocument/codeAction"
  },
  {
    "id": "handler:DafnyFormattingHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyFormattingHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ],
    "method": "textDocument/formatting"
  },
  {
    "id": "handler:VerificationHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "VerificationHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/lsp-worker.cjs",
      "vscode/src/direct-runtime.cjs"
    ],
    "method": "solidityLean/verify"
  },
  {
    "id": "handler:DafnyWorkspaceSymbolHandler",
    "kind": "language-server-handler",
    "detail": {
      "handler": "DafnyWorkspaceSymbolHandler"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lsp.test.cjs",
        "name": "LSP transport preserves UTF-8 framing and document/request ordering"
      }
    ],
    "method": "workspace/symbol"
  },
  {
    "id": "behavior:gutter-status",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/automatic-testing.cjs",
      "vscode/src/testing-tree.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/hierarchy.test.cjs",
        "name": "accepted rows form contract/function hierarchy without inventing parent proof results or source ranges"
      }
    ]
  },
  {
    "id": "behavior:ghost-highlighting",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/diagnostic-state.cjs"
    ],
    "absence": {
      "manifest": "markGhostStatements",
      "tokens": [
        "ghostDiagnostics",
        "ghost/diagnostics"
      ]
    }
  },
  {
    "id": "behavior:verification-tests",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/automatic-testing.cjs",
      "vscode/src/testing-tree.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/hierarchy.test.cjs",
        "name": "accepted rows form contract/function hierarchy without inventing parent proof results or source ranges"
      }
    ]
  },
  {
    "id": "behavior:compilation-status",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/status-summary.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "document scheduling does not fabricate per-function running states"
      }
    ]
  },
  {
    "id": "behavior:verification-trace",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/trace-presentation.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests"
      }
    ]
  },
  {
    "id": "behavior:related-errors",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/diagnostic-state.cjs",
      "vscode/parity/related-diagnostics.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/diagnostic-state.test.cjs",
        "name": "diagnostics and same-document related ranges move through UTF16/CRLF edits; foreign ranges stay fixed"
      }
    ]
  },
  {
    "id": "behavior:status-bar-actions",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/status-summary.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "document scheduling does not fabricate per-function running states"
      }
    ]
  },
  {
    "id": "behavior:version-status",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/startup.cjs"
    ]
  },
  {
    "id": "behavior:server-installation",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/startup.cjs"
    ],
    "absence": {
      "manifest": "version",
      "tokens": [
        "installDafny",
        "downloadDafny",
        "latest stable release"
      ]
    }
  },
  {
    "id": "behavior:launch-and-concurrency",
    "kind": "editor-behavior",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/worker-pool.cjs",
      "vscode/parity/concurrency-lifecycle.cjs"
    ]
  },
  {
    "id": "commands:dafny.openStatusBarMenu",
    "kind": "commands",
    "detail": {
      "command": "dafny.openStatusBarMenu",
      "discovery": "source constant, including unmanifested runtime commands"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/status-summary.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/status-summary.test.cjs",
        "name": "document scheduling does not fabricate per-function running states"
      }
    ],
    "command": "solidityLean.openStatusBarMenu"
  },
  {
    "id": "behavior:language-editing-configuration",
    "kind": "editor-behavior",
    "detail": {
      "scope": "comments, brackets, auto-closing and surrounding pairs"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/language-configuration.json",
      "vscode/parity/editor-language-lifecycle.cjs"
    ]
  },
  {
    "id": "behavior:project-discovery-and-ownership",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "project-discovery-and-ownership"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/project.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/project.test.cjs",
        "name": "project snapshots resolve remapped cyclic imports and exact unsaved dependencies"
      }
    ]
  },
  {
    "id": "behavior:project-includes-and-solver-options",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "project-includes-and-solver-options"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/project.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/project.test.cjs",
        "name": "project snapshots resolve remapped cyclic imports and exact unsaved dependencies"
      }
    ]
  },
  {
    "id": "behavior:parse-resolution-verification-diagnostics",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "parse-resolution-verification-diagnostics"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/diagnostic-state.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/diagnostic-state.test.cjs",
        "name": "diagnostics and same-document related ranges move through UTF16/CRLF edits; foreign ranges stay fixed"
      }
    ]
  },
  {
    "id": "behavior:member-and-attribute-completion",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "member-and-attribute-completion"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/project.test.cjs",
        "name": "incomplete member completion filters by live receiver type"
      }
    ]
  },
  {
    "id": "behavior:assertion-batch-hover-cost",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "assertion-batch-hover-cost"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs",
      "vscode/src/status-summary.cjs"
    ],
    "absence": {
      "tokens": [
        "assertionBatch",
        "verificationCost",
        "resourceUsage"
      ]
    }
  },
  {
    "id": "behavior:cache-invalidation-and-migration",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "cache-invalidation-and-migration"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/lookup-state.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lookup-state.test.cjs",
        "name": "unaffected definitions and symbols survive an incomplete insertion with exact UTF16 ranges"
      }
    ]
  },
  {
    "id": "behavior:scheduling-fairness-and-contention",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "scheduling-fairness-and-contention"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/worker-pool.cjs",
      "vscode/parity/concurrency-lifecycle.cjs"
    ]
  },
  {
    "id": "behavior:concurrent-interactions-and-large-projects",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "concurrent-interactions-and-large-projects"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/worker-pool.cjs",
      "vscode/parity/concurrency-lifecycle.cjs"
    ]
  },
  {
    "id": "behavior:thread-retention",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "thread-retention"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/child-lifetime.cjs",
      "vscode/src/worker-pool.cjs",
      "vscode/src/lean-session.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/retention.test.cjs",
        "name": "compiler worker disposal settles child close before returning success"
      }
    ]
  },
  {
    "id": "behavior:proof-code-actions-and-resolution",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "proof-code-actions-and-resolution"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs"
    ],
    "absence": {
      "tokens": [
        "proofCodeAction",
        "failedPostcondition",
        "failedPostconditionLocation"
      ]
    }
  },
  {
    "id": "behavior:symbol-lookup-and-diagnostic-migration",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "symbol-lookup-and-diagnostic-migration"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/lookup-state.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/lookup-state.test.cjs",
        "name": "unaffected definitions and symbols survive an incomplete insertion with exact UTF16 ranges"
      }
    ]
  },
  {
    "id": "behavior:solver-process-retention",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "solver-process-retention"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/child-lifetime.cjs",
      "vscode/src/worker-pool.cjs",
      "vscode/src/lean-session.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/retention.test.cjs",
        "name": "compiler worker disposal settles child close before returning success"
      }
    ]
  },
  {
    "id": "behavior:stdlib-and-refinement-navigation",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "stdlib-and-refinement-navigation"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs",
      "vscode/src/project.cjs"
    ],
    "absence": {
      "tokens": [
        "Refinement",
        "refinementNavigation",
        "DafnyStandardLibrary"
      ]
    }
  },
  {
    "id": "behavior:hover-before-verification-completes",
    "kind": "independent-audit-family",
    "detail": {
      "scope": "hover-before-verification-completes"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/language-services.cjs",
      "vscode/parity/proof-help.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/hover-provider.test.cjs",
        "name": "service Markdown hover preserves markup at the real production provider boundary"
      }
    ]
  },
  {
    "id": "behavior:testing-exclusions-and-state-transitions",
    "kind": "independent-audit-family",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/automatic-testing.cjs",
      "vscode/src/testing-tree.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/hierarchy.test.cjs",
        "name": "accepted rows form contract/function hierarchy without inventing parent proof results or source ranges"
      }
    ]
  },
  {
    "id": "behavior:expanded-related-diagnostics",
    "kind": "independent-audit-family",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/diagnostic-state.cjs",
      "vscode/parity/related-diagnostics.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/diagnostic-state.test.cjs",
        "name": "diagnostics and same-document related ranges move through UTF16/CRLF edits; foreign ranges stay fixed"
      }
    ]
  },
  {
    "id": "behavior:startup-and-version-compatibility",
    "kind": "independent-audit-family",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/startup.cjs"
    ]
  },
  {
    "id": "behavior:plugin-handlers-and-code-actions",
    "kind": "independent-audit-family",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/native-plugin.cjs"
    ],
    "absence": {
      "manifest": "dafnyPlugins",
      "tokens": [
        "pluginHandlers",
        "registerPluginHandler"
      ]
    }
  },
  {
    "id": "behavior:assertion-splitting-and-task-scheduling",
    "kind": "independent-audit-family",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/worker-pool.cjs"
    ],
    "absence": {
      "tokens": [
        "splitAssertions",
        "assertionBatch",
        "assertionScheduling"
      ]
    }
  },
  {
    "id": "behavior:frontend-vc-generation-serialization",
    "kind": "independent-audit-family",
    "detail": {},
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/lean-session.cjs",
      "vscode/src/worker-pool.cjs"
    ]
  },
  {
    "id": "documentation:14.1. Dafny functionality within VSCode",
    "kind": "documentation",
    "detail": {
      "heading": "14.1. Dafny functionality within VSCode"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/diagnostic-state.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "documentation:14.2. Gutter highlights {#sec-gutter-highlights}",
    "kind": "documentation",
    "detail": {
      "heading": "14.2. Gutter highlights {#sec-gutter-highlights}"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/diagnostic-state.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  },
  {
    "id": "documentation:14.3. The Dafny Server {#sec-old-dafny-server}",
    "kind": "documentation",
    "detail": {
      "heading": "14.3. The Dafny Server {#sec-old-dafny-server}"
    },
    "files": [
      "vscode/package.json",
      "vscode/src/lsp-server.cjs",
      "vscode/src/lsp-client.cjs",
      "vscode/src/extension.cjs",
      "vscode/src/diagnostic-state.cjs"
    ],
    "assertions": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "status stays with each open document and stale background events cannot overwrite it"
      }
    ]
  }
];
const featureBindings = bindFeatures(specs, {
  'vscode/test/features/code-actions/counterexample.test.cjs': {
    'items carry the refuted obligation position and named model variables': ['protocol:dafny/counterExample', 'handler:DafnyCounterExampleHandler'],
    'only validated refuted evidence becomes an item; no fields are invented': ['protocol:dafny/counterExample', 'handler:DafnyCounterExampleHandler'],
    'handler reads the latest verification of the current version and never starts one': ['protocol:dafny/counterExample', 'handler:DafnyCounterExampleHandler'],
    'handler waits for running verification and refuses a result superseded by an edit': ['protocol:dafny/counterExample', 'handler:DafnyCounterExampleHandler'],
    'cancellation releases a waiting request': ['protocol:dafny/counterExample', 'handler:DafnyCounterExampleHandler'],
    'the server feature registers the exact Dafny wire method over RPC': ['protocol:dafny/counterExample', 'handler:DafnyCounterExampleHandler'],
  },
  'vscode/test/features/code-actions/formatting.test.cjs': {
    'formatting returns one whole-document edit that keeps every token': ['handler:DafnyFormattingHandler'],
    'an already formatted document gets no edit and is not recompiled': ['handler:DafnyFormattingHandler'],
    'stale requests and specification moves are refused': ['handler:DafnyFormattingHandler'],
    'the client provider maps server edits and reports no edit on refusal': ['handler:DafnyFormattingHandler'],
  },
  'vscode/test/features/code-actions/proof-code-actions.test.cjs': {
    'failed verification diagnostics list lazy proof actions; proved and compiler ones do not': ['handler:DafnyCodeActionHandler', 'behavior:proof-code-actions-and-resolution'],
    'resolution computes the command and refuses an edited document': ['handler:DafnyCodeActionHandler', 'behavior:proof-code-actions-and-resolution'],
    'proof help resolution refuses untrusted workspaces and missing documentation': ['handler:DafnyCodeActionHandler', 'behavior:proof-code-actions-and-resolution'],
    'plugin handlers add proof actions with owned edits and are isolated from each other': ['handler:DafnyCodeActionHandler', 'behavior:plugin-handlers-and-code-actions'],
  },
  'vscode/test/features/compile/compile-commands.test.cjs': {
    'Build, Build with custom arguments, Run and Test are registered and each runs on the active saved document': ['commands:dafny.build', 'commands:dafny.buildCustomArgs', 'commands:dafny.test', 'commands:dafny.run'],
    'custom Build with no arguments shows the NoArgumentsGiven error before admission; a cancelled prompt stays silent': ['commands:dafny.buildCustomArgs'],
    'compile commands do nothing for an untrusted workspace or a non-Solidity editor': ['commands:dafny.build', 'commands:dafny.buildCustomArgs', 'commands:dafny.test', 'commands:dafny.run'],
  },
  'vscode/test/features/compile/compile-status.test.cjs': {
    'compilation status mapping follows Dafny CompilationStatus names': ['behavior:compilation-status'],
    'a real document service emits dafny/compilation/status after each core status, per version': ['protocol:dafny/compilation/status', 'behavior:compilation-status'],
    'verification phases and a recompile that keeps a report close every spinner with ResolutionSucceeded': ['protocol:dafny/compilation/status', 'behavior:compilation-status'],
    'status bar shows the active document compilation status and ignores stale, foreign and closed packets': ['protocol:dafny/compilation/status', 'behavior:compilation-status'],
    'every Dafny compilation status name has status-bar text': ['behavior:compilation-status'],
  },
  'vscode/test/features/concurrency/assertion-splitting-and-task-scheduling.test.cjs': {
    'one verification is split into one task per ready obligation, selecting exactly that function': ['behavior:assertion-splitting-and-task-scheduling'],
    'a task is left whole when splitting cannot help or would lose evidence': ['behavior:assertion-splitting-and-task-scheduling'],
    'scheduling order: obligations nearest the most recent edit get the highest priority': ['behavior:assertion-splitting-and-task-scheduling'],
    'merging keeps listing order, keeps unsplit rows and rejects a task that answered another obligation': ['behavior:assertion-splitting-and-task-scheduling'],
    'runSplit proves the obligations on several workers at once and answers one report in listing order': ['behavior:assertion-splitting-and-task-scheduling'],
    'runSplit dispatches in scheduling order: the edited function is verified first': ['behavior:assertion-splitting-and-task-scheduling'],
    'a refuted or pending obligation is reported for its own row only': ['behavior:assertion-splitting-and-task-scheduling'],
    'the first failing split task cancels its siblings and frees the pool': ['behavior:assertion-splitting-and-task-scheduling'],
    'cancelling the caller cancels every split task with the cancellation code': ['behavior:assertion-splitting-and-task-scheduling'],
    'a worker that asks for the legacy build is reported to the caller instead of a merged report': ['behavior:assertion-splitting-and-task-scheduling'],
    'split tasks ordered by a recent edit still take turns with another document': ['behavior:assertion-splitting-and-task-scheduling'],
    'a listing that cannot be split runs as the one whole task': ['behavior:assertion-splitting-and-task-scheduling'],
    'split tasks of one document do not starve another document (shared owner turn)': ['behavior:assertion-splitting-and-task-scheduling'],
  },
  'vscode/test/features/concurrency/cache-invalidation-and-migration.test.cjs': {
    'the backend fingerprint is stable for unchanged inputs and changes with every relevant input': ['behavior:cache-invalidation-and-migration'],
    'an edit that keeps size and directory metadata still invalidates, and reverting restores the old fingerprint': ['behavior:cache-invalidation-and-migration'],
    'build artifacts belong to the full fingerprint only': ['behavior:cache-invalidation-and-migration'],
    'the compiled-verifier fingerprint follows its runtime files and the opt-out': ['behavior:cache-invalidation-and-migration'],
    'an unchanged document is answered from the cache; an edit misses and editing back hits again': ['behavior:cache-invalidation-and-migration'],
    'the cache separates verification options and documents': ['behavior:cache-invalidation-and-migration'],
    'a backend change invalidates every cached result, published report and diagnostic': ['behavior:cache-invalidation-and-migration'],
    'a backend change during verification discards the late result instead of caching it': ['behavior:cache-invalidation-and-migration'],
    'the result cache is bounded and evicts the least recently used entry': ['behavior:cache-invalidation-and-migration'],
    'an edit migrates verification diagnostics to the moved code as outdated warnings, never as results': ['behavior:cache-invalidation-and-migration'],
    'editing an imported file invalidates the importer and its cached result': ['behavior:cache-invalidation-and-migration'],
  },
  'vscode/test/features/concurrency/concurrent-interactions.test.cjs': {
    'rapid-edits (injected): automatic verification on change runs once after the burst, not once per keystroke': ['setting:dafny.automaticVerification'],
    'quiescence and disposal: no queued work, no pending request, every process exits': ['behavior:concurrent-interactions-and-large-projects'],
    'native concurrent interactions (real server, real compiler)': ['behavior:concurrent-interactions-and-large-projects'],
  },
  'vscode/test/features/concurrency/frontend-vc-generation-serialization.test.cjs': {
    'native: concurrent front-end requests run one at a time, in order, on one compiler process': ['behavior:frontend-vc-generation-serialization'],
    'native: a compile error in one document is reported for it alone and does not disturb the next document': ['behavior:frontend-vc-generation-serialization'],
    'native: cancelling a queued compile leaves the running one alone; cancelling the running one replaces the worker before the next': ['behavior:frontend-vc-generation-serialization'],
    'the service keeps one front-end worker whatever the proof worker count, also after reconfiguration': ['setting:dafny.verificationVirtualCores', 'behavior:frontend-vc-generation-serialization'],
    'one document compiles once however many requests need it at the same time': ['behavior:frontend-vc-generation-serialization'],
    'a long proof does not delay the front end of another document, and obligations are generated from the compile they were requested for': ['behavior:frontend-vc-generation-serialization'],
    'the verifier refuses a compile that does not belong to the text it is asked to prove': ['behavior:frontend-vc-generation-serialization'],
  },
  'vscode/test/features/concurrency/large-projects.test.cjs': {
    'large file (real server, real compiler, 1000 declarations)': ['behavior:concurrent-interactions-and-large-projects'],
  },
  'vscode/test/features/concurrency/launch-and-concurrency.test.cjs': {
    'workers launch lazily, never exceed the configured size and run that many tasks at once': ['behavior:launch-and-concurrency'],
    'a pool of size one is strictly serial on one process': ['behavior:launch-and-concurrency'],
    'launch waits for the previous generation to retire and for spawn admission': ['behavior:launch-and-concurrency'],
    'a refused spawn admission fails only that task and the pool launches a replacement': ['behavior:launch-and-concurrency'],
    'a crashed worker fails its task, is replaced, and concurrent tasks on other workers finish': ['behavior:launch-and-concurrency'],
    'disposal with running and queued tasks rejects them all and leaves no process': ['behavior:launch-and-concurrency'],
    'two workers verify the functions of one contract at the same time and the report keeps declaration order': ['behavior:launch-and-concurrency'],
    'one worker verifies the same contract in one whole-contract task': ['behavior:launch-and-concurrency'],
    'cancelling a parallel verification stops every split task and the edit that follows verifies only new source': ['behavior:launch-and-concurrency'],
  },
  'vscode/test/features/concurrency/scheduling-fairness-and-contention.test.cjs': {
    'one owner with a deep queue cannot starve another owner (round robin between owners)': ['behavior:scheduling-fairness-and-contention'],
    'the owner defaults to the task source, so two documents alternate without caller changes': ['behavior:scheduling-fairness-and-contention'],
    'tasks of one owner and tasks without an owner keep first-come-first-served order': ['behavior:scheduling-fairness-and-contention'],
    'priority orders the tasks of one owner and never lets one owner overtake another owner turn': ['behavior:scheduling-fairness-and-contention'],
    'an owner that already waited is not overtaken by a stream of owners seen for the first time': ['behavior:scheduling-fairness-and-contention'],
    'a continuous stream from one owner alternates with a waiting backlog instead of overtaking it': ['behavior:scheduling-fairness-and-contention'],
    'fairness holds with several workers: every owner runs before any owner runs twice more': ['behavior:scheduling-fairness-and-contention'],
    'contention is observable: queued and running load per owner, wait time and dispatch count': ['behavior:scheduling-fairness-and-contention'],
    'cancelling a queued task under contention frees its turn without retiring the busy worker': ['behavior:scheduling-fairness-and-contention'],
    'a queued task that times out under contention is rejected and never dispatched': ['behavior:scheduling-fairness-and-contention'],
    'the owner turn table stays bounded and keeps the turns of owners that still wait': ['behavior:scheduling-fairness-and-contention'],
  },
  'vscode/test/features/contributions/commands.test.cjs': {
    'every contributed command is registered at activation and every registered solidityLean command is contributed': [
      'commands:dafny.build', 'commands:dafny.buildCustomArgs', 'commands:dafny.test', 'commands:dafny.run', 'commands:dafny.showVerificationTrace',
      'commands:dafny.hideVerificationTrace', 'commands:dafny.copyVerificationTrace', 'commands:dafny.restartServer', 'commands:dafny.openStatusBarMenu'],
    'command titles carry the extension category and name what the command really produces': [
      'commands:dafny.build', 'commands:dafny.buildCustomArgs', 'commands:dafny.test', 'commands:dafny.run', 'commands:dafny.showVerificationTrace',
      'commands:dafny.hideVerificationTrace', 'commands:dafny.copyVerificationTrace', 'commands:dafny.restartServer', 'commands:dafny.openStatusBarMenu'],
  },
  'vscode/test/features/contributions/context-menu.test.cjs': {
    'the editor context opens one Solidity submenu only in trusted file-backed Solidity editors': ['submenus:dafny.context', 'menus:editor/context'],
    'every submenu item names a contributed command and keeps the trusted file scope': ['menus:dafny.context'],
    'submenu items use one 7_SolidityLean group in Dafny order, Solidity-only actions after them': ['menus:editor/context', 'menus:dafny.context'],
    'every extra menu condition is a context key that production code sets': ['menus:dafny.context'],
  },
  'vscode/test/features/contributions/documentation.test.cjs': {
    'README has the counterparts of Dafny manual sections 14.1 to 14.3': [
      'documentation:14.1. Dafny functionality within VSCode', 'documentation:14.2. Gutter highlights {#sec-gutter-highlights}',
      'documentation:14.3. The Dafny Server {#sec-old-dafny-server}'],
    'documented keybindings, settings and gutter states match the manifest and media': [
      'documentation:14.1. Dafny functionality within VSCode', 'documentation:14.2. Gutter highlights {#sec-gutter-highlights}',
      'documentation:14.3. The Dafny Server {#sec-old-dafny-server}'],
  },
  'vscode/test/features/contributions/keybindings.test.cjs': {
    'keybindings use the Dafny keys, valid key tokens and the trusted Solidity scope': [
      'keybindings:dafny.build', 'keybindings:dafny.run', 'keybindings:dafny.test', 'keybindings:dafny.buildCustomArgs',
      'keybindings:dafny.showVerificationTrace', 'keybindings:dafny.hideVerificationTrace'],
  },
  'vscode/test/features/contributions/language.test.cjs': {
    'the Solidity language and grammar contributions point at existing consistent files': ['languages:dafny', 'grammars:dafny'],
    'editing configuration covers comments, brackets, auto-closing and surrounding pairs consistently': ['languages:dafny', 'behavior:language-editing-configuration'],
    'the grammar scopes line and block comments with the configured delimiters': ['grammars:dafny'],
  },
  'vscode/test/features/contributions/settings.test.cjs': {
    'every contributed setting is read by production code under its own name': [
      'setting:dafny.automaticVerification', 'setting:dafny.verificationTimeLimit', 'setting:dafny.verificationVirtualCores',
      'setting:dafny.displayGutterStatus', 'setting:dafny.displayVerificationAsTests', 'setting:dafny.cliPath', 'setting:dafny.compilerOutputDir',
      'setting:dafny.dotnetExecutablePath', 'setting:dafny.colorVerificationTrace'],
    'setting schemas are well formed: defaults validate and executable paths need trust': [
      'setting:dafny.automaticVerification', 'setting:dafny.verificationTimeLimit', 'setting:dafny.verificationVirtualCores',
      'setting:dafny.displayGutterStatus', 'setting:dafny.displayVerificationAsTests', 'setting:dafny.cliPath', 'setting:dafny.compilerOutputDir',
      'setting:dafny.dotnetExecutablePath', 'setting:dafny.colorVerificationTrace'],
    'Dafny settings map to the documented analogues and absent ones stay absent until read': [
      'setting:dafny.automaticVerification', 'setting:dafny.verificationTimeLimit', 'setting:dafny.verificationVirtualCores',
      'setting:dafny.displayGutterStatus', 'setting:dafny.displayVerificationAsTests', 'setting:dafny.cliPath', 'setting:dafny.compilerOutputDir',
      'setting:dafny.dotnetExecutablePath', 'setting:dafny.colorVerificationTrace'],
  },
  'vscode/test/features/diagnostics/ghost-highlighting.test.cjs': {
    'ghost ranges cover exactly the SolKey specification tags, with continuations, in NatSpec only': ['behavior:ghost-highlighting'],
    'protocol: the server follows each publishDiagnostics with a dafny/ghost/diagnostics batch for that text': ['protocol:dafny/ghost/diagnostics', 'behavior:ghost-highlighting'],
    'the producer is discovered by the server feature registry, follows the document-status hook without wrapping notify, and disposal unsubscribes': ['protocol:dafny/ghost/diagnostics', 'behavior:ghost-highlighting'],
    'client: ghost ranges decorate only their document version, follow edits and clear on close': ['setting:dafny.markGhostStatements', 'behavior:ghost-highlighting'],
    'client: the decoration type and listeners are owned by the feature registry': ['behavior:ghost-highlighting'],
  },
  'vscode/test/features/diagnostics/parse-resolution-verification.test.cjs': {
    'diagnosticPhase names the phase from solc kinds and verifier ownership': ['behavior:parse-resolution-verification-diagnostics'],
    'a parse failure, then a resolution failure, then a verification failure each reach the document stream': ['behavior:parse-resolution-verification-diagnostics'],
  },
  'vscode/test/features/diagnostics/related-errors.test.cjs': {
    'relatedDecorations keeps only valid locations in the requested document, from any owner': ['behavior:related-errors', 'behavior:expanded-related-diagnostics'],
    'related errors decorate same-file locations, expand foreign ones into their own editor, and ignore other sources': ['behavior:related-errors', 'behavior:expanded-related-diagnostics'],
    'server related information reaches decorations, migrates with edits and is cleared on close': ['behavior:related-errors', 'behavior:expanded-related-diagnostics'],
  },
  'vscode/test/features/diagnostics/squiggles.test.cjs': {
    'compiler squiggles keep severity, code and solc source next to proof squiggles': ['behavior:parse-resolution-verification-diagnostics'],
  },
  'vscode/test/features/gutter/code-lens.test.cjs': {
    'symbol lenses are served by the one client command pair, with the lens target as sent': ['protocol:dafny/textDocument/verifySymbol', 'protocol:dafny/textDocument/cancelVerifySymbol'],
  },
  'vscode/test/features/gutter/gutter-view.test.cjs': {
    'icon mapping covers every line status and unknown codes draw nothing': ['behavior:gutter-status'],
    'decoration types follow the original contract: whole line, closed range, gutter icon and ruler colour': ['behavior:gutter-status'],
    'line statuses draw per icon; closed, foreign, stale and malformed notifications change nothing': ['protocol:dafny/verification/status/gutter', 'behavior:gutter-status'],
    'verifying lines animate between two frames and the timer stops when nothing is verifying': ['behavior:gutter-status'],
    'a resolution failure waits, then grays earlier statuses under the error lines; a newer result wins': ['behavior:gutter-status'],
    'edit, close, editor switches and the display setting redraw without losing other files': ['setting:dafny.displayGutterStatus', 'behavior:gutter-status'],
    'the feature registry owns the listener and every decoration type': ['protocol:dafny/verification/status/gutter'],
  },
  'vscode/test/features/gutter/server-protocol.test.cjs': {
    'open publishes the server version once, stale symbols and an empty gutter': ['protocol:dafny/textDocument/symbolStatus', 'protocol:dafnyLanguageServerVersionReceived'],
    'verifySymbol replies once scheduled; only the named function reports Running, then its outcome': ['protocol:dafny/textDocument/symbolStatus', 'protocol:dafny/textDocument/verifySymbol', 'handler:VerificationHandler'],
    'a document job queues every symbol without fabricating Running, and a failure marks its context': ['protocol:dafny/textDocument/symbolStatus', 'protocol:dafny/verification/status/gutter'],
    'an edit keeps earlier outcomes as obsolete lines and stale symbols; re-verification shows verifying': ['protocol:dafny/verification/status/gutter'],
    'cancelVerifySymbol aborts only a job that covers the symbol and closes the bracket unverified': [
      'protocol:dafny/verification/started', 'protocol:dafny/verification/completed', 'protocol:dafny/textDocument/cancelVerifySymbol',
      'handler:VerificationHandler'],
    'a compiler failure reports resolution-error lines, and no symbol can be verified': ['protocol:dafny/verification/status/gutter'],
    'verify and cancel requests refuse malformed, foreign, stale and symbol-free targets': ['protocol:dafny/textDocument/verifySymbol', 'protocol:dafny/textDocument/cancelVerifySymbol', 'handler:VerificationHandler'],
    'a cached result still gets its started/completed bracket; listing jobs get none': ['protocol:dafny/verification/started', 'protocol:dafny/verification/completed'],
    'the feature is discovered by the server registry, observes without wrapping notify, and disposal unsubscribes': ['protocol:dafny/textDocument/verifySymbol', 'handler:VerificationHandler'],
    'a job replaced by another closes its bracket before the next one starts': ['protocol:dafny/verification/started', 'protocol:dafny/verification/completed'],
    'only reported failures are errors; undecided rows stay stale and draw no error': ['protocol:dafny/verification/status/gutter'],
    'renamed or reordered declarations drop earlier outcomes instead of inheriting them': ['protocol:dafny/verification/status/gutter'],
  },
  'vscode/test/features/gutter/symbol-status.test.cjs': {
    'the client subscribes to the original notification methods and sends the original requests': [
      'protocol:dafny/textDocument/symbolStatus', 'protocol:dafnyLanguageServerVersionReceived', 'protocol:dafny/verification/started',
      'protocol:dafny/verification/completed', 'protocol:dafny/textDocument/verifySymbol', 'protocol:dafny/textDocument/cancelVerifySymbol'],
    'requests need trust, an open current document and a valid position; failures are reported once': ['protocol:dafny/textDocument/verifySymbol'],
    'reported state is recorded per open document version and never from closed, stale or malformed packets': ['protocol:dafny/textDocument/symbolStatus', 'protocol:dafny/verification/started', 'protocol:dafny/verification/completed'],
  },
  'vscode/test/features/hover/completion.test.cjs': {
    'a documentation comment completes NatSpec tags after @': ['behavior:member-and-attribute-completion'],
    'the label is the word under the cursor, so inserting it never repeats typed text': ['behavior:member-and-attribute-completion'],
    '@custom:key completes the clauses the frontend reads, then specification terms after a backslash': ['behavior:member-and-attribute-completion'],
    'ordinary comments, strings, closed comments and addresses in prose get no attributes': ['behavior:member-and-attribute-completion'],
    'global objects complete their members unless a declaration shadows the name': ['behavior:member-and-attribute-completion'],
    'recorded pinned-compiler types decide struct, enum, array, address, contract and global members': ['behavior:member-and-attribute-completion'],
    'the service answers member and attribute completion, and attributes survive a compiler error': ['handler:DafnyCompletionHandler', 'behavior:member-and-attribute-completion'],
    'the client hook registers @ and backslash triggers and maps attribute items': ['handler:DafnyCompletionHandler', 'behavior:member-and-attribute-completion'],
    'the hook leaves every other invocation to the base provider and never opens a code list': ['behavior:member-and-attribute-completion'],
    'stale, cancelled, disposed and invalid answers never produce suggestions': ['handler:DafnyCompletionHandler', 'behavior:member-and-attribute-completion'],
    'the production stdio server completes members and attributes on the pinned compiler': ['handler:DafnyCompletionHandler', 'behavior:member-and-attribute-completion'],
  },
  'vscode/test/features/hover/hover-cost.test.cjs': {
    'the cost of the obligation under the cursor is its time, rank and share of the file': ['behavior:assertion-batch-hover-cost'],
    'an obligation without a reported time has no invented cost or rank': ['behavior:assertion-batch-hover-cost'],
    'no obligation, no report, malformed rows and invalid positions give no hover': ['behavior:assertion-batch-hover-cost'],
    'a declaration is preferred to the synthesized constructor that spans its contract': ['behavior:assertion-batch-hover-cost'],
    'the request reads only the retained report of the current document version': ['behavior:assertion-batch-hover-cost'],
    'the feature registry discovers the request and serves it from the service': ['behavior:assertion-batch-hover-cost'],
    'the client hook asks the server once and renders source-derived names as escaped text': ['behavior:assertion-batch-hover-cost'],
    'an untimed or single obligation shows no rank or ranking list': ['behavior:assertion-batch-hover-cost'],
    'null, stale, cancelled, disposed and invalid answers never produce a hover': ['behavior:assertion-batch-hover-cost'],
    'non-Solidity documents are never sent to the server': ['behavior:assertion-batch-hover-cost'],
    'both hooks are in the discovered feature directories': ['behavior:assertion-batch-hover-cost'],
  },
  'vscode/test/features/hover/hover-declarations.test.cjs': {
    'every workload position hovers its exact Markdown declaration, range and definition': ['handler:DafnyHoverHandler'],
    'positions without a declaration hover nothing: keywords, literals, whitespace and comments': ['handler:DafnyHoverHandler'],
  },
  'vscode/test/features/hover/hover-lifecycle.test.cjs': {
    'hover answers with the declaration while verification is still running': ['behavior:hover-before-verification-completes'],
  },
  'vscode/test/features/hover/hover-provider.test.cjs': {
    'a Markdown declaration answer is appended as Markdown, untrusted and without HTML': ['handler:DafnyHoverHandler'],
    'hover content through the visual phases: open, first feedback, verified, proof broken, proof fixed': ['behavior:hover-before-verification-completes'],
  },
  'vscode/test/features/hover/signature-help.test.cjs': {
    'a resolved call shows the declaration it binds to, with returns and its documentation': ['handler:DafnySignatureHelpHandler'],
    'every parameter label is its own text inside the signature label': ['handler:DafnySignatureHelpHandler'],
    'unresolved overloads keep every candidate and activate the first that accepts the argument': ['handler:DafnySignatureHelpHandler'],
    'declarations, unknown callees and missing analysis give no signature': ['handler:DafnySignatureHelpHandler'],
    'the service answers signature help from the current document index': ['handler:DafnySignatureHelpHandler'],
    'the production stdio server answers signature help on the pinned compiler': ['handler:DafnySignatureHelpHandler'],
  },
  'vscode/test/features/navigation/capabilities.test.cjs': {
    'handler:DafnyDocumentSymbolHandler, handler:DafnyDefinitionHandler, handler:DafnyReferencesHandler, handler:DafnyRenameHandler, handler:DafnyWorkspaceSymbolHandler: the initialize reply of the production server declares each provider as {} and keeps every other capability': [
      'handler:DafnyTextDocumentHandler', 'handler:DafnyDocumentSymbolHandler', 'handler:DafnyHoverHandler', 'handler:DafnyDefinitionHandler',
      'handler:DafnyReferencesHandler', 'handler:DafnyRenameHandler', 'handler:DafnyCompletionHandler', 'handler:DafnySignatureHelpHandler',
      'handler:DafnyCodeActionHandler', 'handler:DafnyFormattingHandler', 'handler:DafnyWorkspaceSymbolHandler'],
  },
  'vscode/test/features/navigation/definition.test.cjs': {
    'handler:DafnyDefinitionHandler: every kind of use resolves to its compiler declaration name': ['handler:DafnyDefinitionHandler'],
    'handler:DafnyDefinitionHandler: keywords, literals, comments, builtins and whitespace have no definition': ['handler:DafnyDefinitionHandler'],
    'handler:DafnyDefinitionHandler: inherited, overridden, overloaded, imported and library declarations resolve across files': ['handler:DafnyDefinitionHandler'],
    'handler:DafnyDefinitionHandler: an unsaved imported buffer is the definition target, at its own positions': ['handler:DafnyDefinitionHandler'],
    'handler:DafnyDefinitionHandler: shadowing follows compiler scopes, and edits, stale versions and cancellation are honoured': ['handler:DafnyDefinitionHandler'],
  },
  'vscode/test/features/navigation/document-symbol.test.cjs': {
    'handler:DafnyDocumentSymbolHandler: the outline is the compiler declaration tree with exact UTF-16 CRLF ranges': ['handler:DafnyDocumentSymbolHandler'],
    'handler:DafnyDocumentSymbolHandler: only the requested document is outlined, never its imports or libraries': ['handler:DafnyDocumentSymbolHandler'],
    'handler:DafnyDocumentSymbolHandler: edits re-outline the new text; stale versions, closed and unknown documents are refused': ['handler:DafnyDocumentSymbolHandler'],
    'handler:DafnyDocumentSymbolHandler: a document that never compiled has no outline, and a broken edit keeps a marked relocated one': ['handler:DafnyDocumentSymbolHandler'],
  },
  'vscode/test/features/navigation/lookup-migration.test.cjs': {
    'behavior:symbol-lookup-and-diagnostic-migration: lookups and proof diagnostics migrate together through one edit and are replaced together by the next successful compilation': ['behavior:symbol-lookup-and-diagnostic-migration'],
  },
  'vscode/test/features/navigation/references.test.cjs': {
    'handler:DafnyReferencesHandler: all uses of a declaration are found from its name or from any use, with or without the declaration': ['handler:DafnyReferencesHandler'],
    'handler:DafnyReferencesHandler: document highlights are exactly the same-file references': ['handler:DafnyReferencesHandler'],
    'handler:DafnyReferencesHandler: references cross files through imports, overrides stay separate and overloads are not merged': ['handler:DafnyReferencesHandler'],
    'handler:DafnyReferencesHandler: dependents the document never imported are searched only inside a configured project root': ['handler:DafnyReferencesHandler'],
    'handler:DafnyReferencesHandler: unsaved buffers, edits during the search, stale versions and cancellation': ['handler:DafnyReferencesHandler'],
  },
  'vscode/test/features/navigation/refinement.test.cjs': {
    'behavior:stdlib-and-refinement-navigation: an override opens the declarations it refines, nearest first, across files': ['behavior:stdlib-and-refinement-navigation'],
    'behavior:stdlib-and-refinement-navigation: modifiers, public state variables and contracts follow compiler override facts': ['behavior:stdlib-and-refinement-navigation'],
    'behavior:stdlib-and-refinement-navigation: implementations are found in dependent workspace files the document never imported': ['behavior:stdlib-and-refinement-navigation'],
    'behavior:stdlib-and-refinement-navigation: an unsaved dependent buffer overrides disk and no project root keeps the search local': ['behavior:stdlib-and-refinement-navigation'],
    'behavior:stdlib-and-refinement-navigation: definitions and refinements resolve into include-path and remapped library files': ['behavior:stdlib-and-refinement-navigation'],
    'behavior:stdlib-and-refinement-navigation: stale, invalid, cancelled and failed-compilation requests never answer from old facts': ['behavior:stdlib-and-refinement-navigation'],
    'behavior:stdlib-and-refinement-navigation: the request is discovered by the server feature registry': ['behavior:stdlib-and-refinement-navigation'],
    'behavior:stdlib-and-refinement-navigation: editor providers map both directions to file locations for Solidity files only': ['behavior:stdlib-and-refinement-navigation'],
    'behavior:stdlib-and-refinement-navigation: editor providers drop stale, cancelled and malformed answers without a modal error': ['behavior:stdlib-and-refinement-navigation'],
    'behavior:stdlib-and-refinement-navigation: the editor feature is discovered by the feature registry': ['behavior:stdlib-and-refinement-navigation'],
  },
  'vscode/test/features/navigation/rename.test.cjs': {
    'handler:DafnyRenameHandler: prepareRename offers exactly the identifier under the cursor, or nothing': ['handler:DafnyRenameHandler'],
    'handler:DafnyRenameHandler: a rename edits every reference with exact UTF-16 ranges and the result compiles': ['handler:DafnyRenameHandler'],
    'handler:DafnyRenameHandler: a workspace rename groups edits per file, versioning open buffers and leaving unopened files unversioned': ['handler:DafnyRenameHandler'],
    'handler:DafnyRenameHandler: invalid names, collisions and specification text are refused before any edit is offered': ['handler:DafnyRenameHandler'],
    'handler:DafnyRenameHandler: a rename the compiler rejects, a broken dependent, stale versions and cancellation never return edits': ['handler:DafnyRenameHandler'],
  },
  'vscode/test/features/navigation/workspace-symbol.test.cjs': {
    'handler:DafnyWorkspaceSymbolHandler: a query finds matching declarations in unopened files, case-insensitively, once each': ['handler:DafnyWorkspaceSymbolHandler'],
    'handler:DafnyWorkspaceSymbolHandler: files that cannot mention the query are not compiled, and excluded directories are not searched': ['handler:DafnyWorkspaceSymbolHandler'],
    'handler:DafnyWorkspaceSymbolHandler: unsaved buffers replace their saved files': ['handler:DafnyWorkspaceSymbolHandler'],
    'handler:DafnyWorkspaceSymbolHandler: a file that does not compile is reported in the log and does not hide the others': ['handler:DafnyWorkspaceSymbolHandler'],
    'handler:DafnyWorkspaceSymbolHandler: cancellation, concurrent edits and a disposed service refuse instead of answering partially': ['handler:DafnyWorkspaceSymbolHandler'],
  },
  'vscode/test/features/project/discovery.test.cjs': {
    'nearest project file owns a source and resolves its imports from that root': ['behavior:project-discovery-and-ownership'],
    'discovery stops at the configured root, is optional, and leaves unowned files unchanged': ['behavior:project-discovery-and-ownership'],
    'creating, editing or deleting a project file makes the owning snapshot stale': ['behavior:project-discovery-and-ownership'],
    'malformed project files are reported with their path instead of being ignored': ['behavior:project-discovery-and-ownership'],
    'editor project-file helpers match the discovered project files': ['behavior:project-discovery-and-ownership'],
  },
  'vscode/test/features/project/document-lifecycle.test.cjs': {
    'open compiles the document within its discovered project and publishes versioned state': ['handler:DafnyTextDocumentHandler'],
    'edits apply in order, require increasing versions and drop stale compilation': ['handler:DafnyTextDocumentHandler'],
    'save checks the saved text and verifies on save only when configured': ['setting:dafny.automaticVerification', 'handler:DafnyTextDocumentHandler'],
    'close clears published diagnostics and forgets the document': ['handler:DafnyTextDocumentHandler'],
  },
  'vscode/test/features/project/includes-options.test.cjs': {
    'project includes, remappings and auto-detected libraries resolve imports': ['behavior:project-includes-and-solver-options'],
    'solver and compiler options come from the selected profile and are validated': ['behavior:project-includes-and-solver-options'],
    'settings includes and the configured root stay import roots inside a nested project': ['behavior:project-includes-and-solver-options'],
  },
  'vscode/test/features/retention/solver-process-retention.test.cjs': {
    'behavior:solver-process-retention: owned process counts are stable across open, edit, cancel, close and reopen, and zero after disposal': ['behavior:solver-process-retention'],
  },
  'vscode/test/features/retention/thread-retention.test.cjs': {
    'behavior:thread-retention: total owned threads stay within tolerance over ten edits per folder and return to zero on disposal': ['behavior:thread-retention'],
  },
  'vscode/test/features/startup/install.test.cjs': {
    'latest-tag selection, declared backend version and install validation': ['behavior:server-installation'],
    'latest installs the newest release tag with the Dafny installer message sequence, once': ['behavior:server-installation'],
    'an exact version installs its tag; latest-nightly installs the default branch head': ['behavior:server-installation'],
    'a failed nightly lookup warns and falls back to the latest stable release': ['behavior:server-installation'],
    'invalid requests, missing tags, untrusted workspaces and missing storage fail without a checkout': ['behavior:server-installation'],
    'disposal cancels a running download and removes its partial checkout': ['behavior:server-installation'],
    'a custom backend path is reported once, and the install command can switch to the installed backend': ['setting:dafny.cliPath', 'behavior:server-installation'],
    'a pinned major version change asks for confirmation before installing; a failure is an error message': ['setting:dafny.version', 'behavior:server-installation'],
    'a pinned minor difference offers an install; an unpinned or matching backend asks nothing': ['setting:dafny.version', 'behavior:server-installation'],
  },
  'vscode/test/features/startup/status-bar-recovery.test.cjs': {
    'the fifth crash within 3 minutes halts restarts and offers a status-bar and message restart action': ['behavior:status-bar-actions'],
  },
  'vscode/test/features/startup/version.test.cjs': {
    'the alias is the exact Dafny wire method and accepts a bounded version string': ['protocol:dafnyLanguageServerVersionReceived'],
    'an agreeing alias is recorded; a disagreeing one is logged and the identity kept': ['protocol:dafnyLanguageServerVersionReceived'],
    'malformed aliases are ignored, an unknown identity is not compared, and disposal stops both listeners': ['protocol:dafnyLanguageServerVersionReceived'],
    'the alias is subscribed through LanguageServers.onNotification and released on disposal': ['protocol:dafnyLanguageServerVersionReceived'],
  },
  'vscode/test/features/testing/automatic.test.cjs': {
    'scenario:testing-automatic-visibility-stop': ['setting:dafny.displayVerificationAsTests'],
  },
  'vscode/test/features/testing/exclusions-and-state-transitions.test.cjs': {
    'behavior:testing-exclusions-and-state-transitions': ['behavior:testing-exclusions-and-state-transitions'],
    'scenario:testing-visibility-toggle': ['setting:dafny.displayVerificationAsTests'],
  },
  'vscode/test/features/testing/verification-tests.test.cjs': {
    'behavior:verification-tests': ['behavior:verification-tests'],
    'behavior:verification-tests: without a language service, discovery lists and the profile verifies': ['behavior:verification-tests'],
  },
  'vscode/test/features/trace/trace-wiring.test.cjs': {
    'a refuted function gives positioned items that validate() accepts and the view shows': ['commands:dafny.showVerificationTrace', 'commands:dafny.copyVerificationTrace', 'behavior:verification-trace'],
    'a proved function gives null and shows the absent-producer notice': ['behavior:verification-trace'],
    'text edited after the report has no trace of the stale result': ['behavior:verification-trace'],
    'a producer refusal is an error, and a refused function beside a traced one is reported': ['behavior:verification-trace'],
  },
  'vscode/test/features/trace/verification-trace-errors.test.cjs': {
    'show request failure is reported through showErrorMessage and publishes nothing': ['commands:dafny.showVerificationTrace', 'behavior:verification-trace'],
    'copy request failure is reported through showErrorMessage and writes nothing': ['commands:dafny.copyVerificationTrace', 'behavior:verification-trace'],
    'clipboard failure during copy is an error and keeps a shown trace': ['behavior:verification-trace'],
    'an invalid producer response is an error, not a silent trace': ['behavior:verification-trace'],
    'absent producer stays an informational notice, never an error': ['behavior:verification-trace'],
  },
});
function text(ctx,file) {
  const value=ctx.source(file);
  assert.equal(typeof value,'string','source context must supply UTF8 text: '+file);
  return value;
}
function literalMethods(source) {
  return [...source.matchAll(/peer\.(?:onRequest|onNotification|notify)\(\s*['"]([^'"]+)['"]/g)].map(m=>m[1]);
}
function standardMethod(source,method) {
  if(literalMethods(source).includes(method))return true;
  if(!method.startsWith('textDocument/'))return false;
  // Production registers this exact finite list through a loop; inspect its AST-like literal, not a random mention.
  const loop=source.match(/for\(const method of \[([^\]]+)\]\)\s*peer\.onRequest\('textDocument\/'\+method/);
  return !!loop&&[...loop[1].matchAll(/'([^']+)'/g)].some(m=>m[1]===method.slice('textDocument/'.length));
}
// Token-level reading of production CJS. No JavaScript parser is a dependency here, so this reads only
// the forms named below and leaves every other form unrecognized. Whether a slash starts a regular
// expression is decided from the preceding tokens, not from a full grammar.
const regexAfter=new Set(['return','typeof','case','in','of','delete','void','throw','new','else','do','await','yield']);
const control=new Set(['if','for','while','switch','catch','with','function','return','await','typeof','void','delete','throw','else','do','new','in','of','case','yield','instanceof','super','import']);
function tokenize(source) {
 const tokens=[],open=[],pairs=new Map();let i=0;
 const string=quote=>{const start=++i;while(i<source.length&&source[i]!==quote){assert.notEqual(source[i],'\n','unterminated string in production source');i+=source.startsWith('\\\r\n',i)?3:source[i]==='\\'?2:1;}assert.ok(i<source.length,'unterminated string in production source');return source.slice(start,i++);};
 // Template text and its substitutions are skipped as one opaque token.
 const template=()=>{i++;while(source[i]!=='`'){assert.ok(i<source.length,'unterminated template in production source');if(source[i]==='\\')i+=2;else if(source.startsWith('${',i)){i+=2;read(true);}else i++;}i++;};
 const regex=()=>{let group=false;i++;for(;source[i]!=='/'||group;i++){assert.ok(i<source.length&&source[i]!=='\n','unterminated regular expression in production source');if(source[i]==='\\')i++;else if(source[i]==='[')group=true;else if(source[i]===']')group=false;}i++;while(/[a-z]/.test(source[i]||''))i++;};
 function startsRegex(base) {
  const last=tokens.length-1,previous=tokens[last],text=index=>tokens[index]?.value;
  if(last<base)return true;
  if(previous.type==='name')return regexAfter.has(previous.value)&&text(last-1)!=='.';
  if(previous.type!=='punctuation')return false;
  const before=pairs.get(last)-1;
  if(previous.value===')')return ['if','while','for','with'].includes(text(before))&&text(before-1)!=='.';
  // After the brace of a block or function body, not of an object literal.
  if(previous.value==='}')return before<base||[')','else','try','finally','do',';','{','}'].includes(text(before));
  return ![']','++','--'].includes(previous.value);
 }
 function read(nested) {
  const base=tokens.length;let depth=0;
  while(i<source.length) {
   const at=i,c=source[i];
   if(/\s/.test(c)){i++;continue;}
   if(source.startsWith('//',i)||i===0&&source.startsWith('#!')){while(i<source.length&&source[i]!=='\n')i++;continue;}
   if(source.startsWith('/*',i)){const end=source.indexOf('*/',i+2);assert.ok(end>0,'unterminated comment in production source');i=end+2;continue;}
   let type='punctuation',value=c;
   if(c==="'"||c==='"'){type='string';value=string(c);if(value.includes('\\'))type='opaque';}
   else if(c==='`'){type='opaque';template();}
   else if(/[\w$#\u0080-\uffff]/.test(c)){while(/[\w$#\u0080-\uffff]/.test(source[i]||''))i++;value=source.slice(at,i);type=/^\d/.test(value)?'opaque':'name';}
   else if(c==='/'&&startsRegex(base)){type='opaque';regex();}
   else {
    value=['...','=>','?.','++','--','==','!=','<=','>='].find(text=>source.startsWith(text,i))||c;i+=value.length;
    if(nested&&value==='}'&&depth===0){tokens.length=base;return;}
    if('([{'.includes(value)){depth++;open.push(tokens.length);}
    if(')]}'.includes(value)){depth--;const start=open.pop();assert.equal('([{'.indexOf(tokens[start]?.value),')]}'.indexOf(value),'unbalanced production source');pairs.set(start,tokens.length);pairs.set(tokens.length,start);}
   }
   tokens.push({type,value,at});
  }
  assert.ok(!nested,'unterminated template substitution in production source');
 }
 read(false);assert.equal(open.length,0,'unbalanced production source');
 return {tokens,pairs};
}
/** Functions, name bindings and call arguments of one production module. */
function readModule(source) {
 const {tokens,pairs}=tokenize(source),value=index=>tokens[index]?.type==='string'||tokens[index]?.type==='opaque'?undefined:tokens[index]?.value;
 const name=index=>tokens[index]?.type==='name',closes=index=>pairs.get(index),bindings=[],functions=[];
 function items(start) {
  const result=[],end=closes(start);let from=start+1;
  for(let i=from;i<end;i++){if('([{'.includes(value(i)??' '))i=closes(i);else if(value(i)===','){result.push([from,i]);from=i+1;}}
  if(from<end)result.push([from,end]);
  return result;
 }
 const block=index=>{let depth=[0,tokens.length];for(const [from,to] of pairs)if(from<index&&index<to&&value(from)==='{'&&from>=depth[0])depth=[from,to];return depth;};
 function addFunction(start,parameters,bodyStart,label) {
  let bodyEnd;
  if(value(bodyStart)==='{')bodyEnd=closes(bodyStart);
  else for(bodyEnd=bodyStart;bodyEnd<tokens.length&&![';',',',')',']','}'].includes(value(bodyEnd));bodyEnd++)if('([{'.includes(value(bodyEnd)??' '))bodyEnd=closes(bodyEnd);
  const fn={name:label,start,bodyStart,bodyEnd};functions.push(fn);
  parameters.forEach(([from,to],index)=>{
   if(name(from)&&(to===from+1||value(from+1)==='='))bindings.push({name:value(from),from:start,to:bodyEnd,parameter:index,fn});
   else for(let i=from;i<to;i++)if(name(i))bindings.push({name:value(i),from:start,to:bodyEnd});
  });
  return fn;
 }
 for(let i=0;i<tokens.length;i++) {
  if(value(i)==='function'&&value(i-1)!=='.') {
   const at=name(i+1)?i+2:i+1;if(value(at)!=='(')continue;
   const fn=addFunction(at,items(at),closes(at)+1,at===i+2?value(i+1):null);
   if(fn.name){const [from,to]=block(i);bindings.push({name:fn.name,from,to,fn,constant:true,callable:fn});}
  } else if(value(i)==='=>') {
   const single=name(i-1),start=single?i-1:closes(i-1);
   const before=value(start-1)==='async'?start-1:start;
   addFunction(start,single?[[i-1,i]]:items(start),i+1,value(before-1)==='='&&value(before-3)==='const'?value(before-2):null);
  } else if(name(i)&&!control.has(value(i))&&value(i+1)==='('&&value(closes(i+1)+1)==='{'&&value(i-1)!=='function') {
   addFunction(i+1,items(i+1),closes(i+1)+1,null);
  }
 }
 for(let i=0;i<tokens.length;i++) {
  if(value(i)==='catch'&&value(i-1)==='}'&&value(i+1)==='(')for(let j=i+2;j<closes(i+1);j++)if(name(j))bindings.push({name:value(j),from:i+1,to:closes(closes(i+1)+1)});
  if(!['const','let','var','class'].includes(value(i))||value(i-1)==='.')continue;
  const [from,to]=block(i);
  for(let at=i+1;;) {
   if('[{'.includes(value(at)??' ')){for(let j=at;j<closes(at);j++)if(name(j))bindings.push({name:value(j),from,to});at=closes(at);}
   else if(name(at))bindings.push({name:value(at),from,to,constant:value(i)==='const',initializer:value(at+1)==='='?at+2:null});
   for(at++;at<tokens.length&&![',',';',')','}'].includes(value(at));at++)if('([{'.includes(value(at)??' '))at=closes(at);
   if(value(at)!==','||!(name(at+1)||'[{'.includes(value(at+1)??' ')))break;at++;
  }
 }
 // The innermost binding of a name at a use; two in one scope are ambiguous and bind nothing.
 function bind(index) {
  const binding=scoped(index);
  if(binding?.parameter===undefined)return binding;
  binding.assigned??=tokens.some((token,at)=>at>=binding.fn.bodyStart&&at<binding.to&&value(at)===binding.name&&value(at-1)!=='.'&&scoped(at)===binding&&
   /^\s*(?:=(?![=>])|(?:\|\||&&|\?\?|\+)=)/.test(source.slice(token.at+token.value.length)));
  return binding.assigned?null:binding;
 }
 function scoped(index) {
  const found=bindings.filter(binding=>binding.name===value(index)&&binding.from<=index&&index<binding.to).sort((a,b)=>(a.to-a.from)-(b.to-b.from));
  return found.length&&(found.length===1||found[1].to-found[1].from>found[0].to-found[0].from)?found[0]:null;
 }
 function callable(index) {
  const binding=bind(index);if(!binding?.constant)return null;
  if(binding.callable)return binding.callable;
  const start=binding.initializer===null?-1:value(binding.initializer)==='async'?binding.initializer+1:binding.initializer;
  return functions.find(fn=>fn.start===start||value(start)==='function'&&(fn.start===start+1||fn.start===start+2))||null;
 }
 const ends=index=>[',',';','}',')'].includes(value(index));
 /** A string literal, or a const string, or a property of a const Object.freeze({...}) of strings. */
 function literal([from,to]) {
  if(to===from+1&&tokens[from].type==='string')return tokens[from].value;
  if(!name(from))return null;
  const binding=bind(from),init=binding?.constant?binding.initializer:null;if(init===null||init===undefined)return null;
  if(to===from+1)return tokens[init]?.type==='string'&&ends(init+1)?tokens[init].value:null;
  if(to!==from+3||value(from+1)!=='.'||!name(from+2))return null;
  if(value(init)!=='Object'||value(init+1)!=='.'||value(init+2)!=='freeze'||value(init+3)!=='('||value(init+4)!=='{'||closes(init+3)!==closes(init+4)+1)return null;
  const fields=items(init+4);if(fields.some(([start])=>value(start)==='...'||value(start)==='['))return null;
  const matches=fields.filter(([start])=>tokens[start].value===value(from+2));
  if(matches.length!==1)return null;
  const [start,end]=matches[0];return end===start+3&&value(start+1)===':'&&tokens[start+2].type==='string'?tokens[start+2].value:null;
 }
 const line=index=>source.slice(0,tokens[index].at).split('\n').length;
 const text=([from,to])=>source.slice(tokens[from].at,tokens[to].at).trim();
 return {tokens,value,name,closes,items,bind,functions,callable,literal,line,text};
}
const wireCalls=Object.freeze({onRequest:'registers-request',onNotification:'registers-notification',notify:'emits-notification'});
/**
 * Wire methods passed as the method argument of peer/server onRequest, onNotification or notify calls.
 * Core files call `this.peer`, or a `peer` that is a const RpcPeer. In a feature file the receiver must be the first parameter of its
 * exported register, directly or handed on to a function of the file. The method argument may be read
 * through a const (see literal) or through a function of the file that hands its parameter on as the method.
 * Static: it does not establish that a call is reached, its payload or its order.
 */
function wireMethodCalls(source,file,{feature=false}={}) {
 const module=readModule(source),{tokens,value,name,closes,items,bind,callable,literal}=module,found=[];
 const exported=()=>{
  const at=tokens.flatMap((_,i)=>value(i)==='module'&&value(i+1)==='.'&&value(i+2)==='exports'&&value(i+3)==='='?[i+4]:[]);
  return at.length===1&&value(at[0])==='{'&&items(at[0]).some(([from,to])=>value(from)==='register'&&to===from+1);
 };
 if(feature&&!exported())return found;
 const calls=[];for(let i=0;i<tokens.length;i++)if(name(i)&&value(i+1)==='('&&!['.','?.','function'].includes(value(i-1))){const fn=callable(i);if(fn){const spread=items(i+1).findIndex(([from])=>value(from)==='...');calls.push({fn,arguments:spread<0?items(i+1):items(i+1).slice(0,spread)});}}
 function isServer(index,seen=new Set()) {
  if(!feature) {
   if(value(index)!=='peer')return false;
   if(['.','?.'].includes(value(index-1)))return value(index-2)==='this';
   const init=bind(index)?.initializer;return !!init&&bind(index).constant&&value(init)==='new'&&value(init+1)==='RpcPeer';
  }
  if(!name(index)||['.','?.'].includes(value(index-1)))return false;
  const binding=bind(index);if(!binding||binding.parameter===undefined||seen.has(binding))return false;
  if(binding.fn.name==='register'&&binding.parameter===0&&module.bind(binding.fn.start-1)?.from===0)return true;
  seen.add(binding);
  return calls.some(call=>call.fn===binding.fn&&call.arguments[binding.parameter]?.[1]===call.arguments[binding.parameter]?.[0]+1&&isServer(call.arguments[binding.parameter][0],seen));
 }
 function resolve(argument,record,seen=[]) {
  const method=literal(argument);
  if(method!==null){found.push({...record,method,file,line:module.line(argument[0]),argument:module.text(argument),via:seen.map(binding=>binding.fn.name)});return;}
  if(argument[1]!==argument[0]+1||!name(argument[0]))return;
  const binding=bind(argument[0]);if(!binding||binding.parameter===undefined||seen.includes(binding))return;
  for(const call of calls)if(call.fn===binding.fn&&call.arguments[binding.parameter])resolve(call.arguments[binding.parameter],record,[...seen,binding]);
 }
 for(let i=0;i<tokens.length;i++) {
  if(value(i+1)!=='.'||!name(i+2)||!Object.hasOwn(wireCalls,value(i+2))||value(i+3)!=='('||!isServer(i))continue;
  const args=items(i+3);if(!args.length||value(i+2)!=='notify'&&args.length<2)continue;
  resolve(args[0],{kind:wireCalls[value(i+2)],call:value(i)+'.'+value(i+2)});
 }
 return found;
}
const featureFile=file=>/^vscode\/src\/server-features\/[^/]+\.cjs$/.test(file)&&!file.endsWith('/index.cjs');
/** Core server calls, plus those of every feature file while the server installs the feature registry. */
function protocolCalls(files) {
 const core='vscode/src/lsp-server.cjs',{value,tokens}=readModule(files[core]);
 const registryInstalled=tokens.some((token,i)=>token.type==='string'&&token.value==='./server-features/index.cjs'&&value(i-1)==='('&&value(i-2)==='require'&&value(i+1)===')'&&value(i+2)==='.'&&value(i+3)==='register'&&value(i+4)==='('&&value(i+5)==='peer');
 return {registryInstalled,calls:[...wireMethodCalls(files[core],core),
  ...(registryInstalled?Object.keys(files).filter(featureFile).sort().flatMap(file=>wireMethodCalls(files[file],file,{feature:true})):[])]};
}
/**
 * The production require('./trace-presentation.cjs').install(...) calls and whether each passes a request
 * adapter: a function of the file, or an inline one, that calls something and has a result other than null or
 * undefined. A function that only logs and returns null, a spread options object and any unread expression are
 * not adapters. Static: it does not establish that the adapter returns trace data.
 */
function traceInstall(source) {
 const {tokens,value,name,closes,items,callable,functions,line,text}=readModule(source),installs=[];
 for(let i=0;i<tokens.length;i++) {
  if(value(i)!=='require'||value(i-1)==='.'||value(i+1)!=='('||tokens[i+2]?.type!=='string'||tokens[i+2].value!=='./trace-presentation.cjs'||value(i+3)!==')'||value(i+4)!=='.'||value(i+5)!=='install'||value(i+6)!=='(')continue;
  const options=items(i+6)[2],fields=options&&value(options[0])==='{'&&closes(options[0])===options[1]-1?items(options[0]):[];
  const requests=fields.filter(([from])=>tokens[from].value==='request');
  let argument=null,fn=null;
  if(requests.length===1&&!fields.some(([from])=>value(from)==='...'||value(from)==='[')) {
   const [from,to]=requests[0];argument=to===from+1?[from,to]:value(from+1)===':'?[from+2,to]:null;
   if(argument)fn=inline(argument)||(argument[1]===argument[0]+1&&name(argument[0])?callable(argument[0]):null);
  }
  const calls=!!fn&&produces(fn);
  installs.push({line:line(i),request:argument&&text(argument),adapter:calls});
 }
 function produces({bodyStart,bodyEnd}) {
  const inner=functions.filter(fn=>fn.bodyStart>bodyStart&&fn.bodyEnd<=bodyEnd),definitions=new Set(functions.map(fn=>fn.start));
  let call=false,result=value(bodyStart)!=='{'&&!empty(bodyStart);
  for(let at=bodyStart;at<bodyEnd;at++) {
   if(name(at)&&!control.has(value(at))&&value(at+1)==='('&&!definitions.has(at+1))call=true;
   if(value(at)==='return'&&value(at-1)!=='.'&&!inner.some(fn=>fn.bodyStart<=at&&at<fn.bodyEnd)&&!empty(at+1))result=true;
  }
  return call&&result;
 }
 function empty(at){return [';','}','void'].includes(value(at))||['null','undefined'].includes(value(at))&&[';','}',',',')'].includes(value(at+1));}
 function inline([from,to]) {
  const at=value(from)==='async'?from+1:from;
  if(value(at)==='function'){const start=name(at+1)?at+2:at+1;return {bodyStart:closes(start)+1,bodyEnd:to};}
  const arrow=name(at)?at+1:value(at)==='('?closes(at)+1:-1;
  return value(arrow)==='=>'?{bodyStart:arrow+1,bodyEnd:to}:null;
 }
 return {file:'vscode/src/extension.cjs',installs,requestAdapter:installs.length>0&&installs.every(install=>install.adapter)};
}
const traceUnmet='Production positioned-trace request adapter defaults to null; injected consumer observations do not establish native trace data.';
function normalized(value) {
 if(value==='true')return true;if(value==='false')return false;
 if(typeof value==='string'&&/^\d+$/.test(value))return Number(value);
 return value;
}
async function probe(spec,row,ctx) {
 assert.equal(row.id,spec.id,'capability identity changed');
 assert.equal(row.kind,spec.kind,'capability kind changed');
 assert.deepEqual(row.detail,spec.detail,'capability frozen detail changed');
 assert.ok(ctx.constituents instanceof Map,'actual constituent results are required');
 const manifest=ctx.manifest, evidence=[], unmet=[], absent=[];
 if(ctx.registrations!==undefined)evidence.push({observation:'injected-controller-registrations',value:ctx.registrations});
 const properties=manifest.contributes?.configuration?.properties||{};
 const sources=Object.fromEntries(spec.files.filter(f=>f!=='vscode/package.json').map(file=>[file,text(ctx,file)]));
 const server=sources['vscode/src/lsp-server.cjs'];
 const sourceFiles=ctx.sourceFiles;
 assert.ok(Array.isArray(sourceFiles)&&sourceFiles.length&&sourceFiles.every(file=>typeof file==='string'&&file.startsWith('vscode/src/')&&file.endsWith('.cjs')),'complete current production source snapshot is required');
 assert.equal(new Set(sourceFiles).size,sourceFiles.length,'duplicate production source snapshot files');
 const allSources=Object.fromEntries(sourceFiles.map(file=>[file,sources[file]??text(ctx,file)]));
 const joined=Object.values(allSources).join('\n');
 evidence.push({observation:'current-source-read',files:spec.files,utf8Bytes:Object.fromEntries(Object.entries(sources).map(([file,value])=>[file,Buffer.byteLength(value)]))});
 const constituents=[...ctx.constituents.values()].filter(result=>result.feature===row.id&&result.id!==row.id);
 evidence.push({observation:'constituent-results',rows:constituents.map(result=>({id:result.id,status:result.status,mode:result.mode,unmet:result.unmet||[]}))});
 if(!constituents.length)unmet.push('No mechanical/scenario observation is mapped to this capability.');
 for(const c of constituents)if(c.status==='fail'||c.status==='missing')unmet.push('Constituent '+c.id+' is '+c.status+'.');
 const assertions=[...(spec.assertions||[]),...(featureBindings.get(spec.id)||[])];
 for(const assertion of assertions) {
   const observed=ctx.requireAssertion(assertion.file,assertion.name);
   assert.ok(observed&&['pass','fail','skip','missing'].includes(observed.status),'invalid named assertion observation');
   evidence.push({observation:'named-assertion',...observed,file:assertion.file,name:assertion.name});
   if(observed.status!=='pass')unmet.push('Required exact assertion '+assertion.file+' :: '+assertion.name+' is '+observed.status+'.');
 }
 if(spec.setting) {
   const key='solidityLean.'+spec.setting,value=properties[key];
   evidence.push({observation:'setting-interface',key,present:!!value,value:value||null,reference:row.detail});
   if(!value)absent.push('No contributed '+key+' setting implements this interface.');
   else {
     const actual=normalized(value.default),expected=normalized(row.detail.default);
     const expectedMs=row.id==='setting:dafny.verificationTimeLimit'&&typeof expected==='number'?expected*1000:expected;
     if(expectedMs!==undefined&&JSON.stringify(actual)!==JSON.stringify(expectedMs))unmet.push('Observed default '+JSON.stringify(actual)+' differs from reference '+JSON.stringify(expectedMs)+(row.id==='setting:dafny.verificationTimeLimit'?' milliseconds.':'.'));
     if(row.detail.enum&&JSON.stringify(value.enum)!==JSON.stringify(row.detail.enum))unmet.push('Observed setting alternatives differ from the frozen reference alternatives.');
     if(row.id==='setting:dafny.verificationVirtualCores')unmet.push('Observed local worker maximum '+value.maximum+' schedules functions/files rather than Dafny assertion-batch solver cores.');
   }
 }
 if(spec.command) {
   const commands=manifest.contributes?.commands||[],bindings=manifest.contributes?.keybindings||[];
   const contribution=commands.find(c=>c.command===spec.command),binding=bindings.find(b=>b.command===spec.command);
   evidence.push({observation:'command-interface',command:spec.command,contribution:contribution||null,binding:binding||null});
   if(!contribution)absent.push('Mapped command '+spec.command+' is not contributed.');
   if(row.kind==='keybindings'&&!binding)absent.push('Mapped keybinding '+spec.command+' is not contributed.');
   if(binding&&row.detail.when!==binding.when)unmet.push('Current keybinding scope differs: '+binding.when+'.');
   if(contribution&&/Compiler Artifact|Concrete Typed-Model/.test(contribution.title))unmet.push('Current command title explicitly identifies compiler artifacts/concrete typed-model execution, not Dafny binary/proof/runtime equivalence.');
 }
 if(row.kind==='custom-protocol') {
   const method=row.id.slice('protocol:'.length),{registryInstalled,calls}=protocolCalls({...allSources,'vscode/src/lsp-server.cjs':server});
   const matches=calls.filter(call=>call.method===method),registered=matches.length>0;
   evidence.push({observation:'exact-wire-method',method,registered,matches,registryInstalled,observedMethods:[...new Set(calls.map(call=>call.method))].sort(),scope:'static registration and emit calls; whether a call is reached, its payload and its order are not observed'});
   if(!registered)absent.push('Exact frozen Dafny wire method '+method+' is not registered/emitted by the current local server.');
 }
 if(spec.method) {
   const registered=standardMethod(server,spec.method);
   evidence.push({observation:'mapped-handler',method:spec.method,registered});
   if(!registered)absent.push('Mapped handler '+spec.method+' is not registered in the current production server.');
 }
 if(spec.absence) {
   const key=spec.absence.manifest&&'solidityLean.'+spec.absence.manifest;
   const matches=spec.absence.tokens.filter(token=>joined.includes(token));
   const setting=key?Object.hasOwn(properties,key):false;
   evidence.push({observation:'specific-provider-interface-search',files:sourceFiles,tokens:spec.absence.tokens,matches,setting:key||null,settingPresent:setting});
   if(!matches.length&&!setting) {
     if(key) absent.push('The specific required configurable interface '+key+' is absent; the complete source snapshot also has none of its required provider markers.');
     else unmet.push('No queried producer markers were found in the complete source snapshot ('+spec.absence.tokens.join(', ')+'); this search alone is not proof of implementation absence.');
   }
   else unmet.push('Related interface markers were observed, but their presence does not establish full native capability behavior.');
 }
 if(/VerificationTrace|verification-trace|colorVerificationTrace/.test(row.id)) {
   const install=traceInstall(sources['vscode/src/extension.cjs']??text(ctx,'vscode/src/extension.cjs'));
   evidence.push({observation:'positioned-trace-production-boundary',...install});
   if(!install.requestAdapter)unmet.push(traceUnmet);
 }
 if(row.kind==='submenus'||row.kind==='menus') {
   const actual=row.kind==='submenus'?manifest.contributes?.submenus:manifest.contributes?.menus;
   evidence.push({observation:'menu-contributions',value:actual||null});
   if(!actual)absent.push('Mapped menu contribution is absent.');
   else unmet.push('Mapped menu contribution has actual Solidity branding/trusted-file scope; paired native visual/action correspondence is not observed.');
 }
 if(row.kind==='languages'||row.kind==='grammars') {
   const contribution=manifest.contributes?.[row.kind]||[];
   evidence.push({observation:'language-contributions',value:contribution});
   if(!contribution.some(value=>value.id==='solidity'||value.language==='solidity'))absent.push('Mapped Solidity '+row.kind+' contribution is absent.');
 }
 const native=ctx.nativePrerequisites;
 evidence.push({observation:'native-prerequisites',...native});
 if(native?.pairedSession!==true)unmet.push('No current paired native VSCode/Dafny session establishes all applicable defaults, rendered appearance and lifecycle for this row.');
 if(native?.independentJudgments!==true)unmet.push('Both original independent full-row parity judgments are unavailable.');
 // This offline observer never grants native admission merely because executable paths exist.
 unmet.push('Original full native parity admission is not produced by this offline capability probe.');
 const mode=ctx.registrations!==undefined||assertions.length||constituents.some(c=>c.mode==='injected')?'injected':constituents.some(c=>c.mode==='native')?'native':'offline';
 return {status:absent.length?'missing':'fail',mode,reason:absent.length?absent.join(' '):'Current observations leave full capability parity unmet: '+unmet.join(' '),evidence,unmet:[...absent,...unmet],observationComplete:true};
}
for(const spec of specs)spec.probe=(row,ctx)=>probe(spec,row,ctx);
module.exports={specs,featureBindings,probe,standardMethod,literalMethods,wireMethodCalls,protocolCalls,traceInstall,traceUnmet};
