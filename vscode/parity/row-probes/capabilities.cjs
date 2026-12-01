'use strict';
// Executable capability observations. Expected rows are fixtures, not prior verdicts.
const assert = require('node:assert/strict');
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
 for(const assertion of spec.assertions||[]) {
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
   const method=row.id.slice('protocol:'.length),registered=literalMethods(server).includes(method);
   evidence.push({observation:'exact-wire-method',method,registered,observedMethods:literalMethods(server)});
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
   const traceFile='vscode/src/trace-presentation.cjs';
   const trace=sources[traceFile]??text(ctx,traceFile);
   const nullDefault=/function install\([^\n]*request=null/.test(trace);
   evidence.push({observation:'positioned-trace-production-boundary',file:traceFile,nullDefault});
   if(nullDefault)unmet.push('Production positioned-trace request adapter defaults to null; injected consumer observations do not establish native trace data.');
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
 const mode=ctx.registrations!==undefined||(spec.assertions||[]).length||constituents.some(c=>c.mode==='injected')?'injected':constituents.some(c=>c.mode==='native')?'native':'offline';
 return {status:absent.length?'missing':'fail',mode,reason:absent.length?absent.join(' '):'Current observations leave full capability parity unmet: '+unmet.join(' '),evidence,unmet:[...absent,...unmet],observationComplete:true};
}
for(const spec of specs)spec.probe=(row,ctx)=>probe(spec,row,ctx);
module.exports={specs,probe,standardMethod,literalMethods};
