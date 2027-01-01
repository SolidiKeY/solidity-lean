'use strict';
// Exact mechanical contribution observations. Reference expected values are immutable fixtures.
// Candidate selectors locate the port analogue; comparisons never normalize original values.
// A successful bounded observation does not supply paired native evidence or independent judgments.
const assert = require('node:assert/strict');
const {createHash} = require('node:crypto');
const {bindFeatures} = require('./feature-bindings.cjs');
const freeze = value => { if (value && typeof value === 'object') { Object.values(value).forEach(freeze); Object.freeze(value); } return value; };
const specs = freeze([
  {
    "id": "contribution:submenus/0",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "submenus/0",
      "value": {
        "id": "dafny.context",
        "label": "Dafny"
      }
    }
  },
  {
    "id": "contribution:menus/editor/context/0",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "menus/editor/context/0",
      "value": {
        "when": "editorTextFocus && editorLangId == dafny",
        "submenu": "dafny.context",
        "group": "7_Dafny@5"
      }
    }
  },
  {
    "id": "contribution:menus/dafny.context/0",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "menus/dafny.context/0",
      "value": {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.build",
        "group": "7_Dafny@5"
      }
    }
  },
  {
    "id": "contribution:menus/dafny.context/1",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "menus/dafny.context/1",
      "value": {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.buildCustomArgs",
        "group": "7_Dafny@6"
      }
    }
  },
  {
    "id": "contribution:menus/dafny.context/2",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "menus/dafny.context/2",
      "value": {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.run",
        "group": "7_Dafny@7"
      }
    }
  },
  {
    "id": "contribution:menus/dafny.context/3",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "menus/dafny.context/3",
      "value": {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.test",
        "group": "7_Dafny@8"
      }
    }
  },
  {
    "id": "contribution:menus/dafny.context/4",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "menus/dafny.context/4",
      "value": {
        "when": "editorTextFocus && editorLangId == dafny && dafny.verificationTraceMenu.CanShowVerificationTrace",
        "command": "dafny.showVerificationTrace",
        "group": "7_Dafny@1"
      }
    }
  },
  {
    "id": "contribution:menus/dafny.context/5",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "menus/dafny.context/5",
      "value": {
        "when": "editorTextFocus && editorLangId == dafny && !dafny.verificationTraceMenu.CanShowVerificationTrace",
        "command": "dafny.hideVerificationTrace",
        "group": "7_Dafny@2"
      }
    }
  },
  {
    "id": "contribution:menus/dafny.context/6",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "menus/dafny.context/6",
      "value": {
        "when": "editorTextFocus && editorLangId == dafny",
        "command": "dafny.copyVerificationTrace",
        "group": "7_Dafny@2"
      }
    }
  },
  {
    "id": "contribution:keybindings/0",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "keybindings/0",
      "value": {
        "command": "dafny.build",
        "key": "ctrl+shift+b",
        "mac": "⇧⌘B",
        "when": "editorTextFocus && editorLangId == dafny"
      }
    }
  },
  {
    "id": "contribution:keybindings/1",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "keybindings/1",
      "value": {
        "command": "dafny.run",
        "key": "f5",
        "mac": "f5",
        "when": "editorTextFocus && editorLangId == dafny"
      }
    }
  },
  {
    "id": "contribution:keybindings/2",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "keybindings/2",
      "value": {
        "command": "dafny.test",
        "key": "shift+f5",
        "mac": "⇧f5",
        "when": "editorTextFocus && editorLangId == dafny"
      }
    }
  },
  {
    "id": "contribution:keybindings/3",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "keybindings/3",
      "value": {
        "command": "dafny.buildCustomArgs",
        "key": "f6",
        "mac": "f6",
        "when": "editorTextFocus && editorLangId == dafny"
      }
    }
  },
  {
    "id": "contribution:keybindings/4",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "keybindings/4",
      "value": {
        "command": "dafny.showVerificationTrace",
        "key": "f7",
        "when": "editorTextFocus && editorLangId == dafny"
      }
    }
  },
  {
    "id": "contribution:keybindings/5",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "keybindings/5",
      "value": {
        "command": "dafny.hideVerificationTrace",
        "key": "f8",
        "when": "editorTextFocus && editorLangId == dafny"
      }
    }
  },
  {
    "id": "contribution:languages/0",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "languages/0",
      "value": {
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
      }
    }
  },
  {
    "id": "contribution:grammars/0",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "grammars/0",
      "value": {
        "language": "dafny",
        "scopeName": "text.dfy.dafny",
        "path": "./syntaxes/Dafny.tmLanguage"
      }
    }
  },
  {
    "id": "contribution:configuration/0",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0",
      "value": {
        "type": "object",
        "title": "Dafny extension configuration",
        "properties": {
          "dafny.automaticVerification": {
            "type": "string",
            "default": "onchange",
            "enum": [
              "never",
              "onchange",
              "onsave"
            ],
            "description": "When Dafny should run verification automatically (requires restart). Notes:\n* If set on 'never', it is always possible to trigger verification of individual declarations manually using the test interface of VSCode if the option 'Display Verification As Tests' is checked\n* In any case but especially if using 'onchange', with versions of Dafny published after June 11, 2023, you can use the `{:only}` attribute on assertions and declarations to restrict verification temporarily"
          },
          "dafny.verificationTimeLimit": {
            "type": "number",
            "default": "20",
            "description": "Maximum number of time in seconds to verify a document, 0=infinite (requires restart)"
          },
          "dafny.verificationVirtualCores": {
            "type": "number",
            "default": "0",
            "description": "Maximum number of virtual cores that may be used for verification, 0=auto (requires restart)"
          },
          "dafny.verificationCachingPolicy": {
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
          "dafny.markGhostStatements": {
            "type": "boolean",
            "default": "true",
            "description": "Mark ghost statements in the code (requires restart and Dafny 3.4.0+)"
          },
          "dafny.displayGutterStatus": {
            "type": "boolean",
            "default": "true",
            "description": "Display verification status in the gutter (requires restart and Dafny 3.7.0+)"
          },
          "dafny.displayVerificationAsTests": {
            "type": "boolean",
            "default": "true",
            "description": "Display verification status both in the test panel, and as actionable buttons next to top-level symbols in the editor (requires restart and Dafny 3.8.1+)"
          },
          "dafny.dafnyPlugins": {
            "type": "array",
            "items": {
              "type": "string"
            },
            "default": [],
            "description": "(Deprecated, use repeated --plugin:<path> in Language Server Launch Args) Absolute paths to assemblies to be used as plugins (requires restart and Dafny 3.4.0+).\nExample 1: /user/home/dafnyplugin.dll\nExample 2: /user/home/dafnyplugin.dll,oneArgument\nExample 3: /user/home/dafnyplugin.dll,\"argument with space and \\\" escaped quote\" secondArgument"
          },
          "dafny.dafnyServerArguments": {
            "type": "array",
            "items": {
              "type": "string"
            },
            "default": [],
            "description": "Optional array of strings to use an options when starting 'dafny server', the language server that powers this extension. Only works if the Dafny version is 3.10 or greater. Available options can be seen using 'dafny server --help'. Note that for project specific options, it is better to configure them in a Dafny project file, which the Dafny extension then automatically finds and uses."
          },
          "dafny.cliPath": {
            "type": "string",
            "default": null,
            "description": "Path to Dafny.exe, Dafny.dll or a Dafny executable. Only used when 'custom' is the chosen Dafny version. The Dafny version must be 3.10 or greater."
          },
          "dafny.compilerOutputDir": {
            "type": "string",
            "default": "bin",
            "description": "Absolute or relative path to the compilation output directory."
          },
          "dafny.dafnyRunArguments": {
            "type": "array",
            "items": {
              "type": "string"
            },
            "default": [],
            "description": "Optional array of strings to pass as options when invoking `dafny run` and `dafny build`. Available options can be seen using 'dafny run --help'"
          },
          "dafny.version": {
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
          "dafny.dotnetExecutablePath": {
            "type": "string",
            "description": "The absolute path of the dotnet binary. Only necessary if dotnet is not in system PATH (you'll get an error if that's the case)."
          },
          "dafny.colorVerificationTrace": {
            "type": "object",
            "default": {
              "backgroundColor": null,
              "fontColor": null
            },
            "description": "Customize the color (HEX) of failing contexts. There are two default colors: for dark theme (#0d47a1, #e3f2fd) and light theme (#bbdefb, #102027). This color setting will override both defaults."
          },
          "dafny.terminalCommandPrefix": {
            "type": "string",
            "default": null,
            "description": "The prefix to use when executing a command in the VS Code terminal. Defaults to & on windows."
          }
        }
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.automaticVerification",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.automaticVerification",
      "value": {
        "type": "string",
        "default": "onchange",
        "enum": [
          "never",
          "onchange",
          "onsave"
        ],
        "description": "When Dafny should run verification automatically (requires restart). Notes:\n* If set on 'never', it is always possible to trigger verification of individual declarations manually using the test interface of VSCode if the option 'Display Verification As Tests' is checked\n* In any case but especially if using 'onchange', with versions of Dafny published after June 11, 2023, you can use the `{:only}` attribute on assertions and declarations to restrict verification temporarily"
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.verificationTimeLimit",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.verificationTimeLimit",
      "value": {
        "type": "number",
        "default": "20",
        "description": "Maximum number of time in seconds to verify a document, 0=infinite (requires restart)"
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.verificationVirtualCores",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.verificationVirtualCores",
      "value": {
        "type": "number",
        "default": "0",
        "description": "Maximum number of virtual cores that may be used for verification, 0=auto (requires restart)"
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.verificationCachingPolicy",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.verificationCachingPolicy",
      "value": {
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
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.markGhostStatements",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.markGhostStatements",
      "value": {
        "type": "boolean",
        "default": "true",
        "description": "Mark ghost statements in the code (requires restart and Dafny 3.4.0+)"
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.displayGutterStatus",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.displayGutterStatus",
      "value": {
        "type": "boolean",
        "default": "true",
        "description": "Display verification status in the gutter (requires restart and Dafny 3.7.0+)"
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.displayVerificationAsTests",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.displayVerificationAsTests",
      "value": {
        "type": "boolean",
        "default": "true",
        "description": "Display verification status both in the test panel, and as actionable buttons next to top-level symbols in the editor (requires restart and Dafny 3.8.1+)"
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.dafnyPlugins",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.dafnyPlugins",
      "value": {
        "type": "array",
        "items": {
          "type": "string"
        },
        "default": [],
        "description": "(Deprecated, use repeated --plugin:<path> in Language Server Launch Args) Absolute paths to assemblies to be used as plugins (requires restart and Dafny 3.4.0+).\nExample 1: /user/home/dafnyplugin.dll\nExample 2: /user/home/dafnyplugin.dll,oneArgument\nExample 3: /user/home/dafnyplugin.dll,\"argument with space and \\\" escaped quote\" secondArgument"
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.dafnyServerArguments",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.dafnyServerArguments",
      "value": {
        "type": "array",
        "items": {
          "type": "string"
        },
        "default": [],
        "description": "Optional array of strings to use an options when starting 'dafny server', the language server that powers this extension. Only works if the Dafny version is 3.10 or greater. Available options can be seen using 'dafny server --help'. Note that for project specific options, it is better to configure them in a Dafny project file, which the Dafny extension then automatically finds and uses."
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.cliPath",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.cliPath",
      "value": {
        "type": "string",
        "default": null,
        "description": "Path to Dafny.exe, Dafny.dll or a Dafny executable. Only used when 'custom' is the chosen Dafny version. The Dafny version must be 3.10 or greater."
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.compilerOutputDir",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.compilerOutputDir",
      "value": {
        "type": "string",
        "default": "bin",
        "description": "Absolute or relative path to the compilation output directory."
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.dafnyRunArguments",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.dafnyRunArguments",
      "value": {
        "type": "array",
        "items": {
          "type": "string"
        },
        "default": [],
        "description": "Optional array of strings to pass as options when invoking `dafny run` and `dafny build`. Available options can be seen using 'dafny run --help'"
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.version",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.version",
      "value": {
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
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.dotnetExecutablePath",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.dotnetExecutablePath",
      "value": {
        "type": "string",
        "description": "The absolute path of the dotnet binary. Only necessary if dotnet is not in system PATH (you'll get an error if that's the case)."
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.colorVerificationTrace",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.colorVerificationTrace",
      "value": {
        "type": "object",
        "default": {
          "backgroundColor": null,
          "fontColor": null
        },
        "description": "Customize the color (HEX) of failing contexts. There are two default colors: for dark theme (#0d47a1, #e3f2fd) and light theme (#bbdefb, #102027). This color setting will override both defaults."
      }
    }
  },
  {
    "id": "contribution:configuration/0/properties/dafny.terminalCommandPrefix",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "configuration/0/properties/dafny.terminalCommandPrefix",
      "value": {
        "type": "string",
        "default": null,
        "description": "The prefix to use when executing a command in the VS Code terminal. Defaults to & on windows."
      }
    }
  },
  {
    "id": "contribution:commands/0",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "commands/0",
      "value": {
        "command": "dafny.build",
        "title": "Dafny: Build"
      }
    }
  },
  {
    "id": "contribution:commands/1",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "commands/1",
      "value": {
        "command": "dafny.buildCustomArgs",
        "title": "Dafny: Build with Custom Arguments"
      }
    }
  },
  {
    "id": "contribution:commands/2",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "commands/2",
      "value": {
        "command": "dafny.test",
        "title": "Dafny: Test"
      }
    }
  },
  {
    "id": "contribution:commands/3",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "commands/3",
      "value": {
        "command": "dafny.run",
        "title": "Dafny: Run"
      }
    }
  },
  {
    "id": "contribution:commands/4",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "commands/4",
      "value": {
        "command": "dafny.showVerificationTrace",
        "title": "Dafny: Show verification trace (experimental)"
      }
    }
  },
  {
    "id": "contribution:commands/5",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "commands/5",
      "value": {
        "command": "dafny.hideVerificationTrace",
        "title": "Dafny: Hide verification trace (experimental)"
      }
    }
  },
  {
    "id": "contribution:commands/6",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "commands/6",
      "value": {
        "command": "dafny.copyVerificationTrace",
        "title": "Dafny: Copy verification trace as Dafny (experimental)"
      }
    }
  },
  {
    "id": "contribution:commands/7",
    "kind": "mechanical-contribution",
    "detail": {
      "pointer": "commands/7",
      "value": {
        "command": "dafny.restartServer",
        "title": "Dafny: Restart server"
      }
    }
  }
]);
const contracts = freeze({
  "contribution:submenus/0": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/submenus",
      "field": "id",
      "value": "solidityLean.context"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Actual native submenu label/ordering/focus/theme/accessibility and trust lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Mapping locates port analogue only. Exact id/label remain different; no normalization is permitted in equality assertion."
  },
  "contribution:menus/editor/context/0": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/menus/editor~1context",
      "field": "submenu",
      "value": "solidityLean.context"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Native context invocation/focus, trust/file/untitled transitions and order/group equality",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate adds trusted file conditions and changes submenu/group IDs."
  },
  "contribution:menus/dafny.context/0": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/menus/solidityLean.context",
      "field": "command",
      "value": "solidityLean.build"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Actual native paired menu ordering/grouping/visibility/enabled state and dispatch",
      "Trust loss/restoration, untitled and platform lifecycle",
      "Real backend action/trace data outcome",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate command namespace, when clause and group differ; trace copy visibility requires data instead of upstream always-copy."
  },
  "contribution:menus/dafny.context/1": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/menus/solidityLean.context",
      "field": "command",
      "value": "solidityLean.buildCustomArgs"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Actual native paired menu ordering/grouping/visibility/enabled state and dispatch",
      "Trust loss/restoration, untitled and platform lifecycle",
      "Real backend action/trace data outcome",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate command namespace, when clause and group differ; trace copy visibility requires data instead of upstream always-copy."
  },
  "contribution:menus/dafny.context/2": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/menus/solidityLean.context",
      "field": "command",
      "value": "solidityLean.run"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Actual native paired menu ordering/grouping/visibility/enabled state and dispatch",
      "Trust loss/restoration, untitled and platform lifecycle",
      "Real backend action/trace data outcome",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate command namespace, when clause and group differ; trace copy visibility requires data instead of upstream always-copy."
  },
  "contribution:menus/dafny.context/3": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/menus/solidityLean.context",
      "field": "command",
      "value": "solidityLean.test"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Actual native paired menu ordering/grouping/visibility/enabled state and dispatch",
      "Trust loss/restoration, untitled and platform lifecycle",
      "Real backend action/trace data outcome",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate command namespace, when clause and group differ; trace copy visibility requires data instead of upstream always-copy."
  },
  "contribution:menus/dafny.context/4": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/menus/solidityLean.context",
      "field": "command",
      "value": "solidityLean.showVerificationTrace"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      },
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests",
        "boundary": "production activation with injected editor/service; asserts default unavailable path only"
      }
    ],
    "unmet": [
      "Actual native paired menu ordering/grouping/visibility/enabled state and dispatch",
      "Trust loss/restoration, untitled and platform lifecycle",
      "Real backend action/trace data outcome",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate command namespace, when clause and group differ; trace copy visibility requires data instead of upstream always-copy."
  },
  "contribution:menus/dafny.context/5": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/menus/solidityLean.context",
      "field": "command",
      "value": "solidityLean.hideVerificationTrace"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      },
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "normalization matches pinned assumptions while copy preserves exact original text",
        "boundary": "production trace consumer with injected positioned producer; includes hide disposal assertion"
      }
    ],
    "unmet": [
      "Actual native paired menu ordering/grouping/visibility/enabled state and dispatch",
      "Trust loss/restoration, untitled and platform lifecycle",
      "Real backend action/trace data outcome",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Hide exists and reset/disposes consumer state independently of producer; its original native menu/rendered contract remains unproved."
  },
  "contribution:menus/dafny.context/6": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/menus/solidityLean.context",
      "field": "command",
      "value": "solidityLean.copyVerificationTrace"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      },
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests",
        "boundary": "production activation with injected editor/service; asserts default unavailable path only"
      }
    ],
    "unmet": [
      "Actual native paired menu ordering/grouping/visibility/enabled state and dispatch",
      "Trust loss/restoration, untitled and platform lifecycle",
      "Real backend action/trace data outcome",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate command namespace, when clause and group differ; trace copy visibility requires data instead of upstream always-copy."
  },
  "contribution:keybindings/0": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/keybindings",
      "field": "command",
      "value": "solidityLean.build"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands",
        "boundary": "production activation and manifest inspection with injected VS Code; not physical dispatch"
      }
    ],
    "unmet": [
      "Native physical key dispatch in actual editor with correct focus",
      "Mac/Linux/Windows and competing keybindings",
      "Trust/file/untitled/dirty save/cancel/action output lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Exact command/when differ. Some upstream mac fields contain display glyphs whereas candidate uses valid VS Code tokens; preserve both raw values and record differences."
  },
  "contribution:keybindings/1": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/keybindings",
      "field": "command",
      "value": "solidityLean.run"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands",
        "boundary": "production activation and manifest inspection with injected VS Code; not physical dispatch"
      }
    ],
    "unmet": [
      "Native physical key dispatch in actual editor with correct focus",
      "Mac/Linux/Windows and competing keybindings",
      "Trust/file/untitled/dirty save/cancel/action output lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Exact command/when differ. Some upstream mac fields contain display glyphs whereas candidate uses valid VS Code tokens; preserve both raw values and record differences."
  },
  "contribution:keybindings/2": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/keybindings",
      "field": "command",
      "value": "solidityLean.test"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands",
        "boundary": "production activation and manifest inspection with injected VS Code; not physical dispatch"
      }
    ],
    "unmet": [
      "Native physical key dispatch in actual editor with correct focus",
      "Mac/Linux/Windows and competing keybindings",
      "Trust/file/untitled/dirty save/cancel/action output lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Exact command/when differ. Some upstream mac fields contain display glyphs whereas candidate uses valid VS Code tokens; preserve both raw values and record differences."
  },
  "contribution:keybindings/3": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/keybindings",
      "field": "command",
      "value": "solidityLean.buildCustomArgs"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands",
        "boundary": "production activation and manifest inspection with injected VS Code; not physical dispatch"
      }
    ],
    "unmet": [
      "Native physical key dispatch in actual editor with correct focus",
      "Mac/Linux/Windows and competing keybindings",
      "Trust/file/untitled/dirty save/cancel/action output lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Exact command/when differ. Some upstream mac fields contain display glyphs whereas candidate uses valid VS Code tokens; preserve both raw values and record differences."
  },
  "contribution:keybindings/4": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/keybindings",
      "field": "command",
      "value": "solidityLean.showVerificationTrace"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands",
        "boundary": "production activation and manifest inspection with injected VS Code; not physical dispatch"
      }
    ],
    "unmet": [
      "Native physical key dispatch in actual editor with correct focus",
      "Mac/Linux/Windows and competing keybindings",
      "Trust/file/untitled/dirty save/cancel/action output lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Exact command/when differ. Some upstream mac fields contain display glyphs whereas candidate uses valid VS Code tokens; preserve both raw values and record differences."
  },
  "contribution:keybindings/5": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/keybindings",
      "field": "command",
      "value": "solidityLean.hideVerificationTrace"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "build/run/test bindings use valid VS Code syntax for the source chords and registered local commands",
        "boundary": "production activation and manifest inspection with injected VS Code; not physical dispatch"
      }
    ],
    "unmet": [
      "Native physical key dispatch in actual editor with correct focus",
      "Mac/Linux/Windows and competing keybindings",
      "Trust/file/untitled/dirty save/cancel/action output lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Exact command/when differ. Some upstream mac fields contain display glyphs whereas candidate uses valid VS Code tokens; preserve both raw values and record differences."
  },
  "contribution:languages/0": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/languages",
      "field": "id",
      "value": "solidity"
    },
    "assertions": [],
    "unmet": [
      "Native file association/open/reopen/language-switch lifecycle and configuration semantics",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "No named existing production activation test asserts exact entire language declaration. Proposed new bounded activation assertion: fixture.doc.languageId=solidity; activate; verify only eligible Solidity file registrations. Raw expected and actual language metadata remain different."
  },
  "contribution:grammars/0": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/grammars",
      "field": "language",
      "value": "solidity"
    },
    "assertions": [],
    "unmet": [
      "Actual VS Code tokenizer scopes for all source lexical cases",
      "Comments/strings/specification/UTF16/incomplete recovery and theme renderings",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Grammar metadata presence is not tokenization evidence. No existing named production activation assertion proves syntax grammar application."
  },
  "contribution:configuration/0": {
    "selector": {
      "kind": "object",
      "pointer": "/contributes/configuration"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Every property-specific lifecycle below, plus actual configuration aggregate UI/order/scope/default presentation",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Source configuration contribution is an array section, candidate configuration is an object. Probe explicitly compares the source section value, then full properties/defaults; missing settings must not be hidden by choosing only mapped subset. Menu activation assertion is smoke only and asserts no configuration schema fields."
  },
  "contribution:configuration/0/properties/dafny.automaticVerification": {
    "selector": {
      "kind": "object-key",
      "objectPointer": "/contributes/configuration/properties",
      "key": "solidityLean.automaticVerification"
    },
    "assertions": [
      {
        "file": "vscode/test/configuration-lifecycle.test.cjs",
        "name": "production service automatic change/save/never and reconfiguration cancel old work (injected compiler/verifier)",
        "boundary": "production service injected compiler/verifier; not native VS Code configuration UI"
      }
    ],
    "unmet": [
      "Actual defaults and scoped launch initialization",
      "Every original change/save/never/restart unsaved-version matrix",
      "Native paired UI and configuration-response lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate UI enum/default same spelling; raw service uses never/change/save, client maps onchange/onsave. Raw server default is never. Exact upstream schema has description/restart requirement and no candidate resource scope."
  },
  "contribution:configuration/0/properties/dafny.verificationTimeLimit": {
    "selector": {
      "kind": "object-key",
      "objectPointer": "/contributes/configuration/properties",
      "key": "solidityLean.timeoutMs"
    },
    "assertions": [],
    "unmet": [
      "Native proof-time enforcement and 0=infinite",
      "Original restart/cancellation/retirement/default matrix",
      "Paired rendered settings/macOS matrix",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate timeoutMs is integer1..positive finite milliseconds with default600000, whereas upstream number/default string20 seconds and0=infinite. Native verification-limit validator tests are observer controls, not production timeout proof."
  },
  "contribution:configuration/0/properties/dafny.verificationVirtualCores": {
    "selector": {
      "kind": "object-key",
      "objectPointer": "/contributes/configuration/properties",
      "key": "solidityLean.workers"
    },
    "assertions": [],
    "unmet": [
      "0=auto and full virtual solver-core scope",
      "Assertion-level versus function/file scheduling",
      "Native scaling/cache matrix and resource/process evidence",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "workers integer1..4/default1 schedules functions/files; does not implement upstream numeric default string0 auto virtual-core contract."
  },
  "contribution:configuration/0/properties/dafny.verificationCachingPolicy": {
    "selector": {
      "kind": "absent-analogue",
      "objectPointer": "/contributes/configuration/properties",
      "upstreamKey": "dafny.verificationCachingPolicy",
      "candidateKey": null
    },
    "assertions": [],
    "unmet": [
      "User-selectable No/Basic/Advanced setting and respective semantics",
      "Procedure/assertion migration and native default/restart lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "No matching contributed setting. Exact-snapshot production caching exists but is not this configuration interface."
  },
  "contribution:configuration/0/properties/dafny.markGhostStatements": {
    "selector": {
      "kind": "absent-analogue",
      "objectPointer": "/contributes/configuration/properties",
      "upstreamKey": "dafny.markGhostStatements",
      "candidateKey": null
    },
    "assertions": [],
    "unmet": [
      "Ghost-range producer/notification/decoration view",
      "Enabled/disabled/restarted/native-rendered lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "No matching contributed setting. Ghost code is highlighted, and the feature reads solidityLean.markGhostStatements, but package.json does not contribute it. Reference ghost observer validator tests cannot supply candidate producer."
  },
  "contribution:configuration/0/properties/dafny.displayGutterStatus": {
    "selector": {
      "kind": "object-key",
      "objectPointer": "/contributes/configuration/properties",
      "key": "solidityLean.displayGutterStatus"
    },
    "assertions": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "gutter resource toggles redraw immediately without losing other-file state or restarting proofs",
        "boundary": "production activation with injected editor/service"
      }
    ],
    "unmet": [
      "All upstream animated/range states, ruler colors and restart semantics",
      "Phase-specific actual native renderings and theme/high-contrast/default matrix",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Boolean default true matches semantic value but upstream default is string true; candidate resource scope and description differ."
  },
  "contribution:configuration/0/properties/dafny.displayVerificationAsTests": {
    "selector": {
      "kind": "object-key",
      "objectPointer": "/contributes/configuration/properties",
      "key": "solidityLean.displayVerificationAsTests"
    },
    "assertions": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "test visibility toggles preserve reports and other-file tests without backend work",
        "boundary": "production activation with injected editor/service"
      }
    ],
    "unmet": [
      "Full native Testing UI/exclusions/automatic statuses",
      "Upstream restart/default/codelens behavior and paired judgments",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Boolean default true matches semantic value but upstream default is string true; local typed-model tests are separate from verification outcomes."
  },
  "contribution:configuration/0/properties/dafny.dafnyPlugins": {
    "selector": {
      "kind": "absent-analogue",
      "objectPointer": "/contributes/configuration/properties",
      "upstreamKey": "dafny.dafnyPlugins",
      "candidateKey": null
    },
    "assertions": [],
    "unmet": [
      "Plugin assembly path/arguments parsing/loading and errors",
      "Native default/restart/code-action/handler integration",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "No matching contributed setting. Native verifier acceleration plugin is not generic Dafny assembly plugins."
  },
  "contribution:configuration/0/properties/dafny.dafnyServerArguments": {
    "selector": {
      "kind": "absent-analogue",
      "objectPointer": "/contributes/configuration/properties",
      "upstreamKey": "dafny.dafnyServerArguments",
      "candidateKey": null
    },
    "assertions": [],
    "unmet": [
      "Arbitrary launch-argument array preserving order/duplicates",
      "Native launch/default/restart/error paths",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "No corresponding generic server CLI argument setting; structured configuration cannot be treated as arbitrary argv."
  },
  "contribution:configuration/0/properties/dafny.cliPath": {
    "selector": {
      "kind": "object-key",
      "objectPointer": "/contributes/configuration/properties",
      "key": "solidityLean.backendPath"
    },
    "assertions": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal",
        "boundary": "production activation with injected startup service/editor"
      }
    ],
    "unmet": [
      "Custom executable/dll resolution with Dafny version selection",
      "Native installer/version/error/recovery/restart UI",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "backendPath configures local repository, nodePath configures Node executable. Neither is exact Dafny cliPath contract."
  },
  "contribution:configuration/0/properties/dafny.compilerOutputDir": {
    "selector": {
      "kind": "object-key",
      "objectPointer": "/contributes/configuration/properties",
      "key": "solidityLean.compilerOutputDir"
    },
    "assertions": [
      {
        "file": "vscode/test/source-commands.test.cjs",
        "name": "native compiler Build honors default, relative and absolute output roots with immutable source-bound artifacts",
        "boundary": "source-command production path with real solc compiler; output compiler AST only"
      }
    ],
    "unmet": [
      "Original Dafny binary build/run/test output contract",
      "Paired terminal/default/restart/invalid-root/cancellation/rendered semantics",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Default bin/type string match; candidate scope resource/restricted and immutable child-artifact semantics differ from source-language compiled runtime output."
  },
  "contribution:configuration/0/properties/dafny.dafnyRunArguments": {
    "selector": {
      "kind": "absent-analogue",
      "objectPointer": "/contributes/configuration/properties",
      "upstreamKey": "dafny.dafnyRunArguments",
      "candidateKey": null
    },
    "assertions": [],
    "unmet": [
      "Arbitrary build/run CLI argument setting and propagation",
      "Native ordering/cancellation/errors and terminal dispatch",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "No matching contributed setting. Finite include/remapping JSON and concrete model arguments are narrower interfaces."
  },
  "contribution:configuration/0/properties/dafny.version": {
    "selector": {
      "kind": "absent-analogue",
      "objectPointer": "/contributes/configuration/properties",
      "upstreamKey": "dafny.version",
      "candidateKey": null
    },
    "assertions": [],
    "unmet": [
      "Stable/nightly/custom/pinned release picker and downloads",
      "Major-upgrade migration confirmation/fallback/restart/errors",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "No matching contributed setting; server manifest version is displayed, not a selectable runtime release."
  },
  "contribution:configuration/0/properties/dafny.dotnetExecutablePath": {
    "selector": {
      "kind": "object-key",
      "objectPointer": "/contributes/configuration/properties",
      "key": "solidityLean.nodePath"
    },
    "assertions": [
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "startup actions are explicit, scoped to declared settings and suppressed after restart/disposal",
        "boundary": "production activation with injected startup service/editor"
      }
    ],
    "unmet": [
      ".NET executable resolution/download actions and required-custom-version check",
      "Native platform/default/configuration recovery lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "nodePath is a different runtime; exact source property absent even though a runtime-path analogue exists."
  },
  "contribution:configuration/0/properties/dafny.colorVerificationTrace": {
    "selector": {
      "kind": "object-key",
      "objectPointer": "/contributes/configuration/properties",
      "key": "solidityLean.verificationTraceColor"
    },
    "assertions": [
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "resource configuration invalidates only owned traces and uses configured theme colors",
        "boundary": "production trace consumer with injected positioned producer"
      }
    ],
    "unmet": [
      "Production positioned trace producer and native request/render binding",
      "Native theme/background/font defaults and configuration/edit/reopen/display matrix",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Candidate adds schema properties/additionalProperties false/resource scope and describes producer unavailable; same null default colors are not complete trace parity."
  },
  "contribution:configuration/0/properties/dafny.terminalCommandPrefix": {
    "selector": {
      "kind": "absent-analogue",
      "objectPointer": "/contributes/configuration/properties",
      "upstreamKey": "dafny.terminalCommandPrefix",
      "candidateKey": null
    },
    "assertions": [],
    "unmet": [
      "Configurable integrated terminal prefix, null Windows & default",
      "Exact shell quoting/argv/platform command dispatch and native terminal lifecycle",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "No matching contributed setting; typed job subprocess execution is not terminal prefix behavior."
  },
  "contribution:commands/0": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/commands",
      "field": "command",
      "value": "solidityLean.build"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Actual native command palette/title/availability and dispatch",
      "Paired backend output, trust/untitled/dirty-source/cancel/errors/reopen/configuration/concurrency behavior",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Production command registered; Build=compiler AST, custom Build=finite imports, Run/Test=concrete typed model. Exact Dafny CLI semantics are not implied."
  },
  "contribution:commands/1": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/commands",
      "field": "command",
      "value": "solidityLean.buildCustomArgs"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Actual native command palette/title/availability and dispatch",
      "Paired backend output, trust/untitled/dirty-source/cancel/errors/reopen/configuration/concurrency behavior",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Production command registered; Build=compiler AST, custom Build=finite imports, Run/Test=concrete typed model. Exact Dafny CLI semantics are not implied."
  },
  "contribution:commands/2": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/commands",
      "field": "command",
      "value": "solidityLean.test"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Actual native command palette/title/availability and dispatch",
      "Paired backend output, trust/untitled/dirty-source/cancel/errors/reopen/configuration/concurrency behavior",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Production command registered; Build=compiler AST, custom Build=finite imports, Run/Test=concrete typed model. Exact Dafny CLI semantics are not implied."
  },
  "contribution:commands/3": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/commands",
      "field": "command",
      "value": "solidityLean.run"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      }
    ],
    "unmet": [
      "Actual native command palette/title/availability and dispatch",
      "Paired backend output, trust/untitled/dirty-source/cancel/errors/reopen/configuration/concurrency behavior",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Production command registered; Build=compiler AST, custom Build=finite imports, Run/Test=concrete typed model. Exact Dafny CLI semantics are not implied."
  },
  "contribution:commands/4": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/commands",
      "field": "command",
      "value": "solidityLean.showVerificationTrace"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      },
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests",
        "boundary": "production activation with injected editor/service; asserts default unavailable path only"
      }
    ],
    "unmet": [
      "Actual native command palette/title/availability and dispatch",
      "Paired backend output, trust/untitled/dirty-source/cancel/errors/reopen/configuration/concurrency behavior",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Production trace command and a positioned producer (Solidity/Tools/PositionedTrace.lean) exist; the bound controls do not run that producer. Registration, refusal and wiring controls are bounded evidence only."
  },
  "contribution:commands/5": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/commands",
      "field": "command",
      "value": "solidityLean.hideVerificationTrace"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      },
      {
        "file": "vscode/test/trace-consumer.test.cjs",
        "name": "normalization matches pinned assumptions while copy preserves exact original text",
        "boundary": "production trace consumer with injected positioned producer; includes hide disposal assertion"
      }
    ],
    "unmet": [
      "Actual native command palette/title/availability and dispatch",
      "Paired backend output, trust/untitled/dirty-source/cancel/errors/reopen/configuration/concurrency behavior",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Hide implementation exists independent of producer. Raw title/namespace differ and native all-aspects evidence remains incomplete."
  },
  "contribution:commands/6": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/commands",
      "field": "command",
      "value": "solidityLean.copyVerificationTrace"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      },
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "registered production trace actions honestly report missing producer without starting proof or language requests",
        "boundary": "production activation with injected editor/service; asserts default unavailable path only"
      }
    ],
    "unmet": [
      "Actual native command palette/title/availability and dispatch",
      "Paired backend output, trust/untitled/dirty-source/cancel/errors/reopen/configuration/concurrency behavior",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Production trace command and a positioned producer (Solidity/Tools/PositionedTrace.lean) exist; the bound controls do not run that producer. Registration, refusal and wiring controls are bounded evidence only."
  },
  "contribution:commands/7": {
    "selector": {
      "kind": "array-field",
      "arrayPointer": "/contributes/commands",
      "field": "command",
      "value": "solidityLean.restartServer"
    },
    "assertions": [
      {
        "file": "vscode/test/contributions.test.cjs",
        "name": "Solidity editor context exposes only registered truthful verification/status actions with trusted file scope",
        "boundary": "production activation with injected VS Code/controller service; not native rendering"
      },
      {
        "file": "vscode/test/editor-state.test.cjs",
        "name": "rapid server configuration changes reopen only the newest generation and disposal suppresses delayed opens",
        "boundary": "production activation with injected service and editor"
      }
    ],
    "unmet": [
      "Actual native command palette/title/availability and dispatch",
      "Paired backend output, trust/untitled/dirty-source/cancel/errors/reopen/configuration/concurrency behavior",
      "Original parity-gate requires every applicable default, visual appearance, automatic lifecycle, errors and concurrency aspect; no differences or missing evidence.",
      "Bind runtime evidence to current candidateSourceState and pinned upstream source checksums.",
      "Obtain both independent all-aspects judgments; this manifest probe does not replace either judgment."
    ],
    "note": "Production command registered; Build=compiler AST, custom Build=finite imports, Run/Test=concrete typed model. Exact Dafny CLI semantics are not implied."
  }
});

const featureBindings = bindFeatures(specs, {
  'vscode/test/features/contributions/commands.test.cjs': {
    'every contributed command is registered at activation and every registered solidityLean command is contributed': [
      'contribution:commands/0', 'contribution:commands/1', 'contribution:commands/2', 'contribution:commands/3', 'contribution:commands/4',
      'contribution:commands/5', 'contribution:commands/6', 'contribution:commands/7'],
    'command titles carry the extension category and name what the command really produces': [
      'contribution:commands/0', 'contribution:commands/1', 'contribution:commands/2', 'contribution:commands/3', 'contribution:commands/4',
      'contribution:commands/5', 'contribution:commands/6', 'contribution:commands/7'],
  },
  'vscode/test/features/contributions/context-menu.test.cjs': {
    'the editor context opens one Solidity submenu only in trusted file-backed Solidity editors': ['contribution:submenus/0', 'contribution:menus/editor/context/0'],
    'every submenu item names a contributed command and keeps the trusted file scope': [
      'contribution:menus/dafny.context/0', 'contribution:menus/dafny.context/1', 'contribution:menus/dafny.context/2',
      'contribution:menus/dafny.context/3', 'contribution:menus/dafny.context/4', 'contribution:menus/dafny.context/5',
      'contribution:menus/dafny.context/6'],
    'submenu items use one 7_SolidityLean group in Dafny order, Solidity-only actions after them': [
      'contribution:menus/editor/context/0', 'contribution:menus/dafny.context/0', 'contribution:menus/dafny.context/1',
      'contribution:menus/dafny.context/2', 'contribution:menus/dafny.context/3', 'contribution:menus/dafny.context/4',
      'contribution:menus/dafny.context/5', 'contribution:menus/dafny.context/6'],
    'every extra menu condition is a context key that production code sets': ['contribution:menus/dafny.context/4', 'contribution:menus/dafny.context/5', 'contribution:menus/dafny.context/6'],
  },
  'vscode/test/features/contributions/keybindings.test.cjs': {
    'keybindings use the Dafny keys, valid key tokens and the trusted Solidity scope': [
      'contribution:keybindings/0', 'contribution:keybindings/1', 'contribution:keybindings/2', 'contribution:keybindings/3', 'contribution:keybindings/4',
      'contribution:keybindings/5'],
  },
  'vscode/test/features/contributions/language.test.cjs': {
    'the Solidity language and grammar contributions point at existing consistent files': ['contribution:languages/0', 'contribution:grammars/0'],
    'editing configuration covers comments, brackets, auto-closing and surrounding pairs consistently': ['contribution:languages/0'],
    'the grammar scopes line and block comments with the configured delimiters': ['contribution:grammars/0'],
  },
  'vscode/test/features/contributions/settings.test.cjs': {
    'every contributed setting is read by production code under its own name': [
      'contribution:configuration/0', 'contribution:configuration/0/properties/dafny.automaticVerification',
      'contribution:configuration/0/properties/dafny.verificationTimeLimit', 'contribution:configuration/0/properties/dafny.verificationVirtualCores',
      'contribution:configuration/0/properties/dafny.displayGutterStatus', 'contribution:configuration/0/properties/dafny.displayVerificationAsTests',
      'contribution:configuration/0/properties/dafny.cliPath', 'contribution:configuration/0/properties/dafny.compilerOutputDir',
      'contribution:configuration/0/properties/dafny.dotnetExecutablePath', 'contribution:configuration/0/properties/dafny.colorVerificationTrace'],
    'setting schemas are well formed: defaults validate and executable paths need trust': [
      'contribution:configuration/0', 'contribution:configuration/0/properties/dafny.automaticVerification',
      'contribution:configuration/0/properties/dafny.verificationTimeLimit', 'contribution:configuration/0/properties/dafny.verificationVirtualCores',
      'contribution:configuration/0/properties/dafny.displayGutterStatus', 'contribution:configuration/0/properties/dafny.displayVerificationAsTests',
      'contribution:configuration/0/properties/dafny.cliPath', 'contribution:configuration/0/properties/dafny.compilerOutputDir',
      'contribution:configuration/0/properties/dafny.dotnetExecutablePath', 'contribution:configuration/0/properties/dafny.colorVerificationTrace'],
    'Dafny settings map to the documented analogues and absent ones stay absent until read': [
      'contribution:configuration/0', 'contribution:configuration/0/properties/dafny.automaticVerification',
      'contribution:configuration/0/properties/dafny.verificationTimeLimit', 'contribution:configuration/0/properties/dafny.verificationVirtualCores',
      'contribution:configuration/0/properties/dafny.displayGutterStatus', 'contribution:configuration/0/properties/dafny.displayVerificationAsTests',
      'contribution:configuration/0/properties/dafny.cliPath', 'contribution:configuration/0/properties/dafny.compilerOutputDir',
      'contribution:configuration/0/properties/dafny.dotnetExecutablePath', 'contribution:configuration/0/properties/dafny.colorVerificationTrace'],
  },
});
const featureBoundary = 'feature test over the manifest, configuration files or an injected VS Code; not native rendering or dispatch';
const files = Object.freeze([...new Set(Object.values(contracts).flatMap(entry => entry.assertions.map(row => row.file)))].sort());
const sourceFiles = Object.freeze(['vscode/package.json','vscode/src/extension.cjs','vscode/src/editor-services.cjs','vscode/src/source-commands.cjs','vscode/src/trace-presentation.cjs','vscode/src/lsp-server.cjs']);
const byId = new Map(specs.map(row => [row.id, row]));
const encoded = text => String(text).replace(/~/g, '~0').replace(/\//g, '~1');
function lookup(document, pointer) {
  if (!pointer.startsWith('/')) throw Error('Invalid candidate pointer');
  return pointer.slice(1).split('/').map(part => part.replace(/~1/g, '/').replace(/~0/g, '~')).reduce((value, part) => value == null ? undefined : value[part], document);
}
function snapshot(value) { return value === undefined ? {present:false} : {present:true,value:structuredClone(value)}; }
function differences(expected, actual, pointer = '') {
  if (Object.is(expected, actual)) return [];
  if (Array.isArray(expected) && Array.isArray(actual)) {
    const result = [];
    for (let i=0; i<Math.max(expected.length,actual.length); i++) result.push(...differences(expected[i],actual[i],pointer+'/'+i));
    return result;
  }
  if (expected && actual && typeof expected==='object' && typeof actual==='object' && !Array.isArray(expected) && !Array.isArray(actual)) {
    return [...new Set([...Object.keys(expected),...Object.keys(actual)])].flatMap(key=>differences(expected[key],actual[key],pointer+'/'+encoded(key)));
  }
  return [{pointer:pointer||'/',expected:snapshot(expected),actual:snapshot(actual)}];
}
function select(manifest, selector) {
  if (selector.kind==='array-field') {
    const array=lookup(manifest,selector.arrayPointer);
    if (!Array.isArray(array)) return {present:false,reason:'candidate contribution array missing or malformed',pointer:selector.arrayPointer,matches:0};
    const entries=array.map((value,index)=>({value,index})).filter(({value})=>value?.[selector.field]===selector.value);
    if (entries.length!==1) return {present:entries.length>0,ambiguous:entries.length>1,reason:'candidate selector matched '+entries.length+' entries',pointer:selector.arrayPointer,matches:entries.length,values:entries.map(({value})=>structuredClone(value))};
    return {present:true,pointer:selector.arrayPointer+'/'+entries[0].index,matches:1,value:entries[0].value};
  }
  if (selector.kind==='object') {
    const value=lookup(manifest,selector.pointer);
    return {present:value!==undefined,pointer:selector.pointer,...(value!==undefined?{value}:{})};
  }
  if (selector.kind==='object-key') {
    const object=lookup(manifest,selector.objectPointer),present=!!object&&Object.hasOwn(object,selector.key);
    return {present,pointer:selector.objectPointer+'/'+encoded(selector.key),...(present?{value:object[selector.key]}:{})};
  }
  if (selector.kind==='absent-analogue') {
    // Search both the exact original key and the directly named port key. No hardcoded
    // absence verdict survives a newly contributed interface. Different finite settings
    // (for example includePaths) are not silently treated as arbitrary argv interfaces.
    const object=lookup(manifest,selector.objectPointer);
    const keys=[selector.upstreamKey,selector.upstreamKey.replace(/^dafny\./,'solidityLean.')];
    const matches=keys.filter(key=>object&&Object.hasOwn(object,key));
    if(matches.length!==1)return {present:matches.length>0,ambiguous:matches.length>1,pointer:selector.objectPointer,keysChecked:keys,matches:matches.length};
    return {present:true,pointer:selector.objectPointer+'/'+encoded(matches[0]),keysChecked:keys,matches:1,value:object[matches[0]]};
  }
  throw Error('Unknown contribution selector '+selector.kind);
}
function sourceEvidence(ctx, file) {
  try {
    const text=ctx.source(file);
    if(typeof text!=='string')throw Error('source reader did not return UTF8 text');
    return {kind:'candidate-source',file,bytes:Buffer.byteLength(text),sha256:createHash('sha256').update(text).digest('hex')};
  } catch(error) { return {kind:'candidate-source',file,error:String(error.message||error)}; }
}
async function probe(row,ctx) {
  const spec=byId.get(row?.id);
  assert.ok(spec,'Unknown mechanical contribution row');
  const contract=contracts[spec.id],unmet=[...contract.unmet],evidence=[];
  const inputDifferences=differences({id:spec.id,kind:spec.kind,detail:spec.detail},{id:row.id,kind:row.kind,detail:row.detail});
  evidence.push({kind:'immutable-reference-check',differences:inputDifferences});
  if(inputDifferences.length)unmet.push('Supplied row differs from immutable original reference fixture; do not reinterpret expected values.');
  let manifestBound=false;
  try {
    const sourceManifest=JSON.parse(ctx.source('vscode/package.json'));
    const bindingDifferences=differences(sourceManifest,ctx.manifest);
    manifestBound=bindingDifferences.length===0;
    evidence.push({kind:'candidate-manifest-binding',differences:bindingDifferences});
    if(!manifestBound)unmet.push('Context manifest differs from current candidate manifest source.');
  } catch(error) {
    evidence.push({kind:'candidate-manifest-binding',error:String(error.message||error)});
    unmet.push('Current candidate manifest source could not be read and parsed.');
  }
  const observed=select(ctx.manifest,contract.selector);
  const comparison=differences(spec.detail.value,observed.present&&!observed.ambiguous?observed.value:undefined);
  evidence.push({kind:'contribution-comparison',selector:structuredClone(contract.selector),expected:structuredClone(spec.detail.value),candidate:structuredClone(observed),differences:comparison,equal:comparison.length===0&&!observed.ambiguous});
  if(!observed.present)unmet.push('Candidate contribution/interface not found by exact recorded selector.');
  if(observed.ambiguous)unmet.push('Candidate contribution selector is ambiguous; no matching entry may be silently chosen.');
  if(comparison.length)unmet.push('Raw original declaration differs at '+comparison.map(entry=>entry.pointer).join(', ')+'.');
  for(const name of sourceFiles){const item=sourceEvidence(ctx,name);evidence.push(item);if(item.error)unmet.push('Current candidate source evidence unavailable: '+name);}
  const assertions=[...contract.assertions,...(featureBindings.get(spec.id)||[]).map(binding=>({...binding,boundary:featureBoundary}))];
  for(const assertion of assertions){
    let actual;
    try { actual=await ctx.requireAssertion(assertion.file,assertion.name); }
    catch(error) { actual={file:assertion.file,name:assertion.name,status:'missing',reason:String(error.message||error)}; }
    evidence.push({kind:'bounded-production-assertion',boundary:assertion.boundary,expected:{file:assertion.file,name:assertion.name,status:'pass'},actual});
    if(!actual||actual.status!=='pass'||actual.file!==assertion.file||actual.name!==assertion.name)unmet.push('Exact production assertion has no matching passing observation: '+assertion.file+' :: '+assertion.name);
  }
  if(!assertions.length)evidence.push({kind:'bounded-production-assertion',available:false,reason:'No existing named production activation assertion establishes this contribution; manifest comparison remains independently executable.'});
  const prerequisites=ctx.nativePrerequisites;
  evidence.push({kind:'native-prerequisites',actual:prerequisites?structuredClone(prerequisites):null,scope:'Tool/path availability is not a paired current-source native receipt or an independent judgment.'});
  if(prerequisites?.pairedSession!==true)unmet.push('No current paired native session receipt was supplied.');
  if(prerequisites?.independentJudgments!==true)unmet.push('Both original independent all-aspects judgments were not supplied.');
  // Even available tools do not execute the native lifecycle matrix above. This probe
  // never asserts that its bounded manifest/controller observation establishes it.
  const missing=manifestBound&&!observed.present;
  const failedAssertions=evidence.filter(item=>item.kind==='bounded-production-assertion'&&item.actual&&item.actual.status!=='pass').length;
  const reason=missing
    ? 'Observed candidate contribution/interface absent; original required declaration remains missing. '+contract.note
    : 'Observed candidate declaration '+(!observed.present?'is absent but lacks a current-source binding':comparison.length?'differs from original':'matches raw original')+'; '+(failedAssertions?failedAssertions+' exact named control observations did not pass; ':'')+'original native/lifecycle/judgment requirements remain unmet. '+contract.note;
  return {status:missing?'missing':'fail',mode:assertions.length?'injected':'offline',reason,evidence,unmet:[...new Set(unmet)],observationComplete:true};
}
module.exports={specs,contracts,featureBindings,files,sourceFiles,probe};
