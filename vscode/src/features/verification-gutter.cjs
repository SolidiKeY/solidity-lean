'use strict';
// Per-line verification gutter driven by dafny/verification/status/gutter.
// It renders the server's line statuses only; nothing is inferred here.
const fs = require('node:fs');
const path = require('node:path');
const {createHash} = require('node:crypto');

const method = 'dafny/verification/status/gutter';
const L = Object.freeze({Nothing: 0, Scheduled: 1, Verified: 200, ErrorContext: 300, ErrorContextStart: 310, ErrorContextEnd: 320, AssertionVerifiedInErrorContext: 350, AssertionFailed: 400, ResolutionError: 500});
const ScrollColor = Object.freeze({Unknown: '#9e9e9e', Error: '#e5534b', ErrorRange: '#f0883e', Verified: '#2e9e4f'});
const frameMs = 200, resolutionDelayMs = 2000, maxLines = 1000000;
const families = ['verified', 'error-range', 'error-range-start', 'error-range-end', 'error'];
// Static icons, then the animated ones (two frames each).
const staticNames = ['scheduled', 'resolution-error', ...families.flatMap(name => [name, name + '-obsolete'])];
const animatedNames = families.map(name => name + '-verifying');
const packaged = name => name === 'resolution-error' || /^error/.test(name) && !/-(obsolete|verifying)/.test(name) ? 'error' : /-verifying/.test(name) ? 'running' : name === 'scheduled' || /-obsolete$/.test(name) ? 'pending' : 'proved';

/** The icon of one line status; null draws nothing. Obsolete is +1 and verifying is +2. */
function iconFor(status) {
  if (status === L.Scheduled) return 'scheduled';
  if (status === L.ResolutionError) return 'resolution-error';
  const variant = status % 10, base = status - variant;
  const family = base === L.Verified ? 'verified' : base === L.ErrorContext || base === L.AssertionVerifiedInErrorContext ? 'error-range' : base === L.ErrorContextStart ? 'error-range-start' : base === L.ErrorContextEnd ? 'error-range-end' : base === L.AssertionFailed ? 'error' : null;
  return !family || variant > 2 ? null : family + ['', '-obsolete', '-verifying'][variant];
}
/** Mark the first and last line of each error context, as the Dafny client does. */
function addCosmetics(lines) {
  const context = status => status >= L.ErrorContext && status < L.ErrorContextStart, error = status => status >= L.ErrorContext && status < L.ResolutionError;
  return lines.map((status, index) => {
    if (!context(status)) return status;
    if (index === 0 || !error(lines[index - 1])) return status + 10;
    if (index === lines.length - 1 || !error(lines[index + 1])) return status + 20;
    return status;
  });
}
/** A result for an edited document is no longer current: plain and verifying statuses become obsolete. */
const obsolete = status => status >= L.Verified && status < L.ResolutionError ? status - status % 10 + 1 : status === L.ResolutionError ? L.Nothing : status;
function overviewRulerColor(name, grayMode) {
  return grayMode ? (name === 'resolution-error' ? ScrollColor.Error : ScrollColor.Unknown)
    : name.startsWith('error-range') ? ScrollColor.ErrorRange : name.startsWith('error') ? ScrollColor.Error : name.startsWith('verified') ? ScrollColor.Verified : ScrollColor.Unknown;
}
function svg(name, frame, grayMode) {
  const color = overviewRulerColor(name, grayMode && name !== 'resolution-error'), opacity = name.endsWith('-obsolete') ? '0.45' : '1';
  const dash = name.endsWith('-verifying') ? ` stroke-dasharray="4 4" stroke-dashoffset="${frame ? 4 : 0}"` : name === 'scheduled' ? ' stroke-dasharray="2 3"' : '';
  const line = (from, to) => `<line x1="8" y1="${from}" x2="8" y2="${to}" stroke="${color}" stroke-width="4"${dash}/>`;
  const body = name === 'resolution-error' ? `<path d="M3 3 L13 13 M13 3 L3 13" stroke="${color}" stroke-width="2.5"/>`
    : name.startsWith('error-range-start') ? line(5, 16) + `<circle cx="8" cy="5" r="3" fill="${color}"/>`
    : name.startsWith('error-range-end') ? line(0, 11) + `<circle cx="8" cy="11" r="3" fill="${color}"/>`
    : name.startsWith('error-range') || name === 'scheduled' ? line(0, 16)
    : name.startsWith('error') ? line(0, 16) + `<rect x="2" y="3" width="12" height="10" rx="2" fill="${color}"/>`
    : line(0, 16);
  return `<svg xmlns="http://www.w3.org/2000/svg" width="16" height="16" viewBox="0 0 16 16" opacity="${opacity}">${body}</svg>\n`;
}
/** Write the icon set once under the extension's storage; null when no storage is writable. */
function materialize(directory) {
  if (typeof directory !== 'string' || !directory) return null;
  try {
    const target = path.join(directory, 'verification-gutter-v1');
    fs.mkdirSync(target, {recursive: true});
    const files = new Map();
    for (const gray of [false, true]) for (const [name, frame] of [...staticNames.map(name => [name, 0]), ...animatedNames.flatMap(name => [[name, 0], [name, 1]])]) {
      const file = path.join(target, `${gray ? 'gray-' : ''}${name}${animatedNames.includes(name) ? '-' + frame : ''}.svg`), content = svg(name, frame, gray);
      let existing = null;
      try {existing = fs.readFileSync(file, 'utf8');} catch {}
      if (existing !== content) fs.writeFileSync(file, content);
      files.set(`${gray}:${name}:${frame}`, file);
    }
    return files;
  } catch {return null;}
}

function activate(context, services) {
  const {vscode} = services, output = services.output;
  const files = materialize(context.globalStorageUri?.fsPath);
  const media = name => path.join(__dirname, '..', '..', 'media', packaged(name) + '.svg');
  const makeIcon = (name, frame, grayMode) => vscode.window.createTextEditorDecorationType({
    isWholeLine: true,
    rangeBehavior: 1,
    gutterIconPath: vscode.Uri.file(files?.get(`${grayMode}:${name}:${frame}`) || media(name)),
    gutterIconSize: 'contain',
    overviewRulerColor: overviewRulerColor(name, grayMode)
  });
  // normal and gray decoration sets: name -> {icon} or {iconFrames}
  const sets = [false, true].map(grayMode => new Map([
    ...staticNames.map(name => [name, {icon: makeIcon(name, 0, grayMode)}]),
    ...animatedNames.map(name => [name, {iconFrames: [makeIcon(name, 0, grayMode), makeIcon(name, 1, grayMode)]}])
  ]));
  const states = new Map();
  let animationFrame = 0, animation = null, disposed = false;
  const openDocument = uri => (vscode.workspace.textDocuments || []).find(doc => !doc.isClosed && doc.uri.toString() === uri);
  const enabled = doc => vscode.workspace.getConfiguration('solidityLean', doc.uri).get('displayGutterStatus', true) !== false;
  const lineRange = line => new vscode.Range(line, 0, line, 0);
  function draw(editor) {
    if (disposed || !editor?.document || typeof editor.setDecorations !== 'function') return false;
    const state = states.get(editor.document.uri.toString());
    const shown = state && state.document === editor.document && enabled(editor.document) ? state : null;
    const byIcon = new Map();
    if (shown) shown.lines.forEach((status, line) => {
      const name = line < editor.document.lineCount || editor.document.lineCount === undefined ? iconFor(status) : null;
      if (name) {if (!byIcon.has(name)) byIcon.set(name, []); byIcon.get(name).push(lineRange(line));}
    });
    let animated = false;
    sets.forEach((set, gray) => {
      const active = !!shown && shown.gray === !!gray;
      for (const [name, decorationType] of set) {
        const ranges = active ? byIcon.get(name) || [] : [];
        if (decorationType.iconFrames) {
          const iconFrames = decorationType.iconFrames;
          if (ranges.length) animated = true;
          for (let i = 0; i < iconFrames.length; i++) editor.setDecorations(iconFrames[i], animationFrame === i ? ranges : []);
        } else editor.setDecorations(decorationType.icon, ranges);
      }
    });
    return animated;
  }
  function refresh() {
    if (disposed) return;
    let animated = false;
    for (const editor of vscode.window.visibleTextEditors || []) animated = draw(editor) || animated;
    if (animated && !animation) {
      animation = setInterval(() => {animationFrame = (animationFrame + 1) % 2; refresh();}, frameMs);
      animation.unref?.();
    } else if (!animated && animation) {clearInterval(animation); animation = null;}
  }
  function apply(uri, document, version, lines, gray) {
    const previous = states.get(uri);
    clearTimeout(previous?.timer);
    states.set(uri, {document, version, lines, gray, timer: null});
    refresh();
  }
  function update(params) {
    if (disposed || !params || typeof params.uri !== 'string' || !Array.isArray(params.perLineStatus) || params.perLineStatus.length > maxLines || params.perLineStatus.some(status => !Number.isSafeInteger(status) || status < 0)) return;
    const document = openDocument(params.uri);
    // Closed, foreign and obsolete notifications must never revive or replace state.
    if (!document || params.version !== undefined && params.version !== null && params.version !== document.version) return;
    if (params.sourceHash !== undefined && params.sourceHash !== createHash('sha256').update(document.getText()).digest('hex')) return;
    const previous = states.get(params.uri), current = previous?.document === document ? previous : null;
    const resolutionFailed = params.perLineStatus.includes(L.ResolutionError);
    if (!resolutionFailed) {apply(params.uri, document, document.version, addCosmetics(params.perLineStatus), false); return;}
    // A resolution failure keeps the earlier statuses, grayed, under the error
    // lines, and waits so that typing does not flicker.
    const lines = params.perLineStatus.map((status, line) => status === L.ResolutionError ? status : obsolete(current?.lines[line] ?? L.Nothing));
    clearTimeout(current?.timer);
    const version = document.version, timer = setTimeout(() => {
      if (!disposed && states.get(params.uri)?.timer === timer && openDocument(params.uri) === document && document.version === version) apply(params.uri, document, version, lines, true);
    }, resolutionDelayMs);
    timer.unref?.();
    states.set(params.uri, {document, version: current?.version, lines: current?.lines || [], gray: current?.gray || false, timer});
  }
  function clearVerificationDiagnostics(uri) {
    const state = states.get(uri);
    if (!state) return;
    clearTimeout(state.timer); states.delete(uri); refresh();
  }
  function edited(event) {
    const state = event?.contentChanges?.length ? states.get(event.document.uri.toString()) : null;
    if (!state || state.document !== event.document) return;
    state.lines = state.lines.map(obsolete); refresh();
  }
  const subscriptions = [
    vscode.workspace.onDidCloseTextDocument?.(document => clearVerificationDiagnostics(document.uri.toString())),
    vscode.window.onDidChangeActiveTextEditor?.(editor => {if (editor) refresh();}),
    vscode.window.onDidChangeVisibleTextEditors?.(() => refresh()),
    vscode.workspace.onDidChangeTextDocument?.(edited),
    vscode.workspace.onDidChangeConfiguration?.(event => {if (event.affectsConfiguration('solidityLean.displayGutterStatus')) refresh();})
  ].filter(Boolean);
  if (typeof services.service?.onNotification === 'function') services.onNotification(method, update);
  else output?.appendLine?.('Verification gutter is idle: server notifications are unavailable in this host');
  return {dispose() {
    disposed = true;
    if (animation) clearInterval(animation);
    for (const state of states.values()) clearTimeout(state.timer);
    states.clear();
    for (const subscription of subscriptions) subscription.dispose?.();
  }};
}
module.exports = {activate, method, iconFor, addCosmetics, obsolete, overviewRulerColor, svg, materialize, packaged, staticNames, animatedNames, frameMs, resolutionDelayMs};
