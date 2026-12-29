'use strict';

// Static consistency check. The actual proof checks run separately in Lean.
const fs = require('node:fs');
const path = require('node:path');
const assert = require('node:assert/strict');
const root = path.resolve(__dirname, '..');
const read = p => fs.readFileSync(path.join(root, p), 'utf8');
const lib = 'PlanarTiling';
const sources = new Map([[lib, read(lib + '.lean')]]);
for (const file of fs.readdirSync(path.join(root, lib))) {
  if (!file.endsWith('.lean')) continue;
  sources.set(lib + '.' + file.slice(0, -5), read(lib + '/' + file));
}
const seen = new Set();
const visiting = new Set();
function visit(name) {
  assert(sources.has(name), 'Missing Lean module ' + name);
  if (seen.has(name)) return;
  assert(!visiting.has(name), 'Import cycle at ' + name);
  visiting.add(name);
  const source = sources.get(name);
  assert(!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|ofReduceBool|ofReduceNat)\b/u.test(source),
    'Review forbidden proof shortcut or postulate in ' + name);
  for (const m of source.matchAll(/^import\s+(PlanarTiling(?:\.[A-Za-z0-9_]+)*)\b/gm)) {
    visit(m[1]);
  }
  visiting.delete(name);
  seen.add(name);
}
visit(lib);
for (const name of sources.keys()) assert(seen.has(name), 'Unreachable module ' + name);

const names = file => Array.from(read(file).matchAll(/^#print axioms (\S+)/gm), m => m[1]);
const list = names('Audit.lean');
const entries = new Set(list);
assert(entries.size > 0 && entries.size === list.length, 'Empty or duplicated audit list');
for (const n of names('MainAudit.lean')) assert(entries.has(n), 'Missing audit for ' + n);
for (const n of ['theorem1', 'theorem2', 'theorem1_sum', 'theorem2_sum']) {
  assert(entries.has('PlanarTiling.Paper.' + n), 'Main theorem missing from audit');
}
const manifest = JSON.parse(read('lake-manifest.json'));
const mathlib = manifest.packages.find(p => p.name === 'mathlib');
assert(mathlib && mathlib.type === 'git' && !mathlib.inherited);
assert(read('lakefile.toml').includes('rev = "' + mathlib.rev + '"'));
for (const p of manifest.packages) {
  assert(p.type === 'git' && /^[0-9a-f]{40}$/.test(p.rev), 'Unpinned package ' + p.name);
}
console.log('Root-reachable Lean modules:', seen.size);
console.log('Named theorem checks:', entries.size);
console.log('Locked package revisions:', manifest.packages.length);
console.log('Source and import checks passed.');
