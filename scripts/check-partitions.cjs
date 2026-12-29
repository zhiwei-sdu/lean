'use strict';

// Deterministic finite checks for Section 2 and Appendix A, Lemma 2.1.
// Run with Node.js: node scripts/check-partitions.cjs
// No packages or input files are required. All arithmetic is on small integers.
// This is an independent exhaustive check, outside the Lean kernel.

const assert = require('node:assert/strict');
const alternate = process.argv.includes('--alternate');
const k = 9 * 25 * 49;
const N = 6 * k;
const D = 2 * k;

function mod(n, p) {
  return ((n % p) + p) % p;
}

function centered(n, p) {
  const h = (p - 1) / 2;
  return mod(n + h, p) - h;
}

// Table 1 and the cells c, before moving part of the column at N.
function columns(t) {
  const cells = new Map();
  const residues = Array(14).fill(0);
  const seen = new Set();
  const bases = new Set();
  let pairs = 0;
  for (let b = 0; b < 4 * k; b += 4) {
    const valid = t === 0
      ? b % 3 === 0 && b % 5 === 0 && b % 49 < 7
      : b % 9 < 3 && b % 25 < 5 && b % 7 === 0;
    if (!valid) continue;
    bases.add(b % k);
    const pair = [];
    for (const d of [0, 1 + t]) {
      const n = b === 0 && d === 2 ? N : b + d * k;
      assert(n <= N && !cells.has(n));
      assert.equal(n % k, b % k);
      assert.equal(n % 4, d);
      seen.add((n % 4) * k + n % k);
      const parity = Number(n % 4 === 0);
      let c = (t * n) % k;
      if (c % 2 !== parity) c += k;
      assert(c >= 0 && c < D);
      assert.equal(c % 2, parity);
      assert.equal(c % k, (t * n) % k);
      cells.set(n, c);
      pair.push(c);
      residues[n % 14]++;
    }
    assert.equal(Math.abs(pair[0] - pair[1]), k);
    pairs++;
  }
  assert.equal(pairs, 105);
  assert.equal(bases.size, 105);
  assert.equal(cells.size, 210);
  assert.equal(seen.size, 210);
  assert.deepEqual(residues, t === 0 ? Array(14).fill(15) : [210, ...Array(13).fill(0)]);
  assert.equal(cells.get(0), k);
  console.log(`S${t}: ${pairs} pairs, ${cells.size} columns, mod 14 = [${residues}]`);
  return cells;
}

const S0 = columns(0);
const S1 = columns(1);
assert.deepEqual([...S0.keys()].filter(n => S1.has(n)), [0]);
assert.equal(S1.get(N), 0);
assert.equal(S0.size + S1.size - 1 + 1, 420); // Merge at 0 and split at N.
assert.equal(D, 105 * S0.size);
assert.equal(k % 14, 7);
assert.equal((k + 1) % 14, 8);
console.log(`k = ${k}, N = ${N}, D = ${D}. All 210 pairs checked.`);

// Encode r = (r3, r5) by 5*r3 + r5. Label 0 is zero, 1 and 2
// are reserved. Assign 3,...,14 in pairs ordered by (epsilon, |ell|).
// For ell != 0 use the first seven and last seven ordinary cells
// in row-major order. For ell = 0 the omitted cell is skipped by the caller.
function label(epsilon, ell, i, j, ip) {
  const z = 2 - epsilon;
  if (ell === 0) return i !== ip && j !== 0 ? z : 0;
  const cell = 5 * i + j;
  if (cell === 0) return z;
  return 3 + 6 * epsilon + 2 * (Math.abs(ell) - 1) + Number(cell > 7);
}

// T0 projects away H3 x H5, so a reduced output is (omega, rho(X), Y).
// T1 projects away H2 x H7, so a reduced output is (omega mod 2, X, Y mod 7).
// Every translate and the target contain entire fibers of these projections.
// The multiplicity on a reduced output is therefore the exact multiplicity
// at each of its 15 (T0) or 14 (T1) lifts.
const size0 = 4 * 15 * 49;
const size1 = 2 * 9 * 25 * 7;
const T0 = new Uint8Array(49 * size0); // Reused for each fixed u'.
const T1 = new Uint8Array(k * size1);
const d0 = new Int8Array(size0).fill(-1);
const xi1 = new Int8Array(size1).fill(-1);
let triples = 0;
let covered0 = 0;
let covered1 = 0;

function mark(table, offset, output, witness, value) {
  if (table[offset + output] !== 0) {
    throw new Error(`Repeated output ${output} at row offset ${offset}`);
  }
  table[offset + output] = 1;
  if (witness[output] !== -1 && witness[output] !== value) {
    throw new Error(`Row-dependent witness at output ${output}`);
  }
  witness[output] = value;
}

// Enter one triple in both tables. The witness arrays persist across all rows.
// In T1, checking xi suffices since d = omega - xi (mod 4) for either lift
// of omega mod 2. In T0 we check d directly.
function enter(xi, ap, bp, vp, a, b, v, r, ell) {
  const x3 = mod(ap - a, 9);
  const x5 = mod(bp - b, 25);
  const y = mod(vp - v, 49);
  assert.equal(5 * (x3 % 3) + x5 % 5, r);
  assert.equal(y % 7, mod(ell, 7));
  assert(x3 !== 0 || x5 !== 0 || y !== 0);
  triples++;
  for (let d = 0; d < 2; d++) {
    const omega = (xi + d) % 4;
    for (let l7 = 0; l7 < 7; l7++) {
      const output = (omega * 15 + r) * 49 + (y + l7) % 49;
      mark(T0, vp * size0, output, d0, d);
    }
  }
  const row1 = (25 * a + b) * 49 + v;
  for (let l3 = 0; l3 < 3; l3++) {
    for (let l5 = 0; l5 < 5; l5++) {
      const X3 = (x3 + l3) % 9;
      const X5 = (x5 + l5) % 25;
      const output = (((xi % 2) * 9 + X3) * 25 + X5) * 7 + y % 7;
      mark(T1, row1 * size1, output, xi1, xi);
    }
  }
}

// The default assignment is Cell.slot in PlanarTiling/TableCells.lean.
// With --alternate, use increasing lexicographic order of (ell,i,j)
// within each fixed (xi,r) instead. Both choices are independent of v.
function slot(e, ell, i, j, ip, jp) {
  if (ell !== 0) {
    const position = 5 * i + j;
    return position === 0 ? Math.abs(ell) - 1 : (position - 1) % 7;
  }
  if (ip !== i) return j !== 0 ? j + 2 : 1 + 3 * e;
  return 1 + 3 * e + Math.abs(centered(jp - j, 5));
}
console.log('Slot assignment:', alternate ? 'lexicographic' : 'Lean Cell.slot');
function fill(ap, bp) {
  const ip = Math.floor(ap / 3);
  const jp = Math.floor(bp / 5);
  const count = new Uint8Array(4 * 15);
  T0.fill(0);
  for (let e = 0; e < 2; e++) {
    for (let ell = -3; ell <= 3; ell++) {
      for (let i = 0; i < 3; i++) {
        for (let j = 0; j < 5; j++) {
          const first = ell || centered(ip - i, 3) || centered(jp - j, 5);
          if (first === 0) continue;
          const xi = e + 2 * Number(first < 0);
          const r = label(e, ell, i, j, ip);
          const a = 3 * i + mod(ap - Math.floor(r / 5), 3);
          const b = 5 * j + mod(bp - r % 5, 5);
          const sequential = count[xi * 15 + r]++ + (r === 0 ? 1 + 3 * e : 0);
          const f = alternate ? sequential : slot(e, ell, i, j, ip, jp);
          assert(f >= 0 && f < 7);
          for (let v = 0; v < 49; v++) {
            const vp = r === 0 ? (v + 7 * f) % 49 : mod(v + ell, 7) + 7 * f;
            enter(xi, ap, bp, vp, a, b, v, r, ell);
          }
        }
      }
    }
  }
  for (let xi = 0; xi < 4; xi++) {
    const e = xi % 2;
    for (let r = 0; r < 15; r++) {
      const assigned = r === 2 - e || (r >= 3 && Math.floor((r - 3) / 6) === e);
      assert.equal(count[xi * 15 + r], r === 0 ? 3 : (assigned ? 7 : 0));
    }
  }
  // F0 corresponds exactly to rho(X) = 0 and Y < 7.
  for (let vp = 0; vp < 49; vp++) {
    for (let p = 0; p < size0; p++) {
      const expected = Number(p % (15 * 49) >= 7);
      assert.equal(T0[vp * size0 + p], expected);
      covered0 += expected;
    }
  }
}

for (let ap = 0; ap < 9; ap++) {
  for (let bp = 0; bp < 25; bp++) fill(ap, bp);
}

// F1 corresponds exactly to X3 < 3, X5 < 5 and Y = 0 (mod 7).
for (let row = 0; row < k; row++) {
  for (let p = 0; p < size1; p++) {
    const y7 = p % 7;
    const X5 = Math.floor(p / 7) % 25;
    const X3 = Math.floor(p / (7 * 25)) % 9;
    const expected = Number(y7 !== 0 || X5 >= 5 || X3 >= 3);
    assert.equal(T1[row * size1 + p], expected);
    covered1 += expected;
  }
}

assert.equal(triples, 2293200);
assert.equal(covered0 * 15, k * 4 * (k - 105));
assert.equal(covered1 * 14, k * 4 * (k - 105));
console.log(`Lemma 2.1: ${triples} triples, ${k} rows per table.`);
console.log(`T0: ${covered0} occupied of ${k * size0} reduced outputs.`);
console.log(`T1: ${covered1} occupied of ${k * size1} reduced outputs.`);
console.log('PASS: both partitions and row independence of d.');
