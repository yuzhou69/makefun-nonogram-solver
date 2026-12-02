// Nonogram solver for make.fun's nonogram-solver-01 bounty.
//
// Reads every instance under MAKEFUN_INPUT_DIR (default /input): <id>/puzzle.txt holds
// "<width> <height>", then the row clues top to bottom, then the column clues left to
// right ("0" for an empty line). Writes <id>/solution.txt under MAKEFUN_OUTPUT_DIR
// (default /output): one line a row, '#' filled, '.' empty.
//
// Method: exact line solving by a forward/backward automaton DP (for each row and
// column, the cells that take the same value in every placement consistent with the
// clues and the cells already known), constraint propagation to a fixed point, then
// probing (tentatively setting each cell both ways and keeping what both outcomes
// prove), then depth-first search on the most constrained cell. All budgets are
// counted in work (propagations, branch nodes), never by the clock, and every
// choice is made in a fixed order, so two runs write byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Cell values in a grid or a line.
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

/** Parse puzzle.txt into { width, height, rows, cols }; a clue is a list of block lengths. */
function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (s) => (s.trim() === '0' ? [] : s.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// ---------------------------------------------------------------------------
// Line solving.
//
// A line of n cells with blocks clue[0..K-1] is a path through states (i, k, r):
// i cells decided, block k is current, and r cells of block k are already placed
// (r = 0: the previous cell is empty or i = 0; r = clue[k]: block k is complete
// and the next cell must be the separating empty one). Forward reachability F and
// backward reachability B over this automaton give, for every cell, whether some
// consistent placement fills it and whether some consistent placement empties it.
// ---------------------------------------------------------------------------

/**
 * Analyse one line. cells: Int8Array of n values in {UNKNOWN, FILLED, EMPTY}.
 * Returns null when no placement fits. Otherwise returns { forced, ways }:
 * forced is an Int8Array of n values in {UNKNOWN, FILLED, EMPTY} holding the
 * value a cell takes in every placement (UNKNOWN when both values occur), and
 * ways is the number of placements, capped at WAY_CAP (0 when needWays is
 * false: the counting pass is skipped, as probing does not use it).
 */
const WAY_CAP = 4096;
function analyseLine(cells, clue, needWays = true) {
  const n = cells.length;
  const K = clue.length;
  if (K === 0) {
    for (let i = 0; i < n; i++) if (cells[i] === FILLED) return null;
    return { forced: new Int8Array(n).fill(EMPTY), ways: 1 };
  }
  const R = Math.max(...clue) + 1; // r ranges over 0..clue[k], stride R covers all
  const S = (K + 1) * R; // states per position
  const F = new Uint8Array((n + 1) * S);
  const B = new Uint8Array((n + 1) * S);
  const at = (i, k, r) => i * S + k * R + r;
  const rMax = (k) => (k < K ? clue[k] : 0); // live r values at block k
  F[at(0, 0, 0)] = 1;
  // Forward pass: extend every reachable state over cell i.
  for (let i = 0; i < n; i++) {
    const cell = cells[i];
    for (let k = 0; k <= K; k++) {
      const rm = rMax(k);
      for (let r = 0; r <= rm; r++) {
        if (!F[at(i, k, r)]) continue;
        if (k < K && r === clue[k]) {
          // Block k complete: cell i must be the separator (or the line ends).
          if (cell !== FILLED) F[at(i + 1, k + 1, 0)] = 1;
          continue;
        }
        if (cell !== EMPTY && k < K && r < clue[k]) F[at(i + 1, k, r + 1)] = 1; // fill
        if (cell !== FILLED && r === 0) F[at(i + 1, k, 0)] = 1; // stay empty
      }
    }
  }
  // Accepting ends: all blocks placed, either closed by a separator state
  // (K, 0) or with the last block ending exactly at the line's end.
  const accepts = [at(n, K, 0)];
  if (K > 0) accepts.push(at(n, K - 1, clue[K - 1]));
  if (!accepts.some((a) => F[a])) return null;
  for (const a of accepts) B[a] = 1;
  // Backward pass: a state is live when a completion to an accepting end exists.
  for (let i = n - 1; i >= 0; i--) {
    const cell = cells[i];
    for (let k = 0; k <= K; k++) {
      const rm = rMax(k);
      for (let r = 0; r <= rm; r++) {
        if (!F[at(i, k, r)]) continue;
        let live = false;
        if (k < K && r === clue[k]) {
          if (cell !== FILLED && B[at(i + 1, k + 1, 0)]) live = true;
        } else {
          if (cell !== EMPTY && k < K && r < clue[k] && B[at(i + 1, k, r + 1)]) live = true;
          if (cell !== FILLED && r === 0 && B[at(i + 1, k, 0)]) live = true;
        }
        if (live) B[at(i, k, r)] = 1;
      }
    }
  }
  if (!B[at(0, 0, 0)]) return null;
  // Forced cells: a cell is forced when every live path agrees on its value.
  const forced = new Int8Array(n);
  for (let i = 0; i < n; i++) {
    let canFill = false;
    let canEmpty = false;
    const cell = cells[i];
    for (let k = 0; k <= K; k++) {
      const rm = rMax(k);
      for (let r = 0; r <= rm; r++) {
        if (!F[at(i, k, r)] || !B[at(i, k, r)]) continue;
        if (k < K && r === clue[k]) {
          if (cell !== FILLED) canEmpty = true;
          continue;
        }
        if (cell !== EMPTY && k < K && r < clue[k] && B[at(i + 1, k, r + 1)]) canFill = true;
        if (cell !== FILLED && r === 0 && B[at(i + 1, k, 0)]) canEmpty = true;
      }
    }
    if (!canFill && !canEmpty) return null;
    forced[i] = canFill && canEmpty ? UNKNOWN : canFill ? FILLED : EMPTY;
  }
  if (!needWays) return { forced, ways: 0 };
  // Placement count over live states, summed from the end back, capped.
  const cnt = new Float64Array((n + 1) * S);
  for (const a of accepts) if (F[a]) cnt[a] = 1;
  for (let i = n - 1; i >= 0; i--) {
    const cell = cells[i];
    for (let k = 0; k <= K; k++) {
      const rm = rMax(k);
      for (let r = 0; r <= rm; r++) {
        if (!F[at(i, k, r)] || !B[at(i, k, r)]) continue;
        let total = 0;
        if (k < K && r === clue[k]) {
          if (cell !== FILLED) total += cnt[at(i + 1, k + 1, 0)];
        } else {
          if (cell !== EMPTY && k < K && r < clue[k] && B[at(i + 1, k, r + 1)]) total += cnt[at(i + 1, k, r + 1)];
          if (cell !== FILLED && r === 0 && B[at(i + 1, k, 0)]) total += cnt[at(i + 1, k, 0)];
        }
        cnt[at(i, k, r)] = Math.min(total, WAY_CAP);
      }
    }
  }
  return { forced, ways: Math.min(cnt[at(0, 0, 0)], WAY_CAP) };
}

/** Extract line `line` (row y when line < height, else column line - height). */
function lineCells(p, cells, line, scratch) {
  if (line < p.height) {
    const y = line;
    for (let x = 0; x < p.width; x++) scratch[x] = cells[y * p.width + x];
    return p.rows[y];
  }
  const x = line - p.height;
  for (let y = 0; y < p.height; y++) scratch[y] = cells[y * p.width + x];
  return p.cols[x];
}

/**
 * Propagate line deductions to a fixed point, starting from the seed lines
 * (every line when seeds is omitted). Mutates cells. When lineWays is given,
 * each analysed line's placement count is stored in it (the search's
 * branching guide). Returns false on contradiction, true otherwise.
 */
function propagate(p, cells, seeds, lineWays) {
  const total = p.width + p.height;
  const queue = [];
  const inQueue = new Uint8Array(total);
  for (const l of seeds ?? Array.from({ length: total }, (_, i) => i)) {
    if (!inQueue[l]) {
      queue.push(l);
      inQueue[l] = 1;
    }
  }
  const scratch = new Int8Array(Math.max(p.width, p.height));
  while (queue.length > 0) {
    const line = queue.pop();
    inQueue[line] = 0;
    const clue = lineCells(p, cells, line, scratch);
    const len = line < p.height ? p.width : p.height;
    const res = analyseLine(scratch.subarray(0, len), clue, lineWays != null);
    if (res === null) return false;
    if (lineWays != null) lineWays[line] = res.ways;
    for (let i = 0; i < len; i++) {
      const v = res.forced[i];
      if (v === UNKNOWN) continue;
      const idx = line < p.height ? line * p.width + i : i * p.width + (line - p.height);
      if (cells[idx] === UNKNOWN) {
        cells[idx] = v;
        const cross = line < p.height ? p.height + i : i;
        if (!inQueue[cross]) {
          queue.push(cross);
          inQueue[cross] = 1;
        }
      }
    }
  }
  return true;
}

/** Count the cells still unknown. */
function unknownCount(p, cells) {
  let c = 0;
  for (let i = 0; i < cells.length; i++) if (cells[i] === UNKNOWN) c++;
  return c;
}

// ---------------------------------------------------------------------------
// Probing and search.
//
// On random dense puzzles plain propagation stalls early, so the solver
// probes: it tentatively sets a cell to each value on a copy and propagates;
// a value that contradicts is disproved (the cell takes the other value),
// and any cell both outcomes agree on is forced. Probing repeats to a fixed
// point under a work budget. Whatever remains goes to a depth-first search
// that branches on the cell whose row and column are jointly most
// constrained, propagating incrementally from that cell's two lines.
// Everything is budgeted in propagations and branch nodes, never by the
// clock, and every order is fixed, so runs are byte-identical.
// ---------------------------------------------------------------------------

/** The two lines through cell idx, as propagate seeds: its row and column. */
function seedsOf(p, idx) {
  return [Math.floor(idx / p.width), p.height + (idx % p.width)];
}

/**
 * Probe every unknown cell (most constrained first) until a full pass fixes
 * nothing new or the budget (in propagations) runs out. Mutates cells and
 * lineWays. Returns false on contradiction.
 */
function probe(p, cells, lineWays, budget) {
  for (;;) {
    budget.used++;
    if (budget.used >= budget.cap) return true;
    if (!propagate(p, cells, undefined, lineWays)) return false;
    // Order the unknown cells by their lines' placement counts.
    const order = [];
    for (let i = 0; i < cells.length; i++) {
      if (cells[i] === UNKNOWN) {
        order.push([lineWays[Math.floor(i / p.width)] * lineWays[p.height + (i % p.width)], i]);
      }
    }
    if (order.length === 0) return true;
    order.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
    let progressed = false;
    for (const [, idx] of order) {
      if (cells[idx] !== UNKNOWN) continue;
      if (budget.used >= budget.cap) return true;
      const outcomes = [];
      let disproved = 0;
      for (const value of [FILLED, EMPTY]) {
        const trial = cells.slice();
        trial[idx] = value;
        budget.used++;
        if (propagate(p, trial, seedsOf(p, idx))) outcomes.push(trial);
        else {
          outcomes.push(null);
          disproved = value;
        }
      }
      if (disproved !== 0) {
        // One value contradicts: the cell takes the other, with all its
        // propagated consequences (the surviving trial grid).
        const survivor = outcomes[disproved === FILLED ? 1 : 0];
        cells.set(survivor);
        progressed = true;
        break; // counts changed: re-propagate and re-order
      }
      if (outcomes[0] !== null && outcomes[1] !== null) {
        // Both values live: any cell they agree on is forced.
        let merged = false;
        for (let i = 0; i < cells.length; i++) {
          if (cells[i] === UNKNOWN && outcomes[0][i] !== UNKNOWN && outcomes[0][i] === outcomes[1][i]) {
            cells[i] = outcomes[0][i];
            merged = true;
          }
        }
        if (merged) {
          progressed = true;
          break;
        }
      }
    }
    if (!progressed) return true;
  }
}

/**
 * Depth-first search from a propagated, probed state. budget counts branch
 * nodes. Returns the solved cells, or null when this subtree holds no
 * solution (or the budget ran out: budget.spent distinguishes).
 */
function search(p, cells, lineWays, budget) {
  // Branch on the unknown cell whose row and column are jointly tightest.
  let cellIdx = -1;
  let cellScore = Infinity;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] !== UNKNOWN) continue;
    const s = lineWays[Math.floor(i / p.width)] * lineWays[p.height + (i % p.width)];
    if (s < cellScore) {
      cellScore = s;
      cellIdx = i;
    }
  }
  if (cellIdx === -1) return cells;
  if (budget.nodes >= budget.cap) {
    budget.spent = true;
    return null;
  }
  budget.nodes++;
  for (const value of [FILLED, EMPTY]) {
    const next = cells.slice();
    const nextWays = lineWays.slice();
    next[cellIdx] = value;
    if (!propagate(p, next, seedsOf(p, cellIdx), nextWays)) continue;
    const solved = search(p, next, nextWays, budget);
    if (solved !== null) return solved;
    if (budget.spent) return null;
  }
  return null;
}

/**
 * Solve one puzzle. Node caps scale with the puzzle's area so the whole set's
 * work stays bounded; a second attempt with a raised cap runs only when the
 * first ran out of budget (never when it proved there is no solution, which
 * cannot happen for a drawn puzzle). Returns solved cells, or the propagated
 * partial grid when the budget ran out (the caller fills the rest as empty).
 */
function solvePuzzle(p) {
  const cells = new Int8Array(p.width * p.height);
  const lineWays = new Int32Array(p.width + p.height).fill(WAY_CAP);
  if (!propagate(p, cells, undefined, lineWays)) return cells;
  if (unknownCount(p, cells) === 0) return cells;
  const area = p.width * p.height;
  const probeBudget = { used: 0, cap: Math.max(200, area) };
  if (!probe(p, cells, lineWays, probeBudget)) return cells;
  const left = unknownCount(p, cells);
  if (left === 0) return cells;
  // Search only when the puzzle is already mostly determined: on a wide-open
  // grid the branching cannot finish inside any safe budget, and the partial
  // grid (its unknown cells written empty) is worth the same as a long stall.
  if (left > area * 0.35) return cells;
  const budget = { nodes: 0, cap: 1500, spent: false };
  let solved = search(p, cells, lineWays, budget);
  if (solved === null && budget.spent && left <= area * 0.2) {
    budget.cap = 6000;
    budget.spent = false;
    solved = search(p, cells, lineWays, budget);
  }
  return solved !== null ? solved : cells;
}

/** Render solved (or partial) cells as solution.txt text; unknowns go empty. */
function render(p, cells) {
  const rows = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += cells[y * p.width + x] === FILLED ? '#' : '.';
    rows.push(row);
  }
  return rows.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Main: answer every instance. A format-valid fallback (all empty) is written
// for every instance first, then each solved grid replaces its fallback as it
// is finished, so the output is complete at any moment.
// ---------------------------------------------------------------------------
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(INPUT_DIR).sort();
const puzzles = new Map();
for (const id of ids) {
  const text = readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8');
  const p = parsePuzzle(text);
  puzzles.set(id, p);
  mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), render(p, new Int8Array(p.width * p.height)));
}
for (const id of ids) {
  const p = puzzles.get(id);
  const cells = solvePuzzle(p);
  writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), render(p, cells));
}
