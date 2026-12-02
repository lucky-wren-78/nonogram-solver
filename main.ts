// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Strategy (written from scratch for this entry):
//   1. Exact line solving to a fixed point: for every row/column, a
//      forward/backward DP over the block placements finds the cells that
//      every consistent placement agrees on. Lines are re-solved only when
//      a crossing line changed (dirty flags), so propagation is cheap.
//   2. Search: when propagation stalls, branch on the line with the fewest
//      consistent placements (placements are enumerated, capped) and try
//      each placement in turn, propagating after each one. If no line has
//      few placements, branch on a single cell of the line with the fewest
//      unknown cells. Depth-first, deterministic order, no clock, no
//      randomness: the same input always produces the same bytes.
//   3. Work budgets are counted in search nodes (never wall time), so the
//      two graded executions agree byte for byte. A puzzle whose budget is
//      exhausted is answered with its best partial grid (unknowns empty),
//      which is a valid answer, and the solver moves on to the next puzzle.
//
// A set holds 10 puzzles of mixed sizes (15..70 a side) and one 60 s wall
// budget for the whole set; the budgets below keep a full practice run
// well inside that on one CPU.
//
// Usage: node main.ts  (reads /input, writes /output; or set
// MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR, as the kit's starter does.)

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Cell values in a grid (Int8Array, row-major).
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.split(' ').map(Number);
  const clue = (l: string | undefined): number[] => {
    const t = (l ?? '').trim();
    return t === '' || t === '0' ? [] : t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < height!; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width!; x++) cols.push(clue(lines[1 + height! + x]));
  return { width: width!, height: height!, rows, cols };
}

function gridText(p: Puzzle, grid: Int8Array): string {
  const out: string[] = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

// ---------------------------------------------------------------------------
// Exact line solving.
//
// solveLine(line, clue, out): every placement of the blocks consistent with
// the known cells is weighed; `out` gets the cells all placements agree on.
// Returns false when no placement fits (contradiction).
//
// DP tables, all flat:
//   fwd[j*(L+1)+i] = the first j blocks fit inside line[0..i)
//   bwd[j*(L+2)+i] = blocks j..k-1 fit inside line[i..L)
// A cell may be empty when some split (j blocks before it, the rest after)
// fits around it; it may be filled when some block placed over it fits on
// both sides. A cell that can be neither contradicts the line.
// ---------------------------------------------------------------------------

class LineSolver {
  private fwd = new Uint8Array(0);
  private bwd = new Uint8Array(0);
  private preEmpty = new Int32Array(0);
  private preFilled = new Int32Array(0);
  private canEmpty = new Uint8Array(0);
  private fillMark = new Int32Array(0);

  private ensure(L: number, k: number): void {
    const needF = (k + 1) * (L + 1);
    const needB = (k + 1) * (L + 2);
    if (this.fwd.length < needF) this.fwd = new Uint8Array(needF);
    if (this.bwd.length < needB) this.bwd = new Uint8Array(needB);
    if (this.preEmpty.length < L + 1) {
      this.preEmpty = new Int32Array(L + 1);
      this.preFilled = new Int32Array(L + 1);
    }
    if (this.canEmpty.length < L) this.canEmpty = new Uint8Array(L);
    if (this.fillMark.length < L + 1) this.fillMark = new Int32Array(L + 1);
  }

  // Forward/backward placement tables for `line` against `clue`, or null
  // when no placement fits. Kept on `this` as scratch for solveLine and
  // viableStarts; callers must use them before the next tables() call.
  private tables(line: Int8Array, clue: number[]): { L: number; k: number } | null {
    const L = line.length;
    const k = clue.length;
    this.ensure(L, k);
    const fwd = this.fwd;
    const bwd = this.bwd;
    // The DP writes every cell it reads except the fwd[*][0] column and
    // the bwd[*][L] column, which stay 0; the scratch arrays are reused
    // across calls, so they must be cleared first or stale 1s from an
    // earlier line leak in and make an unsatisfiable line look satisfiable.
    fwd.fill(0, 0, (k + 1) * (L + 1));
    bwd.fill(0, 0, (k + 1) * (L + 2));
    const W1 = L + 1;
    const W2 = L + 2;
    const preEmpty = this.preEmpty;
    const preFilled = this.preFilled;
    preEmpty[0] = 0;
    preFilled[0] = 0;
    for (let i = 0; i < L; i++) {
      preEmpty[i + 1] = preEmpty[i] + (line[i] === EMPTY ? 1 : 0);
      preFilled[i + 1] = preFilled[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a: number, b: number): boolean => preEmpty[b] - preEmpty[a] === 0;
    const noFilled = (a: number, b: number): boolean => preFilled[b] - preFilled[a] === 0;

    // Forward: fwd[j][i] = the first j blocks fit inside line[0..i).
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1]!;
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return null;

    // Backward: bwd[j][i] = blocks j..k-1 fit inside line[i..L).
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j]!;
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    return { L, k };
  }

  // For each block, the start positions that can belong to some consistent
  // placement (left and right sides both feasible per the DP tables), or
  // null when no placement fits. A placement built only from these starts,
  // in order with a separator between blocks, is always consistent, so
  // enumerating them never explores a dead end.
  viableStarts(line: Int8Array, clue: number[]): number[][] | null {
    const t = this.tables(line, clue);
    if (!t) return null;
    const { L, k } = t;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const W1 = L + 1;
    const W2 = L + 2;
    const starts: number[][] = [];
    for (let j = 0; j < k; j++) {
      const len = clue[j]!;
      const list: number[] = [];
      for (let s = 0; s + len <= L; s++) {
        let bad = false;
        for (let i = s; i < s + len; i++) {
          if (line[i] === EMPTY) {
            bad = true;
            break;
          }
        }
        if (bad) continue;
        const left =
          j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1
            ? bwd[k * W2 + e] === 1
            : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        list.push(s);
      }
      starts.push(list);
    }
    return starts;
  }

  solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
    const t = this.tables(line, clue);
    if (!t) return false;
    const { L, k } = t;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const W1 = L + 1;
    const W2 = L + 2;
    const canEmpty = this.canEmpty;
    const fillMark = this.fillMark;
    canEmpty.fill(0, 0, L);
    fillMark.fill(0, 0, L + 1);
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    for (let j = 0; j < k; j++) {
      const len = clue[j]!;
      for (let s = 0; s + len <= L; s++) {
        let bad = false;
        for (let i = s; i < s + len; i++) {
          if (line[i] === EMPTY) {
            bad = true;
            break;
          }
        }
        if (bad) continue;
        const left =
          j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1
            ? bwd[k * W2 + e] === 1
            : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }
}

// ---------------------------------------------------------------------------
// Propagation to a fixed point over the whole grid.
// Returns 'solved' | 'stuck' | 'contradiction'. `budget` counts line solves;
// hitting it stops with 'stuck' (deterministic, clock-free).
// ---------------------------------------------------------------------------

type PropStatus = 'solved' | 'stuck' | 'contradiction';

class Propagator {
  ls = new LineSolver();
  private rowBuf: Int8Array;
  private rowOut: Int8Array;
  private colBuf: Int8Array;
  private colOut: Int8Array;
  private rowDirty: Uint8Array;
  private colDirty: Uint8Array;
  private p: Puzzle;
  private grid: Int8Array;

  constructor(p: Puzzle, grid: Int8Array) {
    this.p = p;
    this.grid = grid;
    this.rowBuf = new Int8Array(p.width);
    this.rowOut = new Int8Array(p.width);
    this.colBuf = new Int8Array(p.height);
    this.colOut = new Int8Array(p.height);
    this.rowDirty = new Uint8Array(p.height);
    this.colDirty = new Uint8Array(p.width);
  }

  // Propagate to a fixed point. When `seedRows`/`seedCols` are given, only
  // those lines start dirty (a child node of the search: only the lines
  // crossing the cells the branch changed can move); otherwise every line
  // starts dirty. `budget` counts line solves; hitting it stops with
  // 'stuck' (deterministic, clock-free).
  propagate(
    budget: { n: number },
    seedRows: Uint8Array | null = null,
    seedCols: Uint8Array | null = null,
  ): PropStatus {
    const { width: W, height: H, rows, cols } = this.p;
    const grid = this.grid;
    if (seedRows) this.rowDirty.set(seedRows);
    else this.rowDirty.fill(1);
    if (seedCols) this.colDirty.set(seedCols);
    else this.colDirty.fill(1);
    for (;;) {
      let moved = false;
      for (let y = 0; y < H; y++) {
        if (!this.rowDirty[y]) continue;
        this.rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          const v = grid[y * W + x]!;
          this.rowBuf[x] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (--budget.n < 0) return 'stuck';
        if (!this.ls.solveLine(this.rowBuf, rows[y]!, this.rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x]!;
            this.colDirty[x] = 1;
            moved = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!this.colDirty[x]) continue;
        this.colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          const v = grid[y * W + x]!;
          this.colBuf[y] = v;
          if (v === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (--budget.n < 0) return 'stuck';
        if (!this.ls.solveLine(this.colBuf, cols[x]!, this.colOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y]!;
            this.rowDirty[y] = 1;
            moved = true;
          }
        }
      }
      if (!moved) break;
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return verify(this.p, grid) ? 'solved' : 'contradiction';
  }
}

function verify(p: Puzzle, grid: Int8Array): boolean {
  const { width: W, height: H } = p;
  const lineClue = (get: (i: number) => number, n: number): number[] => {
    const out: number[] = [];
    let run = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a: number[], b: number[]): boolean =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue((x) => grid[y * W + x]!, W), p.rows[y]!)) return false;
  }
  for (let x = 0; x < W; x++) {
    if (!same(lineClue((y) => grid[y * W + x]!, H), p.cols[x]!)) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Probing: line solving, then trial-and-error on the unknown cells.
//
// For each unknown cell both values are tried with propagation on a copy:
//   - one side solved: adopt that grid, done;
//   - both sides contradict: the puzzle (as constrained so far) is dead;
//   - one side contradicts: adopt the other side's grid, which holds
//     everything that trial settled;
//   - neither contradicts: the cells both trials agree on are fixed and
//     the grid is re-propagated.
// Passes repeat until a full pass moves nothing. Consumes `budget` line
// solves; hitting it stops with 'stuck' (deterministic, clock-free).
// Probing is what cracks the mid-size puzzles: line solving alone leaves
// them untouched, and plain backtracking wanders. It is only used where it
// pays (see solvePuzzle): on the largest puzzles a full probe pass costs
// seconds and settles almost nothing.
// ---------------------------------------------------------------------------

function probe(
  p: Puzzle,
  grid: Int8Array,
  budget: { n: number },
  seedRows: Uint8Array | null = null,
  seedCols: Uint8Array | null = null,
): PropStatus {
  const { width: W, height: H } = p;
  let r = new Propagator(p, grid).propagate(budget, seedRows, seedCols);
  if (r !== 'stuck' || budget.n <= 0) return r;
  const trial = (cell: number, value: number): { grid: Int8Array; status: PropStatus } => {
    const g = grid.slice();
    g[cell] = value;
    const sr = new Uint8Array(H);
    const sc = new Uint8Array(W);
    sr[(cell / W) | 0] = 1;
    sc[cell % W] = 1;
    const status = new Propagator(p, g).propagate(budget, sr, sc);
    return { grid: g, status };
  };
  for (let moved = true; moved; ) {
    moved = false;
    for (let cell = 0; cell < grid.length; cell++) {
      if (grid[cell] !== UNKNOWN) continue;
      if (budget.n <= 0) return 'stuck';
      const a = trial(cell, FILLED);
      if (a.status === 'solved') {
        grid.set(a.grid);
        return 'solved';
      }
      const b = trial(cell, EMPTY);
      if (budget.n <= 0) return 'stuck';
      if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
      if (b.status === 'solved') {
        grid.set(b.grid);
        return 'solved';
      }
      if (a.status === 'contradiction') {
        grid.set(b.grid);
        moved = true;
        continue;
      }
      if (b.status === 'contradiction') {
        grid.set(a.grid);
        moved = true;
        continue;
      }
      let changed = false;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
          grid[i] = a.grid[i];
          changed = true;
        }
      }
      if (changed) {
        moved = true;
        r = new Propagator(p, grid).propagate(budget);
        if (r !== 'stuck') return r;
      }
    }
  }
  return 'stuck';
}

// ---------------------------------------------------------------------------
// Placement enumeration for one line (used to pick the branching line).
// A placement is the list of block start positions. Enumeration stops after
// `cap` placements; `count` reports how many were found (capped).
// ---------------------------------------------------------------------------

function enumeratePlacements(
  ls: LineSolver,
  line: Int8Array,
  clue: number[],
  cap: number,
): { count: number; complete: boolean; placements: number[][] } {
  const placements: number[][] = [];
  const k = clue.length;
  const starts = ls.viableStarts(line, clue);
  if (!starts) return { count: 0, complete: true, placements };
  // Prefix counts of FILLED cells: cells between two blocks are separators
  // and must hold no FILLED cell. The DP tables alone cannot see that for
  // a fixed prefix (a later block's left-feasibility may rely on moving an
  // earlier block), so the gap is checked explicitly at every step: a dead
  // end is then caught at the very next block instead of deep in the tree.
  const L = line.length;
  const preF = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
  const noFilled = (a: number, b: number): boolean => preF[b] - preF[a] === 0;
  let count = 0;
  let complete = true;
  const chosen = new Int32Array(k);
  const rec = (j: number, prevEnd: number): void => {
    if (count >= cap) {
      complete = false;
      return;
    }
    if (j === k) {
      if (!noFilled(prevEnd, L)) return;
      count++;
      placements.push(Array.from(chosen));
      return;
    }
    const len = clue[j]!;
    for (const st of starts[j]!) {
      if (st < prevEnd + (j === 0 ? 0 : 1)) continue;
      if (!noFilled(prevEnd, st)) continue;
      chosen[j] = st;
      rec(j + 1, st + len);
      if (count >= cap) {
        complete = false;
        return;
      }
    }
  };
  rec(0, 0);
  return { count, complete, placements };
}

// ---------------------------------------------------------------------------
// Search: propagate, then branch on the line with the fewest placements.
// `nodes` counts DFS visits; exceeding it aborts with null (deterministic).
// ---------------------------------------------------------------------------

const PLACEMENT_CAP = 8;

function pickBranchLine(p: Puzzle, grid: Int8Array, ls: LineSolver): { isRow: boolean; index: number; placements: number[][] } | null {
  const { width: W, height: H } = p;
  let best: { isRow: boolean; index: number; placements: number[][] } | null = null;
  let bestCount = Infinity;
  const line = new Int8Array(Math.max(W, H));
  for (let y = 0; y < H; y++) {
    let unknown = 0;
    for (let x = 0; x < W; x++) {
      line[x] = grid[y * W + x]!;
      if (line[x] === UNKNOWN) unknown++;
    }
    if (unknown === 0) continue;
    const sub = line.subarray(0, W);
    const { count, complete, placements } = enumeratePlacements(ls, sub, p.rows[y]!, PLACEMENT_CAP + 1);
    // Branch only on a line whose placements were enumerated completely:
    // a capped list would silently drop placements the solution needs.
    if (complete && count >= 2 && count < bestCount) {
      bestCount = count;
      best = { isRow: true, index: y, placements };
      if (count === 2) return best;
    }
  }
  for (let x = 0; x < W; x++) {
    let unknown = 0;
    for (let y = 0; y < H; y++) {
      line[y] = grid[y * W + x]!;
      if (line[y] === UNKNOWN) unknown++;
    }
    if (unknown === 0) continue;
    const sub = line.subarray(0, H);
    const { count, complete, placements } = enumeratePlacements(ls, sub, p.cols[x]!, PLACEMENT_CAP + 1);
    if (complete && count >= 2 && count < bestCount) {
      bestCount = count;
      best = { isRow: false, index: x, placements };
      if (count === 2) return best;
    }
  }
  return best;
}

function pickBranchCell(p: Puzzle, grid: Int8Array): number {
  const { width: W, height: H } = p;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// Applies a placement to a line of the grid and returns the lines that
// cross a cell it changed, so the child node's propagation can start
// dirty only there. A placement never overwrites a known cell with a
// different value (it was enumerated against the line's known cells), so
// only UNKNOWN cells change.
function applyPlacement(
  grid: Int8Array,
  p: Puzzle,
  isRow: boolean,
  index: number,
  starts: number[],
  clue: number[],
): { rows: number[]; cols: number[] } {
  const { width: W } = p;
  const L = isRow ? W : p.height;
  const line = new Int8Array(L);
  for (let i = 0; i < L; i++) line[i] = EMPTY;
  for (let j = 0; j < clue.length; j++) {
    for (let i = starts[j]!; i < starts[j]! + clue[j]!; i++) line[i] = FILLED;
  }
  const rows: number[] = [];
  const cols: number[] = [];
  if (isRow) {
    for (let x = 0; x < W; x++) {
      if (grid[index * W + x] !== line[x]) {
        grid[index * W + x] = line[x]!;
        cols.push(x);
      }
    }
  } else {
    for (let y = 0; y < p.height; y++) {
      if (grid[y * W + index] !== line[y]) {
        grid[y * W + index] = line[y]!;
        rows.push(y);
      }
    }
  }
  return { rows, cols };
}

function search(
  p: Puzzle,
  start: Int8Array,
  nodes: { n: number },
  lineBudget: { n: number },
  probing: boolean,
): Int8Array | null {
  const visit = (
    grid: Int8Array,
    seedRows: Uint8Array | null = null,
    seedCols: Uint8Array | null = null,
  ): Int8Array | null => {
    if (--nodes.n < 0) return null;
    const prop = new Propagator(p, grid);
    // Settle the node: probing (trial-and-error on the unknown cells)
    // where it pays, plain line solving where it does not.
    const status = probing
      ? probe(p, grid, lineBudget, seedRows, seedCols)
      : prop.propagate(lineBudget, seedRows, seedCols);
    if (status === 'contradiction') return null;
    if (status === 'solved') return grid;
    const branch = pickBranchLine(p, grid, prop.ls);
    if (branch) {
      const clue = branch.isRow ? p.rows[branch.index]! : p.cols[branch.index]!;
      for (const starts of branch.placements) {
        const g = grid.slice();
        const changed = applyPlacement(g, p, branch.isRow, branch.index, starts, clue);
        // The branched line itself is fully set; only the crossing lines
        // of the cells it changed can move.
        const sr = new Uint8Array(p.height);
        const sc = new Uint8Array(p.width);
        if (branch.isRow) {
          for (const x of changed.cols) sc[x] = 1;
        } else {
          for (const y of changed.rows) sr[y] = 1;
        }
        const r = visit(g, sr, sc);
        if (r) return r;
        if (nodes.n < 0) return null;
      }
      return null;
    }
    const cell = pickBranchCell(p, grid);
    if (cell < 0) return null;
    const sr = new Uint8Array(p.height);
    const sc = new Uint8Array(p.width);
    sr[(cell / p.width) | 0] = 1;
    sc[cell % p.width] = 1;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const r = visit(g, sr, sc);
      if (r) return r;
      if (nodes.n < 0) return null;
    }
    return null;
  };
  return visit(start);
}

// Node budget per puzzle, by size (deterministic work budget, no clock).
// The whole set shares one 60 s wall budget, and the grader's sandbox can
// run slower than this machine, so the budgets are sized to keep a full
// run near 20 s locally: the small and mid-size puzzles solve in a handful
// of nodes once probing runs, and the largest ones are near-unsolvable by
// search at this size, so they get a bounded attempt instead of the wall.
function nodeBudget(p: Puzzle): number {
  const side = Math.max(p.width, p.height);
  if (side <= 30) return 4000;
  if (side <= 50) return 20000;
  return 700;
}

function solvePuzzle(p: Puzzle): Int8Array {
  const grid = new Int8Array(p.width * p.height);
  // Probing pays on the small and mid-size puzzles and costs seconds for
  // almost nothing on the largest ones, so it is switched on by size.
  // One shared line-solve budget covers the fast path and the search, so
  // the work (and therefore the output) never depends on the clock.
  const probing = Math.max(p.width, p.height) <= 50;
  const budget = { n: 4000000 };
  const status = probing
    ? probe(p, grid, budget)
    : new Propagator(p, grid).propagate(budget);
  if (status === 'solved') return grid;
  if (status === 'contradiction') return grid;
  const solved = search(p, grid, { n: nodeBudget(p) }, budget, probing);
  if (solved) return solved;
  // Budget exhausted (or search failed): return the propagated partial grid;
  // unknown cells are written as empty by gridText, a valid 0-point answer.
  return grid;
}

// ---------------------------------------------------------------------------
// Main: one run answers every instance in /input, in sorted id order.
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
