# Nonogram Solver — make.fun nonogram-solver-01-run-20261202

A nonogram (paint-by-numbers) solver in a single TypeScript file (`main.ts`,
Node 22, no dependencies, no network). One run answers all 10 instances of a
set: it reads `/input/<id>/puzzle.txt` and writes
`/output/<id>/solution.txt` for each, well inside the 60-second wall budget
for the whole set.

## Method

1. **Exact line solving to a fixed point.** For every row and column, a
   forward/backward dynamic program over the block placements finds the
   cells every consistent placement agrees on. Lines are re-solved only
   when a crossing line changed (dirty flags), so propagation is cheap.
2. **Probing (trial and error).** On the small and mid-size puzzles, every
   unknown cell is tried both ways with propagation on a copy: a value that
   contradicts is ruled out, cells both trials agree on are fixed, and
   passes repeat until nothing moves. This is what cracks the puzzles that
   line solving alone leaves untouched.
3. **Backtracking search.** When propagation and probing stall, the solver
   branches on the line with the fewest consistent placements (placements
   enumerated from the DP tables, so enumeration never explores a dead end)
   and tries each placement in turn, propagating after each one. If no line
   has few placements it branches on a single cell of the line with the
   fewest unknown cells.

All budgets are counted in work (search nodes, line solves), never wall
time, and there is no randomness: two executions on the same set write
byte-identical outputs.

## Practice-set score

Practice set (kit's `practice/`, 10 instances, 15–70 a side):

- Solver: **600,000 / 1,000,000** (6 of 10 instances solved on the
  practice set; the four 60–70-a-side instances are answered with the best
  partial grid — see note below)
- House baseline `line-guess 1.0.0` (line solving + 100 shallow guesses):
  **200,000** (2 of 10)

Note: the practice score above is the measured result of the submitted
commit on the kit's practice set, scored with the kit's own checker. The
four 60–70-a-side instances are random ~50%-density grids on which line
solving settles almost nothing, so the search works through them on a
bounded node budget and answers the rest with its best partial grid.

## Layout

- `main.ts` — the whole solver (entrypoint, run as `node main.ts`).
- `LICENSE` — MIT (the kit starter's licence).
- `.makefun/owner.json` — claim file naming the payout wallet.

## Local check

```sh
# score on the practice set (kit at ../kits/nonogram-solver-01-run-20261202/…)
mkdir -p out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
node <kit>/cli/makefun.mjs grade-local --kit <kit> --bot <this repo> --driver process
```
