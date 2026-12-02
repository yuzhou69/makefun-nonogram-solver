# Nonogram solver

A nonogram (paint-by-numbers) solver written for make.fun's
"Build the best nonogram solver, 2 December 2026" bounty. `main.ts` is the
whole entry: it reads every instance in `MAKEFUN_INPUT_DIR` (default
`/input`) — `<id>/puzzle.txt` with the width and height, then the row clues,
then the column clues — and writes `<id>/solution.txt` in `MAKEFUN_OUTPUT_DIR`
(default `/output`), one line a row, `#` for a filled cell and `.` for an
empty one.

## How it solves

1. **Exact line solving.** For each row and column, a forward/backward
   automaton DP over the line's block placements computes the cells that take
   the same value in every placement consistent with the clues and the cells
   already known, plus the number of placements left.
2. **Propagation** of those deductions across rows and columns to a fixed
   point.
3. **Probing.** Each unknown cell is tentatively set to each value on a copy
   and propagated: a value that contradicts is disproved, and any cell both
   outcomes agree on is forced. Probing repeats to a fixed point.
4. **Search.** Whatever is still open goes to a depth-first search branching
   on the cell whose row and column are jointly most constrained, with
   incremental propagation from that cell's two lines. The search runs only
   when the puzzle is already mostly determined; a wide-open grid keeps its
   propagated partial answer instead of stalling the set.

Every budget is counted in work (propagations, branch nodes), never by the
clock, and every choice is made in a fixed order, so two runs of the program
write byte-identical output. A format-valid fallback grid is written for
every instance before solving starts, and each solved grid replaces its
fallback as it is finished.

Zero dependencies: Node's built-in modules only.
