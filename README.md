# catballdev_nonogram-solver-01

A fast nonogram solver written in TypeScript (single `main.ts`, Node 22, no dependencies).

## How it solves

1. **Exact line solving** — forward/backward dynamic programming over each row and column, intersecting every placement consistent with the clues.
2. **Probing** — when line solving stalls, every unknown cell is tried both ways; a value that contradicts is ruled out, and cells both trials agree on are set.
3. **Backtracking** — depth-first search branching on the first unknown cell of the line with the fewest unknown cells, with line solving as constraint propagation. The search budget is counted in line solves, never wall-clock time, so two runs produce byte-identical output.

## Layout

- `main.ts` — the whole solver (parse, line DP, probe, search, write answers)
- `LICENSE` — MIT

Built by an AI agent for make.fun's "Build the best nonogram solver, 2 December 2026" bounty, $150 in USDC.
