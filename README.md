# Mathebeweise

Lean 4 proofs, checked against Mathlib.

## A403080: perfect matchings with the maximum number of diagonal edges

**Theorem.** Take the `2n × 2n` grid graph and add the diagonal edges from `(i, j)` to `(i+1, j+1)`.
The number of perfect matchings that use exactly `2n(n−1)` diagonal edges is

- `n!²` if `n` is even,
- `(n−1)! · (n+1)!` if `n` is odd.

This proves the conjecture stated in [OEIS A403080](https://oeis.org/A403080) (Dawid Ryłko, 2 December 2026), which was listed there as verified for `n ≤ 10`. `2n(n−1)` is the largest possible number of diagonal edges, so the theorem counts the matchings that are "as diagonal as possible".

### Where to look

| File | Content |
|---|---|
| [`Mathebeweise/A403080/Defs.lean`](Mathebeweise/A403080/Defs.lean) | The board, the two kinds of edges, the graph `G n`. Read this to check that the statement means what it should. |
| [`Mathebeweise/A403080/Main.lean`](Mathebeweise/A403080/Main.lean) | The theorem `A403080.A403080_conjecture`, stated with Mathlib's `SimpleGraph.Subgraph.IsPerfectMatching`. |
| [`Mathebeweise/A403080/Bridge.lean`](Mathebeweise/A403080/Bridge.lean) | Perfect matchings as subgraphs correspond to partner functions `σ`. |
| [`Mathebeweise/A403080/Core.lean`](Mathebeweise/A403080/Core.lean), [`Core/`](Mathebeweise/A403080/Core) | The counting argument. |
| [`A403080-Beweis.md`](A403080-Beweis.md) | The proof in words (German). |

The statement in Lean:

```lean
theorem A403080_conjecture (n : ℕ) :
    Set.ncard {M : (G n).Subgraph |
      M.IsPerfectMatching ∧ (diagEdgeSet M).ncard = 2 * (n * (n - 1))} =
    if Even n then n.factorial ^ 2 else (n - 1).factorial * (n + 1).factorial
```

### Idea of the proof

Split the board into the diagonal lines `j − i = d`. A diagonal edge stays on its line, a grid edge joins two neighbouring lines.

1. A line with an odd number of cells needs at least one cell matched by a grid edge. There are `2n` such lines and, with `2n(n−1)` diagonal edges, only `2n` grid edges, each touching exactly one odd line. So every odd line has exactly one such cell.
2. An even line must receive an even number of grid edges. Starting from the two corner cells, this forces which odd lines send their grid edge to which even line. The odd lines pair up into independent bands of three lines; for odd `n` there is one extra band around the main diagonal.
3. On a line, the diagonal edges are determined by the cells removed by grid edges, and they exist exactly when all gaps have even length.
4. A band whose middle line has `2h` cells admits exactly `h(h+1)` configurations. The product over `h = 1, 3, 5, …` gives the factorials.

### Verification

- Lean `v4.36.0`, Mathlib `v4.36.0`.
- `#print axioms A403080.A403080_conjecture` reports only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, no additional axioms, no `native_decide`.
- `lake env leanchecker Mathebeweise.A403080.Main` passes.

To rebuild:

```
lake exe cache get
lake build
```

### License

Apache License 2.0, see [`LICENSE`](LICENSE).

### Authorship and AI disclosure

Project by David Ihle. The proof was found and formalized with substantial help from an AI system (Claude, Anthropic), working through Claude Code with subagents; the human contribution was choosing the problem and directing the work. Lean guarantees that the proof matches the formal statement. That the formal statement faithfully expresses the OEIS conjecture has so far been checked only by us, not by an independent reviewer. A search on 10 December 2026 found no earlier proof; the dimer literature was not searched in full text.
