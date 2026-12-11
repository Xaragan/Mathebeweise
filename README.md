# Mathebeweise

Lean 4 proofs, checked against Mathlib.

## Aztec pillows: product formula, Propp's conjecture, Tong's divisibility

The *Aztec pillow* `AP_n` (the "3-pillow of order `n`", [OEIS A112833](https://oeis.org/A112833)) is the region of unit squares with two central rows of `2n` squares; going up, each further row starts 3 squares further right and ends 1 square further left, and the lower half is the half-turn of the upper half. Its domino tilings were introduced by Propp (*Enumeration of Matchings: Problems and Progress*, 1999, Problem 13).

Let `N = n + 3` and `ζ = e^{2πi/N}`. For a 3-element subset `T = {a, b, c}` of `Z_N` put `S_T = ζ^a + ζ^b + ζ^c`; `|S_T|` only depends on `T` up to rotation. Let `Z_n(t) = Σ t^{#vertical dominoes}` over all domino tilings of `AP_n`.

**Theorem 1 (product formula).** For `n ≥ 1`,

> `Z_n(t) = ∏ (1 + t² |S_T|²)`, the product over the 3-subsets of `Z_N` up to rotation.

In particular `#AP_n = ∏ (1 + |ζ^a + ζ^b + ζ^c|²)`. Equivalently, without choosing representatives: `#AP_n³ = ∏_{1 ≤ b < c < N} (1 + |1 + ζ^b + ζ^c|²)`.

**Theorem 2 (Propp's conjecture; Conjecture 5.6 in Hanusa, [arXiv:math/0512060](https://arxiv.org/abs/math/0512060)).** `#AP_n = s_n · l_n²` with an integer `l_n`, where `s_n` is [OEIS A112835](https://oeis.org/A112835): `1, 2, 5, 5, 13, 16, 37, 45, …`, `s_n = 2s_{n−2} + 2s_{n−4} + 2s_{n−6} − s_{n−8}`.

**Theorem 3 (Tong's divisibility conjecture; F. Tong, [arXiv:1406.0669](https://arxiv.org/abs/1406.0669); Problem 29 in T. Lai, [arXiv:2109.01466](https://arxiv.org/abs/2109.01466)).** If `(m + 3) | (n + 3)` then `#AP_m | #AP_n`.

To our knowledge all three were open; see "Status" below.

### The statements in Lean

```lean
theorem Pillow.product_formula (n : ℕ) (hn : 1 ≤ n) :
    (Zpoly n).map (Int.castRingHom ℂ) ^ (n + 3) =
      ∏ T ∈ triples (n + 3), (1 + C (SS (n + 3) T) * X ^ 2)

theorem Pillow.propp (n : ℕ) : ∃ l : ℕ, (numTilings n : ℤ) = small n * (l : ℤ) ^ 2

theorem Pillow.tong (m n : ℕ) (h : (m + 3) ∣ (n + 3)) : numTilings m ∣ numTilings n
```

`product_formula` is Theorem 1 raised to the `N`-th power: the product runs over *all* 3-subsets of `{0, …, N−1}`, and every rotation class with `S_T ≠ 0` has exactly `N` members (classes with `S_T = 0` contribute the factor 1).

### Where to look

| File | Content |
|---|---|
| [`Mathebeweise/Pillow/Defs.lean`](Mathebeweise/Pillow/Defs.lean) | The region, dominoes, tilings, `numTilings`, the sequence `small`. Read this to check that the statements mean what they should. |
| [`Mathebeweise/Pillow/Shape.lean`](Mathebeweise/Pillow/Shape.lean) | The region row by row, its half-turn symmetry, and the comparison with Hanusa's definition. |
| [`Mathebeweise/Pillow/SmallValues.lean`](Mathebeweise/Pillow/SmallValues.lean) | `numTilings n` for `n = 2, …, 7` proved from the definition: `5, 20, 117, 1024, 13357, 259920` (the OEIS values). |
| [`Mathebeweise/Pillow/Main.lean`](Mathebeweise/Pillow/Main.lean), [`Propp.lean`](Mathebeweise/Pillow/Propp.lean), [`Tong.lean`](Mathebeweise/Pillow/Tong.lean) | The three theorems. |
| [`Mathebeweise/Pillow/Common.lean`](Mathebeweise/Pillow/Common.lean) | `Zpoly`, `zeta`, `SS`, `triples` used in the statements. |
| other files in [`Mathebeweise/Pillow/`](Mathebeweise/Pillow) | The proof: determinant = sum over tilings (`DetPerm`, `TilingPerm`, `Kasteleyn`), explicit kernel vectors (`KernelVec`, `Indep`, `RootMult`), degree bound (`Degree`), counting and Galois arguments (`Counting`, `Small`, `SymProd`, `Galois`). |
| [`pillow/Proof.md`](pillow/Proof.md), [`pillow/Beweis.md`](pillow/Beweis.md) | The proof in words (English translation and German original). |
| [`pillow/`](pillow) | Python scripts used to find and test the statements; `next_values.py` evaluates the formula. |

### Idea of the proof

1. The weighted count `Z_n(t)` is the determinant of a Kasteleyn-type matrix with entries `1` (horizontal) and `i·t` (vertical). In Lean this is proved directly for these regions by expanding the determinant cell by cell along diagonals; no planarity argument is needed.
2. For every 3-subset `T` with `S_T ≠ 0` and each of the two values `t₀ = ±i/|S_T|` there is an explicit vector in the kernel of that matrix, built from a geometric progression across rows and a three-term exponential sum along rows. Vectors belonging to the same root are linearly independent (a triangularity argument plus a Vandermonde determinant), so each root has the multiplicity the formula predicts.
3. A count of vertical dominoes column by column bounds the degree of `Z_n` by the degree of the product, and both have constant term 1. Hence equality.
4. For Propp's conjecture, split the classes into those fixed by `T ↦ −T` up to rotation and the rest. The fixed classes give the cosine product for `s_n`; the others come in pairs with equal factors, and a Galois argument shows the product over one of each pair is an integer.
5. For Tong's conjecture with `N = dM`, the triples `dT + r` (`T ⊂ Z_M`, `0 ≤ r < d`) contribute `#AP_m^N` to `#AP_n^N`, and the remaining factors are algebraic integers, so `#AP_n / #AP_m` is a rational algebraic integer.

### Status

- Lean checks all three proofs; see "Verification". `Shape.lean` and `SmallValues.lean` tie the formal definition to the literature: the region agrees with Hanusa's definition (read with `≤`; the paper prints `<`, which would contradict its own central rows of `2n` squares), and the first values agree with OEIS A112833.
- The formula reproduces the OEIS values for all `n` we compared (`n ≤ 22`).
- Novelty: Propp's 2015 status list and Lai's 2021 survey list both problems as open, and a search of arXiv and the web on 11 December 2026 found neither a proof nor the product formula. Google Scholar, MathSciNet and zbMATH were not searched.
- No human expert has reviewed the argument yet. Comments are welcome via GitHub issues.

## Odd pillows (Hanusa's conjecture): `#AP^q_n = l² · s`, and the limit of the small numbers

For odd `q = 2h − 1` the *`q`-pillow* `AP^q_n` is built like the Aztec pillow, with each further row starting `q` squares further right (`q = 1`: Aztec diamond, `q = 3`: Aztec pillow). Hanusa (Conjecture 6.1 in [arXiv:math/0512060](https://arxiv.org/abs/math/0512060)) conjectured that `#AP^q_n = l² · s` with a "small" number `s`, that the quotients of consecutive `s` have a limit behaviour with the constant `2`, and that `l` divides both `a` and `b` in a representation `#AP^q_n = a² + b²`. He gives `l` and `s` only as tables (OEIS A112834–A112844).

Let `r = n + h − 1` and let `B(μ)` be the `(r+1) × r` matrix with rows `m' ∈ {−r, −r+2, …, r}`, columns `m ∈ {−r+1, …, r−1}`, entry `1` if `|m − m'| = 1` and `μ` if `|m − m'| = q`. On the vectors with `Γ(−m) = πΓ(m)`, `π = (−1)^{r+1}`, `B` is square; let `χ_r(μ)` be the determinant of that block. Let `D₊`, `D₋` be the Kasteleyn determinants on the functions symmetric / antisymmetric under the half-turn, and `D_π` the one with sign `π`.

**Theorem A.** `D_π(μ) = L(μ) · χ_r(μ)` with `L ∈ Z[μ]` even. Hence, with `l = |L(i)| ∈ N` and `s = |χ_r(i)|²`:

> `#AP^q_n = l² · s`, `#AP^q_n = a² + b²` with `a + bi = D_π(i)`, `l | a`, `l | b`, `s` is a sum of two squares, and `s ≤ 4^{⌈r/2⌉}`.

This `s` agrees with all published terms of A112835, A112838, A112841, A112844 (`q = 3, 5, 7, 9`), and `l` with A112834, A112837, A112840, A112843.

**Theorem B.** For `q ≥ 3`: `s_n² / (s_{n−1} s_{n+1}) → 2` along `n + h` even and `→ 1/2` along `n + h` odd, and `s_{n+2}/s_n → ρ_q > 1` (`ρ_q = ∏ |w_j|²` over the roots of `i + w^{h−1} + w^h + i·w^{2h−1}` outside the unit circle; `ρ_3 = 2.8900536…`, `ρ_5 = 3.0821372…`). So Hanusa's quotient has the limit `2` for `q ≡ 1 (mod 4)` and `1/2` for `q ≡ 3 (mod 4)`.

```lean
theorem QPillow.exact_thm (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) :
    ∃ L : ℤ[X], Matrix.det (Matrix.of fun i j => wtPi h n (q i) (p j)) = L * chi h n ∧
      L.comp (-X) = L

theorem QPillow.hanusa_exact (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    ∃ l a b c d : ℕ, numTilings h n = l ^ 2 * sChi h n ∧ numTilings h n = a ^ 2 + b ^ 2 ∧
      l ∣ a ∧ l ∣ b ∧ sChi h n = c ^ 2 + d ^ 2 ∧ sChi h n ≤ 4 ^ ((n + h) / 2)

theorem QPillow.hanusa_limit_even (h : ℕ) (hh : 2 ≤ h) :
    Tendsto (fun j : ℕ => ((sChi h (2 * j + h) : ℝ)) ^ 2 /
      ((sChi h (2 * j + h - 1) : ℝ) * (sChi h (2 * j + h + 1) : ℝ))) atTop (𝓝 2)
```

Where to look: `Mathebeweise/QPillow/` (`XMain.lean`: Theorem A; `LLimit.lean`: Theorem B; `XValues.lean`: 40 values of `s` against the OEIS; `Small.lean`: 16 values of `#AP^q_n`; `Sharp.lean`: an earlier, weaker decomposition). Written proofs: [`pillow/OddPillows-Proof-1.md`](pillow/OddPillows-Proof-1.md) (structure theorem) and [`pillow/OddPillows-Proof-2.md`](pillow/OddPillows-Proof-2.md) (Theorems A and B; its Section 9 maps every statement to its Lean theorem). These are English translations of the German originals [`pillow/q-Kissen-Beweis.md`](pillow/q-Kissen-Beweis.md) and [`pillow/q-Kissen-Hanusa-exakt.md`](pillow/q-Kissen-Hanusa-exakt.md).

Status: Lean checks everything (`#print axioms`: only `propext`, `Classical.choice`, `Quot.sound`; see `pillow/audit/AxQ.lean`). Hanusa does not define `l`, `s`, `a`, `b`; the theorems are about `s = |χ_r(i)|²`, and that these are his numbers is checked on the published terms only (40 of them inside Lean). A search for an earlier proof has not been done beyond the sources named above. No human expert has reviewed the argument yet.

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

## Verification

- Lean `v4.36.0`, Mathlib `v4.36.0`.
- `#print axioms` for `A403080.A403080_conjecture`, `Pillow.product_formula`, `Pillow.propp` and `Pillow.tong` reports only `propext`, `Classical.choice`, `Quot.sound`.
- No `sorry`, no additional axioms, no `native_decide`.
- `lake env leanchecker Mathebeweise.A403080.Main` passes, and so does `lake env leanchecker Mathebeweise.Pillow.<Module>` for each of the 18 modules in `Mathebeweise/Pillow/` (run one module at a time; about 7 GB of memory each).

To rebuild:

```
lake exe cache get
lake build
```

## License

Apache License 2.0, see [`LICENSE`](LICENSE).

## Authorship and AI disclosure

Project by David Ihle. The proofs were found and formalized with substantial help from an AI system (Claude, Anthropic), working through Claude Code with subagents; the human contribution was choosing the problem and directing the work. Lean guarantees that each proof matches its formal statement. That the formal statements faithfully express the conjectures has so far been checked only by us, not by an independent reviewer. For A403080, a search on 10 December 2026 found no earlier proof; the dimer literature was not searched in full text.
