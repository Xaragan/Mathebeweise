# Lean blueprint: Aztec pillow product formula

Paper proof: `pillow/Beweis.md` (German, standard notation). Lean files: `Mathebeweise/Pillow/*.lean`.
Shared definitions: `Defs.lean`, `Common.lean` (frozen). Each module file contains interface theorems whose
statements are frozen; the proofs are to be filled in.

## Rules for everyone working on a module

- Work only in your own file. Do not edit `Defs.lean`, `Common.lean` or other modules. Do not change the
  statement of an interface theorem. Add as many helper lemmas/definitions to your file as you like.
- If you become convinced an interface statement is false or unprovable as stated, stop and report exactly
  why (with a counterexample if possible) instead of changing it.
- No `sorry`, no `axiom`, no `native_decide` in the final file. Check with `#print axioms <thm>` (only
  `propext`, `Classical.choice`, `Quot.sound` allowed).
- Compile with `cd /c/Development/Mathebeweise && lake env lean Mathebeweise/Pillow/<File>.lean`
  (about 30 s plus your proofs). Never run `lake build`, `lake update` or `lake clean`: other agents use
  the same checkout at the same time. Imports of sibling modules resolve against already built `.olean`s.
- Save often: keep the file compiling, with `sorry` only in lemmas you have not finished, so that partial
  work survives an interruption. Lean 4.36, Mathlib v4.36. Search Mathlib under `.lake/packages/mathlib`.
- Do not commit, push, or touch git.

## Coordinates

Cell `(x, y)`, `lvl = x + y` (called `s`), `mm = x − 3y + 2` (called `m`). `region n` is
`{|s| ≤ n, |m| ≤ n + 1}`. `mm − lvl = 2 − 4y`, so cells of one level have `mm` in one class mod 4,
and consecutive cells of a level differ by 4 in `mm` (by 1 in `y`).
Neighbours of `(s, m)`: right `(s+1, m+1)`, left `(s−1, m−1)`, up `(s+1, m−3)`, down `(s−1, m+3)`.
`Pcells n`: `lvl ≡ n (mod 2)`; `Qcells n`: the others. P-cells have `|m| ≤ n`, Q-cells have `|s| ≤ n−1`.

## Module Ka (`DetPerm.lean`): `det_eq_permanent`

General fact for any finite family of cells; no pillow geometry. `q` enumerates the row cells sorted by
`(lvl ↑, mm ↓)`, `p` the column cells sorted by `(lvl ↑, mm ↑)`; all `q i` have level parity different from
all `p j`. Claim: `det (wt (q i) (p j)) = permanent (swt q p i j)`.

Proof by induction on `m`. `m = 0`: both sides 1. Step `m + 1`: `lvl (q 0) ≠ lvl (p 0)` (parity).

*Case `lvl (p 0) < lvl (q 0)`* (`p 0` is the unique cell of minimal level and minimal `mm` there).
Expand both sides along column 0 (`Matrix.det_succ_column_zero`; the analogous expansion of the
permanent has to be proved, e.g. via `Equiv.Perm.decomposeFin` or a bijection `Perm (Fin (m+1)) ≃
Fin (m+1) × Perm (Fin m)`, or by transposing a row expansion).
- If `wt (q i) (p 0) ≠ 0` then `lvl (q i) = lvl (p 0) + 1` (it cannot be lower: every `q` has level
  `≥ lvl (q 0) > lvl (p 0)`). All `q i'` with `i' < i` then have the same level as `q i` (levels between
  `lvl (q 0)` and `lvl (q i) = lvl (p 0) + 1 ≤ lvl (q 0)`) and larger `mm`, and conversely; hence
  `(i : ℕ) = rhoQ q (q i)`, and `swt q p i 0 = (−1)^i * wt (q i) (p 0)`.
- Sub-state `q' = q ∘ i.succAbove`, `p' = p ∘ Fin.succ` satisfies the hypotheses. For the induction one
  needs `swt q' p' a b = swt q p (i.succAbove a) b.succ` whenever `wt ≠ 0` there (if `wt = 0` both sides
  are 0). Let `L = lvl (p 0)`.
  - top is the row cell `q (i.succAbove a)` (its level is larger than that of `p b.succ`): `rhoQ` changes
    only if `q i` has the same level and larger `mm`. Then that level is `L + 1`, so `p b.succ` has level
    `L` and `mm (p b.succ) ≥ mm (p 0) + 4`; the row cell is adjacent one level up, so its `mm` is
    `≥ mm (p b.succ) − 3 ≥ mm (p 0) + 1 ≥ mm (q i)`. So no change.
  - top is the column cell `p b.succ`: `rhoP` changes only if `lvl (p b.succ) = L`; then the row cell would
    have level `L − 1 < lvl (q 0)`, impossible.

*Case `lvl (q 0) < lvl (p 0)`*: symmetric, expand along row 0 (`Matrix.det_succ_row_zero`), column index
`j = rhoP p (p j)`, sub-state `q' = q ∘ Fin.succ`, `p' = p ∘ j.succAbove`.

Numerically checked (`pillow/check_kast.py`), including regions with holes.

## Module Kb1 (`TilingPerm.lean`): `sum_perm_eq_Zpoly`

For enumerations `q`, `p` of `Qcells n`, `Pcells n`: permutations `σ` with all `wt0 (q i) (p (σ i)) ≠ 0`
correspond bijectively to `tilings n`; the product is `X ^ vcount T`. The domino of the pair `(a, b)` of
adjacent cells is `(min corner, vertical?)`. Every domino of a tiling covers one P- and one Q-cell.

## Module Kb2 (`Kasteleyn.lean`): `kasteleyn`

1. `(Pcells n).card = (Qcells n).card` (e.g. the horizontal-partner involution: row `y ≥ 1` starts at
   `x = −n + 3(y−1)`, row `y ≤ 0` at `x = −n − y`; pair the cells `(x₀+2j, x₀+2j+1)`; every row has even
   length). Let `m` be this number.
2. Sorted enumerations `q`, `p` (e.g. `Finset.orderEmbOfFin` of the image under `keyQ` / `keyP`, which are
   injective on cells).
3. Apply `det_eq_permanent`.
4. Local sign lemma. Let `yext s` be the maximal `y` in level `s` of the pillow if the level is P, the
   minimal `y` if it is Q. For a P-cell `c` of the pillow `rhoP p c = yext (lvl c) − c.2`; for a Q-cell
   `rhoQ q c = c.2 − yext (lvl c)` (levels are contiguous in `y`). Define `g(−n) = 1`,
   `g(s) = (−1)^{yext s} g(s−1)` and `γ(c) = g(lvl c) · (−i)^{c.2}` (integer powers). Then for adjacent
   `q i ∈ Q`, `p j ∈ P`: `swt q p i j = C (γ (q i) * γ (p j)) * (wt0 (q i) (p j)).map (Int.castRingHom ℂ)`
   (horizontal: `(−i)^{2y} = (−1)^y`; vertical with lower cell at height `y`: `(−i)^{2y+1} = (−1)^{y+1} i`),
   and both sides vanish for non-adjacent cells.
5. So `permanent = C (∏ γ over all cells) * ∑ σ ∏ i wt0 …`, then `sum_perm_eq_Zpoly`. `c = ∏ γ ≠ 0`.

## Module A (`KernelVec.lean`): Section 4 of `Beweis.md`

`N = n + 3`, `ζ = zeta N`, `T = {a₁, a₂, a₃}`, `S = Ssum`, `S' = Ssum'`, `σ = a₁+a₂+a₃`,
`ρ = −S / (ζ^σ S')`, `Θ = −μ ρ S = Theta N T μ`, `w_j = ρ ζ^{a_j}`. From `μ² S S' = 1`: `μ, S, S' ≠ 0`.
The `w_j` are the roots of `μ Θ⁻¹ w³ + w² + w + μ Θ` (Lemma 4.1 with this `Θ`; check `Θ² = −ρ³ ζ^σ`).
`G(M) = Σ_j d_j w_j^M` with `d = (w₂−w₃, w₃−w₁, w₁−w₂)`, integer exponents,
`φ(x, y) = Θ^y · G((x − 3y + n + 6)/2)`. Then Lemma 4.2 and Theorem 4.3. Nonzero at the P-cell
`(−n+1, 1)` where the argument of `G` is 2 and `G(2) = ±(w₁−w₂)(w₂−w₃)(w₃−w₁)`. Shift:
`φ(x+3, y+1) = Θ φ(x, y)` is immediate. Choosing an order of the three elements of the finset is needed.
`Theta_rot`: rotation by `r` multiplies `S` by `ζ^r`, `S'` by `ζ^{-r}`, and `ζ^σ` by `ζ^{3r}`
(exponents mod `N`). `Theta_inj`: equal `Θ` and `μ` give the same cubic, hence `{w_j} = {w'_j}`, hence
`ρ ζ^{a_j}` and `ρ' ζ^{a'_k}` are the same sets; `ρ'/ρ = ζ^r` and `T' = T + r`.

## Module B (`Indep.lean`): Section 5 of `Beweis.md`

Lemma 5.1 then 5.2. `ψ_k = Σ a_i θ_i^k φ_i` is a kernel function for every `k`; by induction on `k` it
vanishes on all P-cells (the shift gives vanishing on P-cells with `lvl ≤ n − 4` — note every P-cell with
`lvl ≥ −n + 4` is the shift of a P-cell — then Lemma 5.1 twice; for the base of Lemma 5.1 note that for
`n ≥ 2` level `−n` is covered). Then Vandermonde
(`Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero` or similar) and `hne`. Subsingleton case: trivial.

## Module R (`RootMult.lean`)

Extend `v` to a basis, i.e. an invertible `U : Matrix (Fin m) (Fin m) ℂ` whose first `g` columns are the
`v k`. The corresponding columns of `A * U.map C` vanish at `t₀`, so are divisible by `X − C t₀`;
`det (A * U.map C) = det A * C (det U)`.

## Module D (`Degree.lean`): Lemma 6.1 of `Beweis.md`

## Module C (`Counting.lean`)

`S_T = 0` iff `T` is equilateral (`{a, a+N/3, a+2N/3}`), `rot` fixes `T` only then. The number of triples
with `SS ≠ 0` is `C(N,3)` minus (`N/3` if `3 ∣ N`). `prod_cube`: double counting of pairs `(T, a ∈ T)`
with rotation invariance of `normSq (Ssum N T)`.

## Assembly (`Main.lean`, later)

`(Zpoly n).map ^ N = ∏_{T ∈ triples N} (1 + C (SS N T) * X²)`: for a root `t₀` of the right side put
`μ = i t₀`; the triples with `μ² SS = 1` split into `Theta`-fibres, each a full rotation orbit of size `N`;
one kernel vector per fibre, independent by Module B, so `(X − t₀)^{#fibres}` divides the determinant and
hence `Zpoly`; so the right side divides the left, and degrees agree (Modules D and C), constant terms 1.

## Theorem 2 (`Small.lean`, `SymProd.lean`, `Galois.lean`, `Propp.lean`)

With `f T = 1 + normSq (Ssum N T)` and `A = numTilings n`: `A^N = ∏_T f T`, so by `prod_cube`
`A³ = ∏_{T ∋ 0} f T = (∏_{sym} f) · (∏_{nonsym} f) = (small n)³ · l²`, hence `A = small n · l'²`.
- `SymProd`: symmetric triples containing 0 are `{0,a,N−a}`, `{0,a,2a}`, `{0,N−2a,N−a}` for
  `1 ≤ a < N/2`; they coincide only for the equilateral triple, where the factor is 1.
  `f {0,a,N−a} = 1 + (1+2cos(2πa/N))²`, and the other two are rotations of it.
- `Small`: `p_N(X) = ∏_{d=1}^{⌊(N−1)/2⌋} (X − 2cos(2πd/N))` satisfies `p_{N+2} = X p_N − p_{N−2}`,
  `p_1 = p_2 = 1` (`p_N(2cos θ) = sin(Nθ/2)/sin(θ/2)` for odd `N`, `sin(Nθ/2)/sin θ` for even `N`);
  the product is `p_N(−1−i) p_N(−1+i)`; `c_N = p_N(−1−i)` satisfies `c_{N+2} = (−1−i) c_N − c_{N−2}`,
  and the norms satisfy the recurrence of `small`.
- `Galois`: `λ = ∏` over representatives `{0,a,b}`, `a < b`, `a + b < N`, non-symmetric. `λ² = ∏_{nonsym}`.
  `λ` is an algebraic integer in `ℚ(ζ)`; every automorphism maps `ζ ↦ ζ^u`, permutes the non-symmetric
  triples containing 0 (up to rotation; use `{0,a,b} ↦ {0,ua,ub}`), so it fixes `λ²`, and it maps `λ` to a
  positive real, so it fixes `λ`. Hence `λ ∈ ℚ`, hence `λ ∈ ℤ`.
