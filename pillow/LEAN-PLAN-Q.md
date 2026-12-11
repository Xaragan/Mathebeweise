# Lean blueprint: odd pillows (q-pillows), "square times small number"

Paper proof: `pillow/q-Kissen-Beweis.md` (German, standard notation; read it first). Lean files:
`Mathebeweise/QPillow/*.lean`. Shared definitions: `Common.lean`, `Common2.lean` (frozen). Every module file
contains interface theorems whose statements are frozen; the proofs are to be filled in.
The older, finished project `Mathebeweise/Pillow/*.lean` (case `q = 3`) is a good source of proof patterns.

## Rules for everyone working on a module

- Work only in your own file(s). Do not edit `Common.lean`, `Common2.lean` or other modules. Do not change the
  statement of an interface theorem. Add as many helper lemmas/definitions to your file as you like.
- You may use interface theorems of the modules your file imports, even while they are still `sorry` there.
  Do not add new imports of sibling modules beyond those listed for your module (import cycles).
- If you become convinced an interface statement is false or unprovable as stated, stop and report exactly
  why (with a counterexample if possible) instead of changing it.
- No `sorry`, no `axiom`, no `native_decide` in the final file. Check with `#print axioms <thm>`: apart from
  `sorryAx` coming from imported unfinished modules, only `propext`, `Classical.choice`, `Quot.sound`.
  Remove the `#print axioms` line again before you finish.
- Compile with `cd /c/Development/Mathebeweise && lake env lean Mathebeweise/QPillow/<File>.lean`
  (about 50 s plus your proofs). Never run `lake build`, `lake update` or `lake clean`: other agents use the
  same checkout at the same time. Imports resolve against already built `.olean`s.
  If your module consists of several new files, tell me in your report; until then test the later file by
  temporarily pasting, or keep everything in one file.
- MEMORY: the machine has limited RAM. Run at most ONE Lean process at a time, never in the background, never
  two in parallel, and never `leanchecker`.
- Save often: keep the file compiling, with `sorry` only in lemmas you have not finished, so that partial
  work survives an interruption. Lean 4.36, Mathlib v4.36. Search Mathlib under `.lake/packages/mathlib`.
- Do not commit, push, or touch git.
- Final report: which theorems are proved, whether the file compiles without `sorry`, anything unfinished,
  and any doubts about interface statements.

## Notation

`q = 2h − 1`, `h ≥ 1`. Cell `(x, y)`, `lvl = x + y` (called `s`), `mm h = x − q·y + h` (called `m`).
`region h n` is defined row by row; Lemma 2.1 (`mem_region_iff`): it is `{|s| ≤ n, |m| ≤ n + h − 1}`.
`mm − lvl = h − 2h·y`. Neighbours of `(s, m)`: right `(s+1, m+1)`, left `(s−1, m−1)`, up `(s+1, m−q)`,
down `(s−1, m+q)`. `Pcells`: `lvl ≡ n (mod 2)`; `Qcells`: the others. P-cells have `|m| ≤ n + h − 2`,
Q-cells have `|s| ≤ n − 1`. `rot (x, y) = (−1−x, 1−y)` maps `(s, m)` to `(−s, −m)`; it has no fixed cell and
exchanges `y ≥ 1` with `y ≤ 0`. The shift `(x + q, y + 1)` maps `(s, m)` to `(s + 2h, m)`.
`Enum S q` means: `q` is injective with range `S`.

## Module G (`Geom.lean`, imports `Common`)

Lemma 2.1 and symmetry. The products `(2h−1)·y` are nonlinear for `omega`; introduce the product as an atom
(`set`/`generalize` after `ring_nf`) or use `nlinarith`. `card_Pup_eq_Qup`: in a row `y ≥ 1` the cells are
`x₀ + i`, `0 ≤ i < 2n − 2h(y−1)`, `x₀ = −n + q(y−1)`; the first one is a Q-cell; pair `x₀ + 2i` with
`x₀ + 2i + 1` (bijection `c ↦ (c.1 + 1, c.2)` from `Qup` onto `Pup`). `exists_enum_up`: e.g. via
`Finset.equivFin` and the cardinality.

## Module K (`KDetPerm.lean`, `KTilingPerm.lean`, `Kasteleyn.lean`; imports `Common2`)

Port `Pillow/DetPerm.lean`, `Pillow/TilingPerm.lean`, `Pillow/Kasteleyn.lean` from `q = 3` to general `q`
(replace `3` by `2h − 1` and `4` by `2h`; `mm` now depends on `h`). Read `pillow/LEAN-PLAN.md` (modules Ka,
Kb1, Kb2) for the proof idea. The new statement uses an arbitrary index type `ι` and real weights: with
`D = det (wt0 (q i) (p j)) ∈ ℤ[X]`, the old theorem's matrix is `D.map.comp (C I * X)`. The constant is a
product of `gam`'s, each of absolute value 1, so `‖c‖ = 1`. `kasteleyn_abs` follows by evaluating at `X = 1`
(`Zpoly.eval 1 = numTilings`). Reindexing an arbitrary enumeration to the sorted `Fin m` one changes the
determinant by a sign (`Matrix.det_permute`, `Matrix.det_reindex...`), which is absorbed into `c`.

## Module SB (`SymBlock.lean`, imports `Common2`)

`detM_eq`: `(wt0 a b).comp (−X) = (−1)^(a.2 − b.2) • wt0 a b` and `(rot b).2 = 1 − b.2`, hence
`(wtP a b).comp (−X) = (−1)^(a.2 + b.2) • wtM a b`; multiply rows and columns by signs.
`det_full`: `wt0 (rot a) (rot b) = wt0 a b`, so the matrix is `fromBlocks A B B A` with `A = wt0 (q i) (p j)`,
`B = wt0 (q i) (rot (p j))`, and `det (fromBlocks A B B A) = det (A + B) * det (A − B)` (row/column
operations, or look for an existing Mathlib lemma). `enum_full_*`: `Pcells = Pup ⊔ rot '' Pup` because `rot`
exchanges `y ≥ 1` and `y ≤ 0`.

## Module L (`LinAlg.lean`, imports `Common`)

`kerA M μ₀ k` is the kernel of `M` over `Ak μ₀ k = ℂ[X]/(X − μ₀)^k`, as a `ℂ`-space (finite dimensional since
`(X − μ₀)^k` is monic). Suggested elementary proof of both `finrank_kerA_*` by induction on
`v = rootMultiplicity μ₀ M.det` (no Smith normal form needed):
- `v = 0`: `det M` is a unit in `Ak`, so the kernel is `0`.
- `v > 0`: `M(μ₀)` is singular; take `u ≠ 0` constant with `M(μ₀) u = 0` and a constant invertible `U` with
  first column `u` (compare `Pillow/RootMult.lean`). The first column of `M·U` is divisible by `π = X − μ₀`:
  `M·U = M'·Δ`, `Δ = diag(π, 1, …, 1)`, `det M' ` has multiplicity `v − 1`. `ker_A(M) ≅ ker_A(M·U)`,
  and `ker_A(M'Δ) = Δ⁻¹(ker_A M')`; `ker_A Δ` has dimension `min(k,1)`, so
  `dim ker_A(M'Δ) = dim ker_A Δ + dim (ker_A M' ∩ im Δ) ≤ 1 + dim ker_A M'`.
  For equality when `k ≥ v`: if `M'φ = 0` then `det M' · φ = 0` (adjugate), `det M' = π^(v−1)·unit` in `Ak`,
  so `π^(v−1) φ = 0`, hence every coordinate of `φ` lies in `π^(k−v+1) Ak ⊆ π Ak`, i.e. `φ ∈ im Δ`.
Any other correct proof (e.g. Mathlib's Smith normal form) is fine. `symm_dim_le`: `N = T − T'` satisfies
`R N R = −N`, so `N` maps `ker (R − 1)` into `ker (R + 1)`; rank–nullity; `ker N ⊆ ker(T² − 1)`,
and `ker (T² − 1) = ker (T − 1) ⊕ ker (T + 1)` (characteristic 0), or bound directly.

## Module S1 (`Strip.lean`, imports `Common2`)

Lemmas 3.1–3.3. `step_zero`: the left neighbour `(x−1, y)` of a cell `c` of level `s+1` is a Q-cell of level
`s` in the strip (P-parity gives `|m_c| ≤ n+h−2`); its equation reads
`ψ(c) + ψ(left-left) + μ ψ(x−1, y+1) + μ ψ(x−1, y−1) = 0`, where `(x−1, y−1)` and `(x−2, y)` have level `s−1`
and `(x−1, y+1)` has level `s+1` and `m` smaller by `2h`; induct on `m` (strong induction on
`mm + n + h`, a natural number). `fwd_unique`: induction on the level. `fwd_exists`: this is the
Cayley–Hamilton argument of Lemma 3.3. `K = ⌊(n−1)/h⌋ + 1` initial values on level `−n`; construct the
forward extension ignoring the top boundary equations (recursion on level and `m`), which is `A`-linear in the
initial values; the shift by `(q, 1)` gives an endomorphism `Π` of `Fin K → A`; the top boundary equation at
level `s` is a linear functional `λ_s` with `λ_{s+2h} = λ_s ∘ Π`; the `K` top cells of the pillow are at
`s₀ + 2hj`, `j < K`; `Matrix.aeval_self_charpoly` / `LinearMap.aeval_self_charpoly` gives
`Π^K ∈ span(Π^0..Π^{K−1})`, hence `λ_{s₀} Π^j = 0` on the given initial values for all `j`.
A top boundary cell is a Q-cell with `mm = n + h − 1`; it exists exactly at levels `≡ n − 1 (mod 2h)`.
Inside the pillow, `ext0` and `extS` agree at the neighbours of a Q-cell of the pillow.

## Module S2 (`Shift.lean`, imports `Strip`)

Lemmas 4.1, 4.2. For `φ ∈ kerSub` let `ψ` be a forward extension (`fwd_exists`, `Classical.choose`); it is
unique on the forward half strip (`fwd_unique`), which gives linearity. `T φ = ψ(x + q, y + 1)` on `Pcells`,
`0` elsewhere. `T' = rotK ∘ T ∘ rotK`; `T' T = T T' = id` as in Lemma 4.1 (backward uniqueness = `step_zero`
transported by `rot`: `eqnAt` for `rotF ψ` at `c` is `eqnAt` for `ψ` at `rot c`). Then
`LinearEquiv.ofLinear`. For Lemma 4.2: if `T φ = ε φ` then `ψ(x + q, y + 1) = ε ψ(x, y)` on the whole forward
half strip (both sides are forward solutions agreeing on the pillow). Define
`f φ j = ε^(n+1) * ψ(x_j, n + 1)` where `(x_j, n + 1)` is the cell with `mm = siteP h n j` (all its relevant
neighbours have level `≥ −n`); the equation at the Q-cell with `mm = siteQ h n i` and `y = n + 1` gives row `i`
of `B(εμ) (f φ) = 0`, using `ε⁻¹ = ε`.

## Module M1 (`KerIdent.lean`, imports `Common2`)

A `ℂ`-linear equivalence `Eplus ≃ kerA (MpC q p)`: `φ ↦ (j ↦ φ (p j))`, inverse
`v ↦ (c ↦ v j if c = p j or c = rot (p j), else 0)`. Every P-cell is `p j` or `rot (p j)` for exactly one `j`.
For `a = q i`: equation (★) at `a` is row `i` of `MpC · v = 0` (the P-neighbours of `a` inside the pillow are
exactly the `b` with `wt0 a b ≠ 0`, `b ∈ Pcells`); the equation at `rot a` follows by symmetry.
Same with signs for `Eminus` and `MmC`.

## Module D0 (`DetZero.lean`, imports `Common2`)

At `X = 0` only horizontal neighbours count and `wt0 a (rot b)` vanishes for `a, b` in the upper half
(different rows). Easiest route: show the integer matrix `M₀ = (wtP (q i) (p j)).eval 0` is injective over
`ZMod p` for every prime `p` (in a row `y ≥ 1` the cells alternate Q, P, Q, P, … starting with a Q-cell at
`x₀ = −n + q(y−1)`; the equation at the Q-cell `x₀ + 2i` is `φ(x₀ + 2i + 1) + φ(x₀ + 2i − 1) = 0`, so `φ = 0`
by induction along the row), hence `p ∤ det`, hence `det = ±1`. Or exhibit a triangular structure.
`detM_eval_zero`: same matrix at `X = 0`.

## Module N (`NonDeg.lean`, imports `Strip`)

From `Γ ≠ 0` with `B(μ₀) Γ = 0` build `ψ c = Γ(site index of mm c)` on P-parity strip cells (0 elsewhere);
it satisfies `eqnAt` at every Q-cell of the strip, so it is a forward solution; by `fwd_unique` it does not
vanish on `Pcells` (every site occurs at some level `≥ −n`); its restriction to `Pcells` is a non-zero kernel
vector of the complex matrix `wt0 (q i) (p j)` evaluated at `μ₀`, so the determinant vanishes there
(`Matrix.exists_mulVec_eq_zero_iff`).

## Module M2 (`Core.lean`, imports `Shift`, `LinAlg`, `KerIdent`, `DetZero`)

Fix `μ₀ ∈ ℂ`, `k = rootMultiplicity μ₀ (det MpC)`, `A = Ak μ₀ k`, `μ = Xbar`. With `v_±` the multiplicities of
`det MpC`, `det MmC` (both non-zero by Module D0):
`v₊ = finrank kerA MpC` (L) `= finrank Eplus` (M1) `≤ finrank Eminus + dim ker(T−1) + dim ker(T+1)`
(`symm_dim_le` on `kerSub` as a `ℂ`-space with `R = rotK`, `T` from `exists_shift`), `finrank Eminus ≤ v₋`
(M1, L), and `dim ker(T − ε) ≤ finrank kerA (square matrix)` where the square matrix is
`(Bcyl.submatrix a.succAbove id).map (map ℤ→ℂ)` for `ε = 1` and the same with `X ↦ −X` for `ε = −1`
(`aeval (ε·Xbar)` of an integer polynomial is the class of the polynomial composed with `ε X`); if that minor
is zero the claimed divisibility is trivial. So for every `μ₀` the root multiplicity of `D₊` is at most that
of `D₋ · m_a · m_b(−X)`; over `ℂ` this gives divisibility (`Polynomial.Splits`, roots multisets), then descend
to `ℚ[X]` (`Polynomial.map_dvd_map'`) and to `ℤ[X]` (Gauss: `D₊` is primitive because `D₊(0) = ±1`,
`Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast`).

## Module H (`Hanusa.lean`, imports `Core`, `SymBlock`, `Kasteleyn`, `NonDeg`)

Pick enumerations (`exists_enum_up`). `numTilings = |D(i)| = |D₊(i)|·|D₋(i)|` (K, SB). If `numTilings = 0`
take everything `0`. Otherwise `D(i) ≠ 0`, so by Module N the matrix `B(i)` has trivial kernel, hence some
maximal minor `m_a(i) ≠ 0`. Suggested route in `ℤ[i]` (`GaussianInt`): `α = D₊(i)`, `D₋(i) = ± conj α`,
`c = m_a(i)·m_a(−i) = N(m_a(i))`; from Core (and its image under `X ↦ −X`): `α ∣ conj(α)·c` and
`conj α ∣ α·c`. Let `γ = gcd(α, conj α)`, `α = γσ`. Then `σ·conj σ ∣ c`, so `N(σ) ≤ N(m_a(i)) ≤ 16^(n+h−1)`
(each row of `B(i)` has at most 4 entries of absolute value 1, or 2 entries of absolute value `≤ 2`; bound the
determinant by the product of the row sums). `γ` is associated to its conjugate, so `γ = unit·l·(1+i)^e`
with `l ∈ ℤ`, `e ∈ {0, 1}`. Then `numTilings = N(α) = l²·2^e·N(σ)`, `s = 2^e N(σ) = N((1+i)^e σ)` is a sum of
two squares, `l` divides both coordinates of `α`. Any other correct route is fine.
