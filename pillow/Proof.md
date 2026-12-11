# Domino tilings of the Aztec pillow: product formula and proof of Propp's conjecture

English translation of `Beweis.md` (the German original is authoritative where the two differ).

Status: 11 December 2026. Theorems 1 (with `t`-weighting, in the form `Z_n^N = ∏` over all 3-subsets), 2 and 3 are formalised and checked in Lean 4 (`Mathebeweise/Pillow/`, theorems `Pillow.product_formula`, `Pillow.propp`, `Pillow.tong`). Not yet checked by human experts in the field.
All statements have additionally been checked numerically (scripts at the end).

## 1. Statements

**The pillow.** For `n ≥ 1`, `AP_n` consists of the cells `(x, y) ∈ Z²` with

- row `y = 1 + j` (`j ≥ 0`): `−n + 3j ≤ x ≤ n − 1 − j`,
- row `y = −j` (`j ≥ 0`): `−n + j ≤ x ≤ n − 1 − 3j`,

in each case as long as the row is non-empty. The two middle rows have `2n` cells, each further row four fewer.
This is the "3-pillow of order n" from OEIS A112833 (compared in Lean with Hanusa's definition, see Section 10).

Let `N = n + 3` and `ζ = e^{2πi/N}`. For a three-element subset `T = {a, b, c}` of `Z_N` let
`S_T = ζ^a + ζ^b + ζ^c`. If `T` is shifted by `r`, then `S_T` is multiplied by `ζ^r`, so `|S_T|` depends only on the
class of `T` modulo rotation. Let `Ω_N` denote the set of these classes.

For a tiling `τ` of `AP_n` let `v(τ)` be the number of vertical dominoes and
`Z_n(t) = Σ_τ t^{v(τ)}`.

**Theorem 1 (product formula).** For all `n ≥ 1`,

> `Z_n(t) = ∏_{T ∈ Ω_N} (1 + t² |S_T|²)`.

In particular, the number of tilings is `#AP_n = Z_n(1) = ∏_{T ∈ Ω_N} (1 + |ζ^a + ζ^b + ζ^c|²)`.

**Theorem 2 (Propp's conjecture; Problem 13 in Propp 1999, Conjecture 5.6 in Hanusa).** Let
`s_n = ∏_{d=1}^{⌊(N−1)/2⌋} (1 + (1 + 2cos(2πd/N))²)`. Then `s_n` is an integer, the sequence `s_0, s_1, …`
is `1, 2, 5, 5, 13, 16, 37, 45, …` with `s_n = 2s_{n−2} + 2s_{n−4} + 2s_{n−6} − s_{n−8}` (OEIS A112835), and

> `#AP_n = s_n · l_n²` with an integer `l_n`.

**Theorem 3 (Tong's divisibility conjecture).** If `(m + 3) | (n + 3)`, then `#AP_m | #AP_n`.

## 2. Coordinates

For a cell let `s = x + y` and `m = x − 3y + 2`.

**Lemma 2.1.** `(x, y) ∈ AP_n` if and only if `|s| ≤ n` and `|m| ≤ n + 1`.

*Proof.* Row `y = 1 + j`: `x ≥ −n + 3j` means `m ≥ −n − 1`, and `x ≤ n − 1 − j` means `s ≤ n`. From `m ≥ −n−1`
it follows that `s = m + 4y − 2 ≥ −n + 1 + 4j ≥ −n`, and from `s ≤ n` it follows that `m = s − 4y + 2 ≤ n − 2 − 4j ≤ n + 1`.
Row `y = −j`: `x ≥ −n + j` means `s ≥ −n`, `x ≤ n − 1 − 3j` means `m ≤ n + 1`, and the two other
inequalities follow in the same way. Conversely: for `y ≥ 1`, `m ≥ −n−1` and `s ≤ n` are exactly the two row bounds,
for `y ≤ 0` they are `s ≥ −n` and `m ≤ n+1`. So if a point satisfies all four inequalities, it lies in its row. ∎

We always have `m − s = 2 − 4y ≡ 2 (mod 4)`. We colour the cells according to the parity of `s`.
The colour with `s ≡ n (mod 2)` is called **P**, the other **Q**. The boundary diagonals `s = ±n` consist of P-cells.
Every domino covers one P-cell and one Q-cell; `|P| = |Q|` is half the number of cells:
`|P| = n(n+2)/2` for even `n`, `|P| = (n+1)²/2` for odd `n`.

Neighbours of a cell `(s, m)`: horizontally `(s ± 1, m ± 1)`, vertically `(s + 1, m − 3)` (above) and `(s − 1, m + 3)` (below).

## 3. Kasteleyn matrix

Let `M(t)` be the `Q × P` matrix with entry `1` for horizontally adjacent cells, `i·t` for vertically adjacent cells
and `0` otherwise. Since `|P| = |Q|`, `M(t)` is square. The region is simply connected (every row is an
interval, adjacent rows overlap in an interval), so all bounded faces of the cell graph are
unit squares. For a unit square the alternating product of the weights is `1·1/(i·i) = −1`; "horizontal 1,
vertical i" is therefore a Kasteleyn weighting. In `det M(t)` a tiling with `v` vertical dominoes contributes the term
`sgn(π) · i^v · t^v`. Kasteleyn's theorem (for `t = 1`) says that the phase `sgn(π) · i^v` is the same for all
tilings. So there is a constant `c` with `|c| = 1` and

> `det M(t) = c · Z_n(t)` as polynomials in `t`.

`Z_n(0) = 1`, because without vertical dominoes every row (even length) is tiled horizontally in a unique way.

A function `φ` on the P-cells lies in the kernel of `M(t₀)` if and only if, with `μ = i·t₀`, for every Q-cell `q = (x, y)` we have

> (★) `φ(x+1, y) + φ(x−1, y) + μ·(φ(x, y+1) + φ(x, y−1)) = 0`,

where `φ` is read as `0` outside `AP_n`.

## 4. Explicit kernel vectors

Let `T = {a₁, a₂, a₃}` with `S = S_T ≠ 0` and `σ = a₁ + a₂ + a₃`. Set

- `ρ = −S / (ζ^σ · S̄)` (so `|ρ| = 1`), `w_j = ρ ζ^{a_j}` (pairwise distinct),
- `Θ` one of the two roots of `Θ² = −ρ³ ζ^σ`,
- `μ = −Θ / (ρ S)`.

If `T` is replaced by `T + r`, then `S` becomes `ζ^r S`, `σ` becomes `σ + 3r` and `ρ` becomes `ρ ζ^{−r}`. The set `{w_j}`,
`Θ²` and hence the pair `{μ, −μ}` therefore depend only on the class of `T`.

**Lemma 4.1.** `μ² = 1/|S|²`, so `μ = ±1/|S|`; the two choices of `Θ` give the two signs.
The `w_j` are exactly the roots of `μΘ⁻¹ w³ + w² + w + μΘ`.

*Proof.* `μ² = Θ²/(ρ²S²) = −ρ ζ^σ / S² = 1/(S S̄)`. The elementary symmetric functions of the `w_j` are
`e₁ = ρS`, `e₂ = ρ² ζ^σ S̄` (since `ζ^{a_j + a_k} = ζ^σ ζ^{−a_l}`) and `e₃ = ρ³ ζ^σ`. By the definition of `ρ`,
`e₂ = −ρS = −e₁`. The polynomial has the root sums `−Θ/μ`, `Θ/μ`, `−Θ²`; these are exactly `e₁, e₂, e₃`. ∎

Let `d = (w₂ − w₃, w₃ − w₁, w₁ − w₂)` and `G(M) = Σ_j d_j w_j^M` for `M ∈ Z`. For P-coloured points `(x, y) ∈ Z²` set

> `F(x, y) = Θ^y · G((x − 3y + n + 6)/2)`.

(For P-points `x − 3y ≡ x + y ≡ n (mod 2)`, so the argument is an integer.)

**Lemma 4.2.**
1. `G(M+2)·μΘ⁻¹ + G(M+1) + G(M) + μΘ·G(M−1) = 0` for all `M`.
2. `G(0) = G(1) = 0`, `G(M + N) = ρ^N G(M)`, hence also `G(N) = G(N+1) = 0`.
3. `G(2) ≠ 0`.

*Proof.* (1) holds for every exponential sequence `w_j^M`, because `w_j` is a root of the polynomial from Lemma 4.1.
(2) `Σ d_j = 0` and `Σ d_j w_j = 0` are verified by direct computation; `w_j^N = ρ^N` for all `j`.
(3) If `G(2) = 0`, then `G ≡ 0` by (1) (recurrence of order 3 with boundary coefficients `≠ 0`). The sequences
`w_j^M` are linearly independent for distinct `w_j`, and `d ≠ 0`. Contradiction. ∎

**Theorem 4.3.** `φ_T := F|_{AP_n}` (on the P-cells) is a non-zero kernel vector of `M(t₀)` with `i·t₀ = μ`,
that is, `t₀ = ∓ i/|S_T|`.

*Proof.* *F satisfies (★) on all of Z².* For a Q-point `(x, y)` let `M' = (x − 3y + n + 5)/2`. Then
`F(x+1,y) = Θ^y G(M'+1)`, `F(x−1,y) = Θ^y G(M')`, `F(x,y+1) = Θ^{y+1} G(M'−1)`, `F(x,y−1) = Θ^{y−1} G(M'+2)`.
The left-hand side of (★) is `Θ^y` times the expression in Lemma 4.2(1).

*Boundary condition.* Let `q` be a Q-cell of `AP_n`, so `|s| ≤ n − 1`, `|m| ≤ n + 1`. A P-neighbour has
`|s| ≤ n` and `m' ∈ {m ± 1, m ± 3}`, so `|m'| ≤ n + 4`. P-points have `m' ≡ n (mod 2)`. If the neighbour does not lie
in `AP_n`, then by Lemma 2.1 `m' ∈ {±(n+2), ±(n+4)}`. There `(x − 3y + n + 6)/2 = (m' + n + 4)/2 ∈ {N, N+1, 1, 0}`,
so `F = 0` by Lemma 4.2(2). Hence `φ_T` satisfies equation (★) at every Q-cell.

*Non-zero.* The P-cell with `m = −n`, `s = −n + 2` lies in `AP_n`; there the argument of `G` equals `2`. ∎

## 5. Multiplicities

**Lemma 5.1.** Let `φ` be in the kernel of `M(t₀)` and `φ = 0` on all P-cells with `s ≤ s₀`, where `s₀ ≥ −n` and `s₀ ≡ n (mod 2)`.
Then `φ = 0` also on the P-cells with `s = s₀ + 2`.

*Proof.* Let `c = (x, y)` be a P-cell with `s = s₀ + 2 ≤ n`. Its left neighbour `q = (x−1, y)` has `s = s₀ + 1` and
`m_q = m_c − 1`, so by Lemma 2.1 it lies in `AP_n`. The P-neighbours of `q` are `(x−2, y)` and `(x−1, y−1)` (both
with `s = s₀`, where `φ = 0`), `c` (horizontal) and `c' = (x−1, y+1)` (vertical, `m_{c'} = m_c − 4`). Equation (★)
at `q` reads `φ(c) + μ φ(c') = 0`. For the P-cell with smallest `m` on the diagonal, `c'` lies outside,
so `φ(c) = 0`; proceeding upwards in `m`, `φ(c) = 0` follows for all. ∎

**Lemma 5.2.** Let `T₁, …, T_g` be pairwise distinct classes with `|S_{T_i}| = r > 0`, and let `φ_i` be the
kernel vectors from Theorem 4.3 for the same `μ ∈ {1/r, −1/r}` with parameters `Θ_i`. Then the `Θ_i` are pairwise
distinct and `φ_1, …, φ_g` are linearly independent.

*Proof.* From `μ` and `Θ` one obtains the polynomial from Lemma 4.1, hence the set `{ρ ζ^{a_j}}`. Two sets
`ρζ^{T}` and `ρ'ζ^{T'}` are equal only if `ρ/ρ'` is an `N`-th root of unity and `T'` is a shift of `T`.
So the `Θ_i` are distinct.

For `n = 1` we have `g = 1`. Let `n ≥ 2` and `Σ c_i φ_i = 0`. For a P-cell `c = (x, y)` with `s ≤ n − 4`,
`c⁺ = (x+3, y+1)` lies in `AP_n` (same `m`, `s + 4`), and `φ_i(c⁺) = Θ_i φ_i(c)`. So
`ψ = Σ c_i Θ_i φ_i` vanishes on all P-cells with `s ≤ n − 4`. `ψ` lies in the kernel, and by Lemma 5.1 (twice) `ψ = 0`.
Inductively, `Σ c_i Θ_i^k φ_i = 0` for all `k ≥ 0`. Since the `Θ_i` are distinct (Vandermonde), it follows that
`c_i φ_i = 0`, hence `c_i = 0`. ∎

**Corollary 5.3.** For every `r > 0`, `t = i/r` and `t = −i/r` are roots of `Z_n` of multiplicity at least
`g_r = #{T ∈ Ω_N : |S_T| = r}`. Hence `∏_{T: S_T ≠ 0} (1 + t²|S_T|²)` divides the polynomial `Z_n(t)`.

(If a polynomial matrix `A(t)` has a kernel of dimension `g` at the point `t₀`, then its determinant has a
root of order at least `g` there: if one extends a basis of the kernel to an invertible matrix `U`, then
`g` columns of `A(t)·U` vanish at `t₀`, and are therefore divisible by `t − t₀`.)

## 6. Degree bound

**Lemma 6.1.** Every tiling of `AP_n` has at most `2ω` vertical dominoes, with `ω = ⌊(n+1)(n+2)/6⌋`.

*Proof.* For `−n ≤ x ≤ n − 1` let `f_x` be the number of P-cells minus the number of Q-cells in the columns `≤ x`.
Dominoes lying entirely to the left of the cut behind column `x` cover equally many P-cells and Q-cells. So
at least `|f_x|` horizontal dominoes cross this cut, and the number of horizontal dominoes is at least `Σ_x |f_x|`.

With `a = x + n`, `b = n − 1 − x` (so `a + b = 2n − 1`): a row contributes to `f_x` only if it has an odd number of
cells to the left of the cut; then it contributes the colour of its first cell. The first cell of the row `y = −j` has
`s = −n` (colour P), that of the row `y = 1 + j` has `s = −n + 4j + 1` (colour Q). This gives

`f_x = #{j ≥ 0 : j ≡ a (2), j ≤ a, 3j ≤ b} − #{j ≥ 0 : j ≡ a (2), 3j ≤ a, j ≤ b}`.

For `a < b` the second set is contained in the first, for `a > b` the other way round. With `a = j + 2u` resp. `b = j + 2u + 1`
the difference set becomes `{(u, j) : 0 ≤ u < j, 2j + u ≤ n − 1}` in both cases. Hence

`Σ_x |f_x| = 2E`, `E = #{(u, j) : 0 ≤ u < j, 2j + u ≤ n − 1} = Σ_{j=1}^{⌊n/3⌋} j + Σ_{j=⌊n/3⌋+1}^{⌊(n−1)/2⌋} (n − 2j)`.

The number of vertical dominoes is at most `|P| − 2E`. For `n = 6k + r`, `|P| − 2E = 2ω` follows from this table:

| `r` | `|P|` | `E` | `ω` |
|---|---|---|---|
| 0 | `18k² + 6k` | `3k²` | `6k² + 3k` |
| 1 | `18k² + 12k + 2` | `3k² + k` | `6k² + 5k + 1` |
| 2 | `18k² + 18k + 4` | `3k² + 2k` | `6k² + 7k + 2` |
| 3 | `18k² + 24k + 8` | `3k² + 3k + 1` | `6k² + 9k + 3` |
| 4 | `18k² + 30k + 12` | `3k² + 4k + 1` | `6k² + 11k + 5` |
| 5 | `18k² + 36k + 18` | `3k² + 5k + 2` | `6k² + 13k + 7` |

(`E` from the sum formula with `⌊n/3⌋ = 2k + ⌊r/3⌋`; verified symbolically in `check_lemmas.py`.) ∎

**Lemma 6.2.** `#{T ∈ Ω_N : S_T ≠ 0} = ω`.

*Proof.* `S_T = 0` holds exactly for the equilateral triangles `{a, a + N/3, a + 2N/3}`: from `ζ^a + ζ^b = −ζ^c`
it follows that `|ζ^a + ζ^b| = 1`, so the angle between `ζ^a` and `ζ^b` is 120°, and likewise for the other pairs.
Such triangles exist only for `3 | N`, and they form one class. Only the rotations by `N/3` and `2N/3` fix
three-element sets, namely `N/3` of them each. By Burnside, `|Ω_N| = (N−1)(N−2)/6` for `3 ∤ N` and `(N−1)(N−2)/6 + 2/3` for `3 | N`.
In both cases the number of classes with `S_T ≠ 0` equals `⌊(N−1)(N−2)/6⌋ = ω`. ∎

## 7. Proof of Theorem 1

By Corollary 5.3, `Z_n(t) = R(t) · ∏_{S_T ≠ 0} (1 + t²|S_T|²)` with a polynomial `R`. By
Lemma 6.2 the product has degree `2ω`, and by Lemma 6.1 `Z_n` has degree at most `2ω`. So `R` is constant, and since
`Z_n(0) = 1` we have `R = 1`. Classes with `S_T = 0` contribute the factor `1`. ∎

## 8. Proof of Theorem 2 and Theorem 3

The Galois group of `Q(ζ)` consists of the maps `ζ ↦ ζ^u` with `u ∈ (Z/N)^×`. It is abelian and therefore
commutes with complex conjugation; so it maps `|S_T|² = S_T · S̄_T` to `|S_{uT}|²` and permutes `Ω_N`.
Every factor `1 + |S_T|²` is an algebraic integer.

**Symmetric classes.** A class is called symmetric if it coincides with its negative `−T`. These are
exactly the classes of `{−d, 0, d}` with `1 ≤ d ≤ ⌊(N−1)/2⌋`: if `−T = T + r`, then `x ↦ −x − r` is an involution
of the three-element set `T`, so it has a fixed point, which one shifts to `0`. These classes are pairwise
distinct, because the distances between the three points on the ring are `{d, d, N − 2d}`, and `d` is determined by this.
For them `S_T = 1 + 2cos(2πd/N)`. Their contribution to the product is `s_n`.

**Remaining classes.** They split into pairs `{T, −T}` with `|S_T| = |S_{−T}|`. Their contribution is `l_n²` with
`l_n = ∏_{pairs} (1 + |S_T|²)`.

`s_n` and `l_n` are algebraic integers and Galois-invariant (the Galois group preserves "symmetric" and permutes the
pairs), hence integers. Thus `#AP_n = s_n l_n²`.

**Recurrence for `s_n`.** We have `1 + x² = (1 − ix)(1 + ix)` and `1 − i(1 + 2c) = −i(2c + 1 + i)`. Let
`p_N(X) = ∏_{d=1}^{⌊(N−1)/2⌋} (X − 2cos(2πd/N))`. These polynomials satisfy `p_{N+2} = X p_N − p_{N−2}`
(Chebyshev). With `w_n = i^{⌊(N−1)/2⌋} p_N(−1−i)` we have `s_n = |w_n|²` and
`w_{n+2} = (1 − i) w_n + w_{n−2}`, `w_0 = 1`, `w_1 = 1 − i`, `w_2 = 2 − i`, `w_3 = 1 − 2i`.
If `λ₁, λ₂` are the roots of `λ² − (1−i)λ − 1`, then `|λ₁|² + |λ₂|² = 1 + √5`, `|λ₁λ₂| = 1`, and
`|w|²` satisfies, in steps of two, the recurrence with characteristic polynomial
`(X² − (1+√5)X + 1)(X² − (1−√5)X + 1) = X⁴ − 2X³ − 2X² − 2X + 1`. This is the recurrence from Theorem 2;
the initial values agree with A112835. ∎

**Theorem 3.** Let `N' = m + 3` be a divisor of `N = n + 3` and `k = N/N'`. The map `T ↦ kT` maps `Ω_{N'}`
injectively into `Ω_N` and preserves `S_T`. The quotient `#AP_n / #AP_m` is the product of the factors `1 + |S_T|²`
over the classes outside the image. The image consists of the classes with a representative in the subgroup
`kZ_N` and is Galois-invariant. So the quotient is a Galois-invariant algebraic integer, that is, an
integer. The same map preserves symmetric classes and pairs, so we also have `s_m | s_n` and `l_m | l_n`. ∎

## 9. Numerical verification

| Script | checks |
|---|---|
| `pillow.py` | region against A112833 for `n ≤ 14`; `#AP_n / s_n` is a perfect square |
| `verify_main.py` | Theorem 1 as a polynomial identity, all coefficients exact, `n ≤ 11` |
| `nullvec.py` | Theorem 4.3 for all classes and both signs, `n ≤ 14` |
| `degbound.py` | Lemma 6.1 (bound `= 2ω`) for `n ≤ 300` |
| `lpdual.py` | maximal number of vertical dominoes `= 2ω` (linear programme) for `n ≤ 12` |
| `gauss.py` | `det(P_n + iR_n) = l_n w_n` (Hanusa's matrix) for `n ≤ 30` |
| `check_lemmas.py` | Lemma 2.1, formula for `E`, Lemma 6.2, recurrence for `s_n` |

## 10. Open points

- The proof was found with AI assistance (Claude) and has not yet been checked by any human. A second,
  independent AI pass (own code without determinants, Theorem 1 exact up to `n = 13`) found no error of
  substance; its comments have been incorporated. The corresponding check scripts are in `review/`.
- The cosine product for `s_n` alone is known in a different context (OEIS A112835 refers to Mednykh–Mednykh,
  arXiv 1711.00175); I have not read that paper.
- Kasteleyn's theorem is assumed here as known. The Lean version does not need it: there
  `det = Σ` over tilings is proved directly for these regions (`DetPerm.lean`, `Kasteleyn.lean`).
- Lean formalisation: complete for Theorems 1–3, without `sorry`, standard axioms only.
- On the definition of the pillow: Hanusa (arXiv:math/0512060, introduction) defines `AP_n` as the union of the
  unit squares whose corners satisfy `|x + y| < n + 1` and `|3y − x| < n + 3`, with `2n` squares in the
  middle rows. Literally with `<` the middle rows would have length `2n − 2`; with `≤` the length `2n` is correct.
  `Shape.lean` proves: `region n` is exactly this region with `≤` (shifted by one cell,
  `mem_region_iff_hanusa`), and has the row shape of the OEIS description (`central_band`, `upper_row`, `lower_row`,
  `region_rot`). `SmallValues.lean` proves the first counts directly from the definition.
  An independent check pass (own counter following the OEIS description, `audit/`) found `region n` for
  `n ≤ 10` to be identical cell by cell and found the OEIS values for `n ≤ 11`.
- Tong's divisibility: F. Tong, Electron. J. Combin. 23(3) (2016) #P3.5 (arXiv:1406.0669), introduction; as
  open problem 29 in T. Lai, arXiv:2109.01466. Indexing there as here (`AP_n` has width `2n`).
- State of the literature (search of 11 December 2026): Propp's updated problem list (2015) and Lai's survey (2021)
  both list the two questions as open; in arXiv metadata and web search no proof and no product formula was found.
  Not checked: Google Scholar, MathSciNet, zbMATH.
- Theorem 3 is proved in Lean without orbits (`Tong.lean`): for `N = dM` the triples `dT + r` (`r < d`) yield the
  factor `A_M^N` in `A_N^N`; the rest is an algebraic integer, so `A_N / A_M` is rational and an integer.
- Values from the formula, cross-checked with the determinant (`next_values.py`) and equal to the OEIS entries
  (A112833 including b-file up to `n = 100`; compared up to `n = 22`): `#AP_15 = 3145 · 1730799376²`,
  `#AP_16 = 7561 · 29728075177²`, `#AP_17 = 9090 · 881736342784²`.
- Whether the product formula already appears in the literature is supported only by a search without hits.
