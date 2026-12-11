# Odd pillows: "a square times a small number" for all odd step lengths

English translation of `q-Kissen-Beweis.md` (the German original is authoritative where the two differ).

Status: 11 December 2026. Found with AI assistance (Claude). Formalised in Lean 4 (see the remark in Section 6), not yet checked by any human.
Checked numerically for `q = 3, 5, 7, 9` (scripts at the end).

## 1. Statement

Let `q = 2h − 1` be odd, `n ≥ 1`. The `q`-pillow `AP^q_n` consists of the cells `(x, y) ∈ Z²` with

- row `y = 1 + j` (`j ≥ 0`): `−n + qj ≤ x ≤ n − 1 − j`,
- row `y = −j` (`j ≥ 0`): `−n + j ≤ x ≤ n − 1 − qj`.

(`q = 3`: Aztec pillow, `q = 1`: Aztec diamond. For `q = 5, 7` the counts agree with OEIS A112836, A112839.)

`Z(t) = Σ_τ t^{v(τ)}` counts domino tilings by the number `v` of vertical dominoes.

**Cylinder polynomial.** Let `𝔓 = {m : |m| ≤ n + h − 2, m ≡ n + h (2)}` and `𝔔 = {m : |m| ≤ n + h − 1, m ≡ n + h − 1 (2)}`,
so `|𝔓| = n + h − 1`, `|𝔔| = n + h`. Let `B(μ)` be the `𝔔 × 𝔓` matrix with

`B(μ)[m, m ± 1] = 1`, `B(μ)[m, m ± q] = μ` (for `q = 1` added: `1 + μ`), otherwise `0`.

Let `g(μ) = g_{n,q}(μ) ∈ Z[μ]` be the greatest common divisor of the `n + h` maximal minors of `B(μ)`
(normalised to be primitive). We have `g(0) = ±1` and `deg g ≤ n + h − 1`.

**Theorem.** Let `M(μ)` be the Kasteleyn matrix from Section 3, `D₊, D₋ ∈ Z[μ]` its determinants on the functions that are
symmetric resp. antisymmetric under the rotation by 180° (Section 6), `G = gcd(D₊, D₋)` (primitive in `Z[μ]`)
and `S_± = D_±/G`. Then `G, S₊, S₋ ∈ Z[μ]` and

1. `Z(t) = ± G(it)² · S₊(it) · S₋(it)` (as polynomials in `t`),
2. `S₋(μ) = ± S₊(−μ)`, `G(−μ) = ± G(μ)`,
3. `S₊(μ) · S₋(μ)` divides `g(μ) · g(−μ)` in `Z[μ]`; in particular `deg(S₊S₋) ≤ 2n + q − 1`.

**Corollary (Hanusa, Conjecture 6.1, first and third part).** With `l = |G(i)|`, `a + bi = G(i)·S₊(i)` and
`s = |S₊(i)|²` we have: `l`, `a`, `b`, `s` are integers,

> `#AP^q_n = a² + b² = l² · s`, `l | a`, `l | b`, `s` is a sum of two squares, `s` divides `|g(i)|²`,

and `s ≤ 4^{n+h−1}`. So the number `s` grows at most exponentially in `n`, whereas `#AP^q_n` grows like
`exp(c·n²)`.

The decomposition of this theorem is not always Hanusa's decomposition: in the data, `l` for `q = 3, 5, 7` equals A112834,
A112837, A112840, with exceptions such as `q = 5, n = 7`, where here one obtains `l = 24`, `s = 25` (OEIS: `l = 12`, `s = 100`).
The sequel `OddPillows-Proof-2.md` gives the exact decomposition with Hanusa's numbers (`s = |χ_r(i)|²`), shows
`a + bi = D_π(i)` and proves the second part of the conjecture (limit of the quotients of `s`).

## 2. Coordinates

`s = x + y`, `m = x − qy + h`. Then `m − s = h − 2hy`. Let `Λ = {(s, m) ∈ Z² : m − s ≡ h (mod 2h)}`.

**Lemma 2.1.** `(x, y) ∈ AP^q_n` if and only if `|s| ≤ n` and `|m| ≤ n + h − 1`.

*Proof.* Row `y = 1 + j`: `x ≥ −n + qj ⇔ m ≥ −n − h + 1`; `x ≤ n − 1 − j ⇔ s ≤ n`. From the first it follows that
`s = m + 2hy − h ≥ −n + 1 + 2hj ≥ −n`, from the second `m = s − 2hy + h ≤ n − h − 2hj ≤ n + h − 1`.
Row `y = −j`: `x ≥ −n + j ⇔ s ≥ −n`; `x ≤ n − 1 − qj ⇔ m ≤ n + h − 1`; moreover `s = m − 2hj − h ≤ n − 1` and
`m = s + 2hj + h ≥ −n + h`. Conversely, for `y ≥ 1` the inequalities `m ≥ −n−h+1`, `s ≤ n` are exactly the
row bounds, for `y ≤ 0` they are `s ≥ −n`, `m ≤ n+h−1`. ∎

Neighbours of `(s, m)`: horizontal `(s ± 1, m ± 1)`, above `(s + 1, m − q)`, below `(s − 1, m + q)`.
Colour **P**: `s ≡ n (2)`, colour **Q**: `s ≡ n + 1 (2)`. For P-points of `Λ` we have `m ≡ n + h (2)`, for Q-points
`m ≡ n + h − 1 (2)`. Hence:

- `P = {(s, m) ∈ Λ : s ≡ n (2), |s| ≤ n, m ∈ 𝔓}`,
- `Q = {(s, m) ∈ Λ : s ≡ n + 1 (2), |s| ≤ n − 1, m ∈ 𝔔}`.

**Strip.** Let `P_∞`, `Q_∞` be the same sets without the condition on `|s|`. For `s`, the layer with this `s` is called
`P_s` resp. `Q_s`. The half-turn `R(s, m) = (−s, −m)` (in cells: `(x, y) ↦ (−1 − x, 1 − y)`) preserves `Λ`, `P`, `Q`,
`P_∞`, `Q_∞` and has no fixed cells. The shift `(s, m) ↦ (s + 2h, m)` (in cells: `(x + q, y + 1)`)
preserves `Λ`, `P_∞`, `Q_∞`.

## 3. The matrix and the equations

Let `M(μ)` be the `Q × P` matrix with `1` for horizontally and `μ` for vertically adjacent cells. `D(μ) = det M(μ) ∈ Z[μ]`.
By Kasteleyn (the region is simply connected, "horizontal 1, vertical i" is a Kasteleyn weighting)
we have `D(it) = c · Z(t)` with `|c| = 1`. Since `Z(0) = 1`, we have `D(0) = ±1`. In detail: the rows are intervals that
shrink, nested in one another, upwards and downwards, and the rows `y = 0, 1` are both `[−n, n−1]`; so the region
has no hole, and every bounded face of the cell graph is a unit square. Every row has even length
`2n − 2hj`, so there is exactly one tiling without vertical dominoes, and `|P| = |Q|`.

Let `A` be a commutative ring in which an element `μ` is chosen. For `φ : P_∞ → A` and a Q-cell `(s, m) ∈ Q_∞` let

> (★) `φ(s+1, m+1) + φ(s−1, m−1) + μ·[φ(s+1, m−q) + φ(s−1, m+q)] = 0`,

where terms with second coordinate outside `𝔓` count as `0`. For a Q-cell of the pillow, all its
neighbours from `P_∞` lie in `|s| ≤ n`, hence in the pillow. The kernel of `M(μ)` over `A` is therefore

`E = {φ : P → A : (★) at all cells of Q}`.

For `a ≤ b` (both `≡ n (2)`, also `±∞`) let `Sol[a, b]` be the set of `φ` on the P-layers `a ≤ s ≤ b` that satisfy (★) at
all Q-cells with `a < s < b`. So `E = Sol[−n, n]`.

**Upper boundary cells.** A Q-cell `(s, m)` is called an *upper boundary cell* if `m = n + h − 1`. It exists exactly for
`s ≡ n − 1 (mod 2h)`. At it, (★) reads: `λ_s(φ) := φ(s−1, n+h−2) + μ·φ(s+1, n−h) = 0`.

**Lemma 3.1 (forward extension).** Let `s ≡ n + 1 (2)`. The map `(s, m) ↦ (s+1, m+1)` is a bijection from
the non-upper cells of `Q_s` onto `P_{s+1}`. For every `φ` on `P_{s−1}` there is exactly one `φ` on `P_{s+1}` such that
(★) holds at all non-upper cells of `Q_s`.

*Proof.* If `(s, m) ∈ Q_s` with `m ≤ n + h − 3`, then `m + 1 ∈ 𝔓` and `(s+1, m+1) ∈ Λ`. Conversely, for
`(s+1, m') ∈ P_{s+1}` the point `(s, m'−1)` is in `Λ` with `|m' − 1| ≤ n + h − 1`, hence in `Q_s`, and not upper. Equation (★)
at `(s, m)` reads `φ(s+1, m+1) = −φ(s−1, m−1) − μφ(s−1, m+q) − μφ(s+1, m+1−2h)`. The last term belongs to a cell
of `P_{s+1}` with smaller `m` (or is absent). Ordered by increasing `m`, these equations determine `φ` on `P_{s+1}`
uniquely, and there is no further condition. ∎

Let `U` be the set of `φ` on the P-layers `s ≥ −n` that satisfy (★) at all **non-upper** Q-cells with `s > −n`.
By Lemma 3.1 the restriction `U → A^{P_{−n}}` is bijective; `U` is a free `A`-module of rank `K := |P_{−n}|`.
The shift `(Tφ)(s, m) = φ(s + 2h, m)` maps `U` into itself, and `λ_s ∘ T = λ_{s+2h}`.

**Lemma 3.2 (counting).** `K = ⌊(n−1)/h⌋ + 1`, and the pillow contains exactly `K` upper boundary cells, namely at
`s = s₀ + 2hj`, `0 ≤ j < K`, with `s₀ = n − 1 − 2h(K − 1)`. Here `s₀` is the smallest `s > −n` with `s ≡ n − 1 (2h)`.

*Proof.* `P_{−n}` consists of the `m = −n + h + 2hj` with `|m| ≤ n + h − 2`, that is, `0 ≤ j ≤ (n−1)/h`.
Upper boundary cells in the pillow: `s = n − 1 − 2hi` with `i ≥ 0` and `s ≥ −n + 1`, that is, `0 ≤ i ≤ (n−1)/h`. ∎

**Lemma 3.3.** The restriction `Sol[−n, ∞) → Sol[−n, n] = E` is bijective. Likewise `Sol(−∞, n] → E`.

*Proof.* Injective by Lemma 3.1. Surjective: let `φ ∈ E` and let `φ̃ ∈ U` be the extension of `φ|P_{−n}`. By the
uniqueness in Lemma 3.1, `φ̃ = φ` on `|s| ≤ n`. We have `λ_{s₀}(T^j φ̃) = λ_{s₀+2hj}(φ̃) = 0` for `0 ≤ j < K`,
because `φ ∈ E`. By Cayley–Hamilton, `T^K` on the free module `U` of rank `K` is an `A`-linear combination of
`T^0, …, T^{K−1}`. By induction it follows that `λ_{s₀}(T^j φ̃) = 0` for all `j ≥ 0`. These are all upper boundary cells with `s > −n`.
Hence `φ̃ ∈ Sol[−n, ∞)`. The second statement follows by applying `R`. ∎

## 4. The hidden shift

For `φ ∈ E` let `φ⁺ ∈ Sol[−n, ∞)` and `φ⁻ ∈ Sol(−∞, n]` be the extension. Set

`(T₊φ)(s, m) = φ⁺(s + 2h, m)`, `(T₋φ)(s, m) = φ⁻(s − 2h, m)` for `(s, m) ∈ P`.

Both are `A`-linear maps `E → E`.

**Lemma 4.1.** `T₋ T₊ = T₊ T₋ = id` and `R T₊ R = T₋`. (`R` acts on `E` by `(Rφ)(c) = φ(Rc)`.)

*Proof.* Let `ψ = T₊φ` and `χ(s, m) = φ⁺(s + 2h, m)` for `s ≥ −n − 2h`. Then `χ ∈ Sol[−n−2h, ∞)` and `χ = ψ` on
`|s| ≤ n`. By the mirrored version of Lemma 3.1, a solution on `[−n−2h, n]` is determined by its values on `|s| ≤ n`,
so `ψ⁻ = χ` on `−n − 2h ≤ s ≤ n`. Thus `(T₋ψ)(s, m) = χ(s − 2h, m) = φ(s, m)`. `T₊T₋ = id` follows
by the mirror-image argument. `R` interchanges `Sol[−n, ∞)` and `Sol(−∞, n]` and turns the shift by `+2h` into the shift by `−2h`. ∎

Write `T = T₊`. Then `T` is invertible and `R T R = T^{−1}`.

**Lemma 4.2.** For `ε ∈ {1, −1}` there is an injective `A`-linear map `ker(T − ε) → ker_A B(εμ)`.

*Proof.* Let `Tφ = εφ`. On `Sol[−n, ∞)`, `T` is the shift, and the restriction to `E` is injective, so
`φ⁺(s + 2h, m) = ε φ⁺(s, m)` for all `s ≥ −n`. For `(s, m) ∈ P_∞` let `y = (s − m + h)/(2h)`. Then
`Γ(m) := ε^{y} φ⁺(s, m)` depends only on `m` (`s ≥ −n` arbitrary). The four neighbours of a Q-cell `(s, m)` have the
`y`-values `y, y, y + 1, y − 1`. Equation (★), multiplied by `ε^{y}`, becomes
`Γ(m+1) + Γ(m−1) + εμ·[Γ(m−q) + Γ(m+q)] = 0`. Every `m ∈ 𝔔` occurs at some `s > −n`. Hence `B(εμ)Γ = 0`.
From `Γ = 0` it follows that `φ⁺ = 0`. ∎

## 5. Two auxiliary lemmas from linear algebra

Let `μ₀ ∈ C`, `k ≥ 1`, `A = C[μ]/((μ − μ₀)^k)`.

**Lemma 5.1.** (a) Let `X` be a square matrix over `C[μ]` with `det X ≠ 0` and `k ≥ ord_{μ₀} det X`. Then
`dim_C ker_A X = ord_{μ₀} det X`.
(b) Let `B` be an `(r+1) × r` matrix over `C[μ]` whose maximal minors do not all vanish, with greatest common
divisor `g`. Then `dim_C ker_A B ≤ ord_{μ₀} g`.

*Proof.* Smith normal form `X = V·diag(d₁, …, d_r)·W` with `V, W` invertible over `C[μ]`. The kernel over `A` is isomorphic
to `⊕ {a ∈ A : d_i a = 0}`, and this summand has dimension `min(k, ord_{μ₀} d_i)`. In (a), `Σ ord d_i = ord det X ≤ k`.
In (b), the Smith normal form of the `(r+1) × r` matrix has the diagonal `d₁, …, d_r` above a zero row, all `d_i ≠ 0`,
and `g = ∏ d_i` up to a constant. (The gcd over `C[μ]` and the primitive gcd over `Z[μ]` differ only by
a constant.) ∎

**Lemma 5.2.** Let `E` be a finite-dimensional `C`-vector space, `R` an involution, `T` invertible with `RTR = T^{−1}`.
Let `E^±` be the eigenspaces of `R`. Then `|dim E⁺ − dim E⁻| ≤ dim ker(T − 1) + dim ker(T + 1)`.

*Proof.* `N = T − T^{−1}` satisfies `RNR = −N`, so it maps `E⁺` to `E⁻` and `E⁻` to `E⁺`. From the rank–nullity theorem:
`dim E⁺ ≤ dim E⁻ + dim ker N`, and likewise the other way round. `ker N = ker(T² − 1) = ker(T − 1) ⊕ ker(T + 1)`. ∎

## 6. Proof of the theorem

**Decomposition by `R`.** `R` commutes with `M(μ)`. In the bases `e_c + e_{Rc}` resp. `e_c − e_{Rc}` (for `P` and for `Q`;
`c` runs through one representative per orbit) `M` splits into two blocks `M₊, M₋` with integer polynomial entries
`M_±[a, b] = M[a, b] ± M[a, Rb]`. The two changes of basis have the same determinant `± 2^{|P|/2}`, so

`D = ± D₊ D₋`, `D_± = det M_± ∈ Z[μ]`, `D_±(0) = ±1`.

**Symmetry `μ ↦ −μ`.** Let `σ` be multiplication by `(−1)^y`. Then `σ M(μ) σ = M(−μ)` and `σR = −Rσ`. So `σ` maps
symmetric functions to antisymmetric ones, and `D₋(μ) = ± D₊(−μ)`.

**Orders.** Let `μ₀ ∈ C`, `k ≥ ord_{μ₀} D`, `A = C[μ]/((μ − μ₀)^k)`, `E = ker_A M`. Then `E = E⁺ ⊕ E⁻` with
`E^± = ker_A M_±`, and by Lemma 5.1(a) `dim E^± = ord_{μ₀} D_±`. On `E`, `T` and `R` act as in Section 4,
`A`-linearly, hence `C`-linearly. Lemma 5.2, Lemma 4.2 and Lemma 5.1(b) give

`|ord_{μ₀} D₊ − ord_{μ₀} D₋| ≤ ord_{μ₀} g(μ) + ord_{μ₀} g(−μ)`.

(The maximal minors of `B(μ)` do not all vanish: `B(0)` without the row belonging to the smallest `m ∈ 𝔔` is an upper
triangular matrix with ones on the diagonal. Hence `g(0) = ±1`.)

**Assembly.** Let `G = gcd(D₊, D₋)` in `Q[μ]`, chosen as a primitive polynomial in `Z[μ]`, and `S_± = D_±/G`. Since
`D_±(0) = ±1`, the `D_±` are primitive, so by Gauss `S_± ∈ Z[μ]` and `G(0) = ±1`. `S₊` and `S₋` are coprime, so
`ord_{μ₀}(S₊S₋) = |ord_{μ₀} D₊ − ord_{μ₀} D₋|` for every `μ₀`. With the inequality above, `S₊S₋` divides the polynomial
`g(μ)g(−μ)` in `C[μ]`, hence in `Q[μ]`, and by Gauss in `Z[μ]`. This is part 3; `deg g ≤ |𝔓| = n + h − 1`.
Part 1: `D = ± G² S₊ S₋` and `D(it) = c·Z(t)`; comparison at `t = 0` shows `c = ±1`. Part 2: from `D₋(μ) = ± D₊(−μ)` it follows that
`G(−μ) = ± G(μ)` and `S₋(μ) = ± S₊(−μ)`. ∎

**Proof of the corollary.** `G` is even or odd, so `G(i) ∈ Z ∪ iZ` and `l = |G(i)| ∈ Z`. `S₋(i) = ± S₊(−i)` is,
up to sign, conjugate to `S₊(i)`. Hence `#AP = Z(1) = |D(i)| = l² |S₊(i)|² = l² s`, and
`a + bi = G(i) S₊(i)` has `a² + b² = #AP` as well as `l | a`, `l | b`, because `S₊(i) ∈ Z[i]`. `s = |S₊(i) S₋(i)|` divides
`|g(i) g(−i)| = |g(i)|²` in `Z[i]`, and both are integers, hence in `Z`. We have `g(i) ≠ 0`: if
`g(i) = 0`, then `B(i)` would have a kernel vector `Γ ≠ 0` over `C`; then `φ(s, m) = Γ(m)` is a solution of (★) on the whole
strip at `μ = i`, its restriction to the pillow lies in the kernel of `M(i)`, and by Lemma 3.1 it is not zero
(otherwise `φ = 0` on all layers `s ≥ −n`, hence `Γ = 0`). This contradicts `D(i) ≠ 0` (there is a tiling).
So from `s | |g(i)|²` it also follows that `s ≤ |g(i)|²`. For the bound: write the maximal
minors of `B(μ)` as `g · r_j` with `r_j ∈ Z[μ]` without a common divisor. Then `r_j(i) ≠ 0` for some `j` (otherwise
`μ² + 1` would divide all `r_j`), so `|r_j(i)| ≥ 1` and `|g(i)| ≤ |g(i) r_j(i)|`. By Hadamard, the absolute value of this minor of `B(i)`
is at most `2^{n+h−1}` (every row has Euclidean norm at most 2). Hence `s ≤ |g(i)|² ≤ 4^{n+h−1}`. ∎

**Remark (Lean).** The theorem is formalised in Lean 4 (`Mathebeweise/QPillow/`): `QPillow.core` (divisibility),
`QPillow.structure_thm` (`G`, `S₊`, `S₋` as above) and `QPillow.hanusa_sharp` (the statement about the count with
`s ≤ 4^{n+h−1}`, via the Hadamard inequality `QPillow.hadamard`). `QPillow.hanusa` is an older version with the
weaker bound `2 · 16^{n+h−1}`. `QPillow/Small.lean` proves 16 values of `numTilings` against the OEIS.

## 7. Remarks

- For `q = 3` this gives a second proof of the square part of Propp's conjecture, without a product formula. It does not
  yield the recursion for `s_n`.
- For `q = 5, 7` there is no product formula over roots of unity: the zeros of `Z` do not lie in
  cyclotomic fields (`qfactors.py`, discriminants with large prime factors).
- For `q ≥ 3`, in almost all computed cases equality `S₊S₋ = ± g(μ)g(−μ)` holds in part 3. Exceptions: `q = 5, n = 7` and
  `q = 7, n = 5`. For `q = 1` it never holds from `n = 2` on. Whether `S₊ = ± g` holds "generically" in a suitable sense is open.
- To put this in context: `l | a`, `l | b` and "`s` is a sum of two squares" follow immediately from the definitions. The content of the
  theorem is that `s` is small (part 3). Hanusa's `s` is determined only through data; at `q = 5, n = 7` our
  `s = 25` differs from his `s = 100`.
- Independent cross-check (separate code in `review-q/`, also kernels over `F_p[x]/((x−μ₀)^k)` and over `C`): no error
  of substance found; the comments have been incorporated.
- Hanusa's statement about the limit of the quotients of `s` is proved in the sequel `OddPillows-Proof-2.md` (Theorem B).

## 8. Numerical checks

| Script | checks |
|---|---|
| `qpillow.py` | region against OEIS (`q = 5`: `n ≤ 12`, `q = 7`: `n ≤ 10`) |
| `qsym.py` | `D = ± D₊D₋`, `G = gcd(D₊, D₋)`, `D₊(i) = a + bi`, `a² + b² = #AP`, `G(i)` real or purely imaginary |
| `qcyl.py` | `S₊S₋` divides `g(μ)g(−μ)` for `q = 3` (`n ≤ 8`), `5` (`n ≤ 11`), `7` (`n ≤ 10`), `9` (`n ≤ 9`) |
| `qmodes.py` | kernel vectors have the form `Θ^y · Γ(m)` with `|Θ| = 1` |
