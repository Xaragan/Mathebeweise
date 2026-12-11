# Odd pillows: the exact decomposition `#AP = l² · s` and the limit 2

English translation of `q-Kissen-Hanusa-exakt.md` (the German original is authoritative where the two differ).

Continuation of `OddPillows-Proof-1.md` (referred to below as **[I]**). Notation as there: `q = 2h − 1` odd, `n ≥ 1`,
coordinates `s = x + y`, `m = x − qy + h`, pillow `|s| ≤ n`, `|m| ≤ n + h − 1`, equation (★), half-turn `R`,
shift `T`, determinants `D₊, D₋ ∈ Z[μ]` on the `R`-symmetric and the `R`-antisymmetric functions respectively.

Throughout, let

`r = n + h − 1`, `π = (−1)^{r+1}`.

## 1. Statements

**The cylinder matrix and its square block.** `𝔓 = {m ≡ r − 1 (2), |m| ≤ r − 1}` (`r` sites),
`𝔔 = {m' ≡ r (2), |m'| ≤ r}` (`r + 1` sites). `B(μ)` is the `𝔔 × 𝔓` matrix with entry `1` for `|m − m'| = 1` and
`μ` for `|m − m'| = q` (as in [I]). The reflection `m ↦ −m` preserves `𝔓`, `𝔔` and `B`. For `ε = ±1` let `𝔓^ε` be the space of
functions `Γ` on `𝔓` with `Γ(−m) = εΓ(m)`, and likewise `𝔔^ε`. Then `B(𝔓^ε) ⊆ 𝔔^ε`. Counting (`0 ∈ 𝔓` exactly for `r` odd,
`0 ∈ 𝔔` exactly for `r` even):

| | `dim 𝔓^π` | `dim 𝔔^π` | `dim 𝔓^{−π}` | `dim 𝔔^{−π}` |
|---|---|---|---|---|
| `r` odd, `π = +1` | `(r+1)/2` | `(r+1)/2` | `(r−1)/2` | `(r+1)/2` |
| `r` even, `π = −1` | `r/2` | `r/2` | `r/2` | `r/2 + 1` |

So on the `π`-symmetric functions `B` is square. Let `F = F_r(μ)` be the matrix of `B : 𝔓^π → 𝔔^π`:
columns with respect to the basis `e_m + π e_{−m}` (`m ∈ 𝔓, m > 0`) and, for `r` odd, `e_0`; rows `m' ∈ 𝔔`, `m' > 0`. Set

`χ_r(μ) = det F_r(μ) ∈ Z[μ]`, size `k = ⌈r/2⌉`.

**Theorem A.** For all odd `q ≥ 1` and all `n ≥ 1`,

`D_π(μ) = L(μ) · χ_r(μ)` with `L ∈ Z[μ]` and `L(−μ) = L(μ)`.

(`D_π` is `D₊` for `r` odd and `D₋` for `r` even.)

**Corollary A.** Let `l = |L(i)|` and `s = |χ_r(i)|²`. Then `L(i) ∈ Z`, `l ∈ N`, and

`#AP^q_n = l² · s`, `D_π(i) = a + bi = L(i) · χ_r(i)`, hence `#AP^q_n = a² + b²`, `l | a`, `l | b`,

`s = c² + d²` with `χ_r(i) = c + di`, and `s ≤ 4^{n+h−1}`.

**Theorem B (limit).** Let `q ≥ 3` be odd, `s_n = |χ_{n+h−1}(i)|²`. The polynomial
`P(w) = i + w^{h−1} + w^h + i·w^{2h−1}` has the simple root `−1` and otherwise `h − 1` pairs `w_j, 1/w_j` of simple
roots with `|w_j| > 1`. With `ρ_q = ∏_j |w_j|²` we have

`s_{n+2} / s_n → ρ_q` and `s_n² / (s_{n−1} · s_{n+1}) → 2` for `n + h` even, `→ 1/2` for `n + h` odd.

**Comparison with Hanusa (Conjecture 6.1).** Hanusa does not define `l_{n,q}` and `s_{n,q}`; he gives tables (OEIS
A112834–A112844). The numbers defined here agree with all values published there (Section 8):
`s` in all 128 terms with `n ≥ 1` for `q = 3, 5, 7, 9` (the terms for `n = 0` are `1` and agree as well), `l` in
all 109 terms of A112834, A112837, A112840, A112843. For these `l, s`, Theorem A, Corollary A
and Theorem B prove all three parts of the conjecture. On the second part: Hanusa's quotient "`s_{2n+1}/s_{2n}` to `s_{2n+2}/s_{2n+1}`"
is `s_N²/(s_{N−1}s_{N+1})` with `N = 2n + 1`; it tends to `2` for `q ≡ 1 (mod 4)` and to `1/2` for
`q ≡ 3 (mod 4)` (in that case the reciprocal quotient has limit `2`). His table of the limits `ρ` of
`s_n/s_{n−2}` (`2.890053636`, `3.0821372`, `3.145`, `3.18`) fits `ρ_3 = 2.8900536…`, `ρ_5 = 3.0821372…`,
`ρ_7 = 3.1430107…`, `ρ_9 = 3.1690303…`; the last two table values are only estimated there to two or three
digits.

## 2. The block `F` at `μ = 0` and the left kernel of `B`

**Lemma 2.1.** `χ_r(0) = ±1`. In particular, `χ_r ≠ 0` and `χ_r` is primitive.

*Proof.* At `μ = 0` we have `(FΓ)(m') = Γ(m'+1) + Γ(m'−1)` for `m' ∈ 𝔔`, `m' > 0`. Order the rows decreasingly,
`m' = r, r−2, …`. Row `r` contains only `Γ(r−1)`. Every further row `m'` contains `Γ(m'+1)` (which has already occurred) and
`Γ(m'−1)` with coefficient `1`; here `m' − 1 ≥ 0`, and `m' − 1 = 0` occurs only for `r` odd (basis vector `e_0`).
The unknowns `Γ(m'−1)` run through exactly the basis. The matrix is triangular with ones on the diagonal. ∎

**Lemma 2.2.** Let `c : 𝔔 → C[μ]` with `c · B(μ) = 0` (left kernel over `C[μ]`). Then `c(−m') = −π · c(m')`.

*Proof.* `B` splits into the blocks `F : 𝔓^π → 𝔔^π` and `F' : 𝔓^{−π} → 𝔔^{−π}`. Decompose `c = c^π + c^{−π}`. Then
`c^π F = 0`, and since `det F = χ_r ≠ 0` it follows that `c^π = 0`. ∎

**Lemma 2.3.** `χ_r` divides, in `Z[μ]`, every maximal minor of `B`. With `g(i) ≠ 0` from [I], we therefore have `χ_r(i) ≠ 0`.

*Proof.* In the bases consisting of symmetric and antisymmetric vectors, `B' = UBV = F ⊕ F'` with constant matrices
`U, V` invertible over `Q`. If one deletes a row of the block `F'` in `B'`, the minor is
`χ_r` times a maximal minor of `F'`; if one deletes a row of the block `F`, the remainder has rank at most
`(k − 1) + dim 𝔓^{−π} = r − 1`, and the minor is `0`. By Cauchy–Binet the maximal minors of `B = U^{−1}B'V^{−1}`
are rational linear combinations of those of `B'`, hence divisible by `χ_r` in `Q[μ]`, and, because `χ_r` is primitive, also in
`Z[μ]`. ∎

## 3. Solutions on the whole strip, with values in a module

Let `O = C[μ]`. In [I], Sections 3 and 4, one may replace `A` by an arbitrary `O`-module `N`: functions
`φ : P_∞ → N`, equation (★) with the action of `μ` on `N`. Lemma 3.1 (unique continuation, triangular shape with
coefficients in `O`) and Lemma 3.3 (Cayley–Hamilton for the `K × K` matrix over `O` that describes `T` on `U ≅ N^K`)
hold with the same proofs; the free module `A^K` is replaced by `N^K`, and `T` is given by
the same matrix over `O`. From Lemma 3.3 it follows:

**Lemma 3.1'.** Let `W_N` be the set of all `φ : P_∞ → N` that satisfy (★) at all cells of `Q_∞`. The restriction
`W_N → E_N` (kernel of `M(μ)` on `N`-valued functions on `P`) is bijective.

*Proof.* Injective: Lemma 3.1 in [I] forwards and, with `R`, backwards. Surjective: for `φ ∈ E_N` let `φ⁺`, `φ⁻` be the
continuations from Lemma 3.3. They agree on `|s| ≤ n`; the function put together from them satisfies (★) everywhere, because
every Q-cell lies with all its neighbours in `s ≥ −n` or in `s ≤ n`. ∎

On `W_N` act `(Tφ)(s, m) = φ(s + 2h, m)` and `(Rφ)(c) = φ(Rc)`, with `R² = 1`, `R T R = T^{−1}`. Under
`W_N ≅ E_N` these are `T = T₊` and `R` from [I].

**Cylinder solutions.** `φ ∈ W_N` satisfies `Tφ = φ` if and only if `φ(s, m) = Γ(m)` depends only on `m`; (★) then says
`B(μ)Γ = 0`. Hence

`ker(T − 1 | W_N) ≅ ker_N B(μ) = {Γ : 𝔓 → N, BΓ = 0}`, and `R` corresponds to the reflection `Γ(m) ↦ Γ(−m)`. (3.1)

In particular `ker(T − 1)^π ≅ ker_N F` (the `R`-eigenspace for the eigenvalue `π`).

**The local module.** Fix `μ₀ ∈ C`, `x = μ − μ₀`, and let `N = O[x^{−1}]/O`. Every element of `N` is annihilated by a
power of `x`; `N_k = x^{−k}O/O ≅ O/x^k = A_k`. `N` is a divisible, hence injective, `O`-module
(multiplication by `x` is surjective, multiplication by a polynomial coprime to `x` is bijective). Every `φ ∈ W_N`
is determined by finitely many values (Lemma 3.1'), so `W_N = ⋃_k W_{N_k}`, and `W_{N_k} ≅ E_{A_k}`. By [I],
Lemma 5.1(a) and Section 6, the ascending spaces `W_{N_k}^±` have, for all `k ≥ ord_{μ₀} D`, the same dimension
`ord_{μ₀} D_±`; the union is therefore stationary (likewise for `ker_N F = ⋃_k ker_{N_k} F`), and for `k ≥ ord_{μ₀} D` we have

`dim_C W_N^± = dim_C E_{A_k}^± = ord_{μ₀} D_±`, `dim_C ker_N F = ord_{μ₀} χ_r`. (3.2)

## 4. Purity: `R` acts on `W_N / (T − 1)W_N` as `π`

(In this section `x` denotes an element of `O^{(P_∞)}`, no longer `μ − μ₀`; `R` and `Θ` denote both
the maps of the cells and the induced module maps.)

Let `C` be the `O`-module with generators `e_c` (`c ∈ P_∞`) and relations

`g_d = e_{(s+1,m+1)} + e_{(s−1,m−1)} + μ·[e_{(s+1,m−q)} + e_{(s−1,m+q)}]` for `d = (s, m) ∈ Q_∞`

(terms outside the strip are absent). So `C = O^{(P_∞)} / G`, `G` the span of the `g_d`. By definition,
`Hom_O(C, N) = W_N`. The shift `Θ e_{(s,m)} = e_{(s+2h,m)}` and the half-turn `R e_c = e_{Rc}` are
`O`-linear automorphisms of `O^{(P_∞)}` that preserve `G` (`Θ g_d = g_{d+(2h,0)}`, `R g_d = g_{Rd}`), with
`RΘR = Θ^{−1}`. On `W_N = Hom(C, N)` they induce `T` and `R`.

Let `ρ : O^{(P_∞)} → O^𝔓`, `e_{(s,m)} ↦ e_m`, and likewise `ρ : O^{(Q_∞)} → O^𝔔`. Two facts about finitely supported
functions on a disjoint union of copies of `Z` (the orbits of `Θ`):

- (i) `Θ − 1` is injective.
- (ii) `ρ(z) = 0` (all orbit sums zero) if and only if `z = (Θ − 1)z'` for some finitely supported `z'`.

Furthermore `ρ(Σ_d z_d g_d) = ρ(z) · B` (the row `m'` of `B` is `ρ(g_d)` for every `d` above `m'`).

**Lemma 4.1.** On `C₁ = ker(Θ − 1 | C)`, `R` acts as multiplication by `π`.

*Proof.* Let `x ∈ O^{(P_∞)}` with `(Θ − 1)x ∈ G`, that is, `(Θ − 1)x = Σ_d z_d g_d` with finitely supported `z`. Applying
`ρ` gives `0 = ρ(z)·B`, so `ρ(z)` lies in the left kernel of `B` over `O`, and by Lemma 2.2
`ρ(z)(−m') = −π ρ(z)(m')`. Apply `R`: `(Θ^{−1} − 1)Rx = Σ_d z_d g_{Rd}`, hence
`(Θ − 1)Rx = −Θ Σ_d z_d g_{Rd} = Σ_d z'_d g_d` with `z'_d = −z_{R(d − (2h,0))}`. We have `ρ(z')(m') = −ρ(z)(−m') = π ρ(z)(m')`.
For `x' = Rx − πx` and `z'' = z' − πz` we therefore have `(Θ − 1)x' = Σ_d z''_d g_d` and `ρ(z'') = 0`. By (ii),
`z'' = (Θ − 1)z'''`, hence `(Θ − 1)(x' − Σ_d z'''_d g_d) = 0`, and by (i) `x' = Σ_d z'''_d g_d ∈ G`. This means
`Rx = πx` in `C`. ∎

**Lemma 4.2 (purity).** For all `φ ∈ W_N`, `Rφ − πφ ∈ (T − 1)W_N`.

*Proof.* `ψ = Rφ − πφ : C → N` vanishes on `C₁`, since `ψ(x) = φ(Rx − πx) = 0` for `x ∈ C₁` (Lemma 4.1).
Hence `ψ` factorises through `C/C₁ ≅ (Θ − 1)C ⊆ C`: there is `ψ₀ : (Θ − 1)C → N` with `ψ₀((Θ − 1)x) = ψ(x)`. Because `N`
is injective, `ψ₀` extends to `ψ₁ : C → N`. Then `ψ₁ ∈ W_N` and `ψ₁ ∘ (Θ − 1) = ψ`, that is, `(T − 1)ψ₁ = ψ`. ∎

## 5. A trace formula

**Lemma 5.1.** Let `V` be a finite-dimensional `C`-vector space, `T` invertible, `R² = 1`, `RTR = T^{−1}`, and suppose there is
`τ ∈ {1, −1}` with `(R − τ)V ⊆ (T − 1)V`. Let `V₁` be the generalised eigenspace of `T` for the eigenvalue `1`. Then `V₁`
is stable under `R` and

`tr(R | V₁) = τ · dim ker(T − 1)^τ`,

where `ker(T − 1)^τ = {v : Tv = v, Rv = τv}`.

*Proof.* `R` maps the generalised eigenspace for `λ` onto the one for `λ^{−1}`, hence `V₁` into itself. On the other
generalised eigenspaces `T − 1` is invertible, so `V₁/(T−1)V₁ ≅ V/(T−1)V`, and `R` acts on it as `τ`. Let
`ν = T − 1` on `V₁` (nilpotent), `I_j = ν^j V₁`. From `Rν = (T^{−1} − 1)R = −T^{−1}νR` it follows that `R I_j = I_j`. On
`gr_j = I_j / I_{j+1}`, `ν` induces a surjection `gr_j → gr_{j+1}`, and `T^{−1}` acts on `gr_{j+1}` as the identity
(`T^{−1} − 1 = −T^{−1}ν`). Hence `Rν = −νR` on the `gr_j`, and with `R = τ` on `gr_0` it follows by induction that `R = (−1)^j τ` on
`gr_j`. With `d_j = dim gr_j`: `tr(R | V₁) = τ Σ_j (−1)^j d_j`.

Let `K = ker ν` (stable under `R`). The map `(K ∩ I_j)/(K ∩ I_{j+1}) → gr_j` is injective with image
`ker(gr_j → gr_{j+1})`: if `v ∈ I_j` with `νv ∈ I_{j+2} = νI_{j+1}`, then `v − v' ∈ K ∩ I_j` for some `v' ∈ I_{j+1}`.
So this quotient has dimension `d_j − d_{j+1}`, and `R` acts on it as `(−1)^j τ`. Consequently
`dim K^τ = Σ_{j even} (d_j − d_{j+1}) = Σ_j (−1)^j d_j`. ∎

## 6. Proof of Theorem A and Corollary A

Fix `μ₀ ∈ C` and `N` as in Section 3, `V = W_N` (finite-dimensional by (3.2)).

**Eigenvalue 1.** By Lemma 4.2, Lemma 5.1 is applicable with `τ = π`. With (3.1), (3.2):

`tr(R | V₁) = π · dim ker_N F = π · ord_{μ₀} χ_r(μ)`.

**Eigenvalue −1.** Let `(Jφ)(x, y) = (−1)^y φ(x, y)`. In (★) the horizontal neighbours have the same `y`, the
vertical ones `y ± 1`. So `J` maps the solutions for `μ` bijectively onto the solutions for `−μ`; more precisely
`J : W_N → W_{N'}`, where `N'` is the module `N` with the action `μ ↦ −μ`, that is, the local module at the point `−μ₀`.
The shift changes `y` by 1, the half-turn maps `y` to `1 − y`: `J T J^{−1} = −T`, `J R J^{−1} = −R`.
The generalised eigenspace `V_{−1}` of `T` goes to the one for the eigenvalue `1` at the point `−μ₀`, and

`tr(R | V_{−1}) = −π · ord_{−μ₀} χ_r(μ) = −π · ord_{μ₀} χ_r(−μ)`.

**Remaining eigenvalues.** For `λ ≠ ±1`, `R` interchanges the generalised eigenspaces for `λ` and `λ^{−1}`; their contribution to the
trace is `0`.

Together, with (3.2):

`ord_{μ₀} D₊ − ord_{μ₀} D₋ = tr(R | V) = π · [ord_{μ₀} χ_r(μ) − ord_{μ₀} χ_r(−μ)]` for all `μ₀ ∈ C`. (6.1)

Moreover `ord_{μ₀} D_π = dim V^π ≥ dim ker(T−1)^π = ord_{μ₀} χ_r` for all `μ₀`. Hence `χ_r` divides, in `C[μ]` and
therefore in `Q[μ]`, the polynomial `D_π`. Let `L = D_π/χ_r ∈ Q[μ]`. Because `χ_r` is primitive (Lemma 2.1), `L ∈ Z[μ]`
(Gauss). By [I], `D_{−π}(μ) = ±D_π(−μ)`. From (6.1) it follows that `ord_{μ₀} L(μ) = ord_{μ₀} D_π − ord_{μ₀} χ_r(μ)
= ord_{μ₀} D_{−π} − ord_{μ₀} χ_r(−μ) = ord_{μ₀} L(−μ)` for all `μ₀`. Hence `L(−μ) = c·L(μ)` with a constant `c`.
Since `D(0) = ±1`, we have `L(0) ≠ 0`, hence `c = 1`. ∎

*Proof of Corollary A.* `L` is even with integer coefficients, so `L(i) ∈ Z`. By [I],
`#AP = |D(i)| = |D₊(i)|·|D₋(i)|` and `|D_{−π}(i)| = |D_π(−i)| = |D_π(i)|` (real coefficients). Hence
`#AP = |D_π(i)|² = L(i)² |χ_r(i)|²`. The bound: by Lemma 2.3, `m_a = χ_r · m'_a` for every maximal minor,
by [I] there is an `a` with `m_a(i) ≠ 0`, and `|m_a(i)| ≤ 2^r` (Hadamard). `m'_a(i)` is a non-zero
Gaussian integer, hence `|χ_r(i)| ≤ |m_a(i)| ≤ 2^r`. ∎

## 7. Proof of Theorem B

### 7.1 A determinant formula

Let `h ≥ 2`, `μ ∈ C`, `μ ≠ 0`, and `P_μ(w) = μ + w^{h−1} + w^h + μ w^{2h−1}`. We have `P_μ(−1) = 0` and
`w^{2h−1}P_μ(1/w) = P_μ(w)`. **Hypothesis (V):** the remaining roots are `w_1^{±1}, …, w_{h−1}^{±1}`, all `2h − 2`
distinct and different from `±1`. Choose `v_j` with `v_j² = w_j`.

**Lemma 7.1.** Let `h ≥ 2`. Under (V) and for `r ≥ q + 1`,

`|χ_r(μ)| = |μ|^k · |det[v_j^{r+2a} + π v_j^{−(r+2a)}]| / |det[v_j^{b_a} + π v_j^{−b_a}]|`

(determinants over `j, a = 1, …, h−1`), with `b_a = 2a − 1` for `r` odd and `b_a = 2a` for `r` even. The denominator
is non-zero.

*Proof.* For sequences `u` on `𝔓_∞ = r − 1 + 2Z` let `(𝔅u)(m') = u(m'+1) + u(m'−1) + μ[u(m'+q) + u(m'−q)]`,
`m' ∈ r + 2Z`. For `v ≠ 0` we have `𝔅(v^m) = v^{m'−q} P_μ(v²)`. Hence

`U_j(m) = v_j^m + π v_j^{−m}` (`1 ≤ j ≤ h − 1`) and `U_0(m) = i^m`

are solutions of `𝔅u = 0`. They are `π`-symmetric (`u(−m) = π u(m)`): for `U_0` because `i^{−m} = (−1)^m i^m` and
`(−1)^m = (−1)^{r−1} = π` on `𝔓_∞`.

*Elimination.* (Here `h ≥ 2` is used: then `m' + q ≠ m' + 1`, and the coefficient of `Γ(m'+q)` is exactly `μ`.
The hypothesis `r ≥ q + 1` ensures `k ≥ h`, that the free sites lie in `𝔓`, and that `m' − q ≥ −(r−1)` holds for
all rows. Numerically the formula holds for all `r ≥ 1`; it is needed only for large `r`.) Let `m'_0 = 1` for `r` odd, `m'_0 = 2` for `r` even (the smallest positive site of `𝔔`). The
unknowns of `F` are `Γ(m)`, `m ∈ 𝔓`, `m ≥ 0`; the equations are `m' = m'_0, m'_0 + 2, …, r`. Let the *free*
unknowns be the `Γ(m)` with `m < m'_0 + q` (these are `m = 0, 2, …, q−1` and `1, 3, …, q` respectively, `h` of them in each case). For
`m' ≤ r − 1 − q` the equation `m'` contains the unknown `Γ(m'+q)` with coefficient `μ`, and all other unknowns
in it have smaller index (after reflection into `m ≥ 0`). These `k₁ = k − h` equations therefore determine, for given
free values, the remaining unknowns uniquely, in triangular fashion with diagonal `μ`. The solution is the restriction of the
unique `π`-symmetric sequence `u` on `𝔓_∞` with the given free values and `𝔅u(m') = 0` for all
`m' ≥ m'_0`. (Then `𝔅u = 0` holds everywhere: for `m' < 0` by reflection, for `m' = 0`, `r` even, because of the
antisymmetry.) The space `𝔏` of the `π`-symmetric solutions of `𝔅u = 0` is therefore `h`-dimensional, parametrised
by the free values.

In the last `h` equations `m' = r + 1 − q + 2(a − 1)`, `a = 1, …, h`, exactly the terms beyond `r − 1` are missing
compared with `𝔅u(m') = 0`: `μ u(m' + q)` and, only for `m' = r`, `u(r + 1)`. With `ω_a = u(r + 2a − 1)` the value of
equation `a` on `Γ = u|𝔓` is therefore `−μ ω_a − [a = h]·ω_1`. The matrix `ω ↦ −(μ ω_a + [a = h] ω_1)_a` is triangular with
determinant `(−μ)^h`.

If one writes `F` in the coordinates (free values, values of the first `k₁` equations) instead of (free values, remaining
unknowns), this changes the determinant by the factor `±μ^{k₁}`, and `F` becomes block triangular with the block
"free values `↦` last `h` equations when the first equations vanish". Hence

`det F = ± μ^{k₁} · μ^h · det 𝔊 = ± μ^k det 𝔊`, `𝔊 : 𝔏 → C^h`, `u ↦ (u(r+1), u(r+3), …, u(r+q))`,

where `det 𝔊` is meant with respect to the coordinates "free values" on `𝔏`. If `U_0, …, U_{h−1}` are linearly independent,
then

`det 𝔊 = det[U_j(r + 2a − 1)]_{0 ≤ j < h, 1 ≤ a ≤ h} / det[U_j(β_a)]_{0 ≤ j < h, 1 ≤ a ≤ h}`,

`β_a` the free sites (`β_a = 2a − 2` and `2a − 1` respectively).

*Simplification.* `U_j(m) + U_j(m+2) = (v_j + v_j^{−1})·(v_j^{m+1} + π v_j^{−(m+1)})` for `j ≥ 1` and
`U_0(m) + U_0(m+2) = 0`. If in both determinants one replaces the column `a ≥ 2` by the sum of the columns `a − 1` and
`a` (from right to left), the row `j = 0` becomes `(U_0(·), 0, …, 0)`, and expanding gives

`det[U_j(t + 2a − 2)]_{j,a} = U_0(t) · ∏_{j≥1}(v_j + v_j^{−1}) · det[v_j^{t+2a−1} + π v_j^{−(t+2a−1)}]_{1 ≤ j,a ≤ h−1}`.

With `t = r + 1` in the numerator and `t = β_1` in the denominator the products cancel, `|U_0| = 1`, and the exponents are
`r + 2a` and `β_1 + 2a − 1 = b_a` respectively.

*Denominator.* With `z_j = w_j + w_j^{−1}` we have `v^{2a−1} + v^{−(2a−1)} = (v + v^{−1}) p_a(z)` and
`v^{2a} − v^{−2a} = (v² − v^{−2}) p̃_a(z)` with monic polynomials `p_a, p̃_a` of degree `a − 1`. Hence

`Δ⁺ := det[v_j^{2a−1} + v_j^{−(2a−1)}] = ∏_j (v_j + v_j^{−1}) · ∏_{i<j}(z_j − z_i)`,
`Δ⁻ := det[v_j^{2a} − v_j^{−2a}] = ∏_j (v_j² − v_j^{−2}) · ∏_{i<j}(z_j − z_i)`.

Under (V) we have `w_j ≠ ±1` and `z_i ≠ z_j`, hence `Δ^± ≠ 0`; thus `U_0, …, U_{h−1}` are also linearly independent. ∎

From the formulas for `Δ^±`: `Δ⁻/Δ⁺ = ∏_j (v_j − v_j^{−1})`, hence

`|Δ⁻/Δ⁺|² = ∏_j |w_j + w_j^{−1} − 2| = ∏_j |z_j − 2|`.

We have `P_μ(w) = μ(w + 1)∏_j (w² − z_j w + 1)`, hence `P_μ(1) = 2μ ∏_j (2 − z_j) = 2 + 2μ` and

`|Δ⁻/Δ⁺|² = |1 + μ| / |μ|`. (7.1)

### 7.2 The roots at `μ = i`

**Lemma 7.2.** For `μ = i` and every `h ≥ 2`, (V) holds, and no root other than `−1` lies on the unit circle.

*Proof.* With `w = e^{2iθ}`, `θ ∈ C`, we have `P_i(w) = 2 w^{q/2} f(θ)`, `f(θ) = i·cos(qθ) + cos θ`. The map
`θ ↦ e^{2iθ}` is locally biholomorphic, so roots correspond to one another together with their multiplicities.

*Unit circle.* For real `θ`, `cos θ` and `cos qθ` are real, so `f(θ) = 0` only for `cos θ = 0`, that is,
`w = −1`.

*Simplicity.* Let `f(θ) = f'(θ) = 0`: `cos θ = −i cos qθ`, `sin θ = −iq sin qθ`. Squaring and adding:
`1 = −cos² qθ − q² sin² qθ`, hence `sin² qθ = −2/(q² − 1)`, `cos² qθ = (q² + 1)/(q² − 1)` and
`cos² θ = −(q² + 1)/(q² − 1) < 0`. Hence `cos θ = iy` with `y` real, `y ≠ 0`. Then `cos qθ = T_q(iy)` is purely imaginary
(the Chebyshev polynomial `T_q` is odd with real coefficients). On the other hand `cos qθ = i cos θ = −y`, real and
non-zero. Contradiction. Hence all roots of `P_i` are simple.

`P_i(1) = 2 + 2i ≠ 0`. Because of the palindromic symmetry, the roots other than `−1` split into pairs `w, 1/w` with
`w ≠ 1/w`, and in each pair exactly one element has modulus `> 1`. ∎

### 7.3 Asymptotics

Let `μ = i`, `w_j` the roots with `|w_j| > 1`, `ρ = ∏_j |w_j|²`. For `r ≥ q + 1`, by Lemma 7.1 (with `|μ| = 1`),

`s = |χ_r(i)|² = |det[v_j^{r+2a}(1 + π v_j^{−2r−4a})]|² / |Δ^π|² = ρ^{r/2} · |det[w_j^a (1 + π w_j^{−r−2a})]|² / |Δ^π|²`.

For `r → ∞`, `w_j^{−r−2a} → 0`, so the determinant tends to `V = det[w_j^a] = ∏_j w_j · ∏_{i<j}(w_j − w_i) ≠ 0`.
Thus

`|χ_r(i)|² = ρ^{r/2} · |V|² / |Δ^{π_r}|² · (1 + o(1))`, `π_r = (−1)^{r+1}`.

From this, `|χ_{r+2}(i)|²/|χ_r(i)|² → ρ` and

`|χ_r(i)|⁴ / (|χ_{r−1}(i)|² |χ_{r+1}(i)|²) → |Δ^{−π_r}|⁴ / |Δ^{π_r}|⁴`.

By (7.1), `|Δ⁻/Δ⁺|⁴ = (|1 + i|/|i|)² = 2`. For `r` odd (`π_r = +1`) the limit is therefore `2`, for `r`
even `1/2`. With `r = n + h − 1`, Theorem B follows. ∎

## 8. Numerical check

Independent review with its own scripts: folder `review-exakt/` (Theorem A exactly in 262 cases `q ≤ 15`; the local
statements Lemma 4.2, Lemma 5.1, (3.1), (6.1) in 96 cases over `Q` and 2040 cases over `F_p`; Lemmas 7.1 and 7.2;
Theorem B up to `q = 15`; `review-exakt/oeis_cmp.py` compares `s` and `l` with all OEIS terms, among them the 109
terms of `l`). No discrepancy.

Scripts in this folder:

- `qchi.py`: `|χ_r(i)|²` against OEIS A112835, A112838, A112841, A112844: all 128 terms agree (`q = 3`: `n ≤ 34`,
  `q = 5, 7`: `n ≤ 31`, `q = 9`: `n ≤ 32`).
- `qchi2.py`: `D_π = L·χ_r` as polynomials, `L` even, `|L(i)|` equal to A112834/37/40/43, for `q = 3` (`n ≤ 8`),
  `q = 5` (`n ≤ 11`), `q = 7` (`n ≤ 10`), `q = 9` (`n ≤ 9`); `#AP/s` a perfect square for `q = 5` up to `n = 36`.
- `qasym.py`: the formula from Lemma 7.1 at `μ = i` against the exact determinant, `n ≤ 120`, relative deviation
  below `10^{−58}`; limits `ρ` and `2`, `1/2`.

The case `q = 5, n = 7` shows why `χ` is the right quantity: there `χ = (μ−1)(μ+1)(μ³−μ²−4μ−1)`, the gcd of the
maximal minors is `g = χ·(μ−1)`, and `gcd(D₊, D₋)` contains `(μ−1)²(μ+1)²`. The decomposition `G² S` from [I] gives there
`l = 24`, `s = 25`; Theorem A gives `l = 12`, `s = 100` as in Hanusa's table.

## 9. Lean

Everything in this text is formalised in Lean 4 (`Mathebeweise/QPillow/`, without `sorry`, only the axioms `propext`,
`Classical.choice`, `Quot.sound`; audit file `pillow/audit/AxQ.lean`):

| Statement | Lean |
|---|---|
| Theorem A | `QPillow.exact_thm` |
| Corollary A (with `s ≤ 4^{⌈r/2⌉}`, sharper than above) | `QPillow.hanusa_exact`, `QPillow.sChi_le` |
| Lemma 2.1 | `QPillow.chi_eval_zero` |
| (3.1) and `dim ker(T−ε)^{επ} = ord χ(εμ)` | `QPillow.cyl_exists`, `QPillow.fmap_rot`, `QPillow.finrank_eig` |
| Lemma 3.1' | `QPillow.fullExt_sol`, `QPillow.fullExt_unique` |
| Lemma 4.1, 4.2 | `QPillow.c1_rot`, `QPillow.duality`, `QPillow.purity` |
| Lemma 5.1 | `QPillow.dim_formula` |
| (6.1) | `QPillow.order_formula` |
| Lemma 7.1 | `QPillow.det_formula` |
| Lemma 7.2 | `QPillow.roots_symP` |
| Theorem B | `QPillow.hanusa_limit_even`, `QPillow.hanusa_limit_odd`, `QPillow.hanusa_growth` |
| Values of `s` (Hanusa's tables, `q = 3, 5, 7, 9`, `n = 1..10`) | `QPillow.sChi_2_1` … `QPillow.sChi_5_10` |

The Lean proof of Theorem A deviates from the text at one point: instead of the injective module `N = O[x^{−1}]/O` it uses
the rings `A_k = C[μ]/(μ−μ₀)^k`, which are injective over themselves. Lemma 4.1 holds there only up to an element that
is annihilated by `χ(εμ)` (`c1_rot`, valid over every commutative ring); for `k ≥ ord D + ord χ(εμ)` every
kernel function is pointwise divisible by `(μ−μ₀)^{ord χ(εμ)}`, and the error term drops out. The eigenvalue `−1` is treated
directly (`ε = −1`), and the trace formula is proved by induction on the dimension. In `hanusa_growth` only the
existence of a limit `ρ > 1` is asserted (in the proof `ρ = ∏|w_j|²`).
