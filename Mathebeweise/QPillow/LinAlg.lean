/-
Module L: linear algebra (Section 5 of `pillow/q-Kissen-Beweis.md`). No pillow geometry.
-/
import Mathebeweise.QPillow.Common

open Polynomial

namespace QPillow

/-! ### A general inequality for kernels of compositions -/

theorem finrank_ker_comp_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f g : V →ₗ[K] V) :
    Module.finrank K (LinearMap.ker (g ∘ₗ f)) ≤
      Module.finrank K (LinearMap.ker f) + Module.finrank K (LinearMap.ker g) := by
  let p := LinearMap.ker (g ∘ₗ f)
  let f' : p →ₗ[K] V := f ∘ₗ p.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker f'
  have h2 : Module.finrank K (LinearMap.range f') ≤ Module.finrank K (LinearMap.ker g) := by
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    exact x.2
  have h3 : Module.finrank K (LinearMap.ker f') ≤ Module.finrank K (LinearMap.ker f) := by
    let j : LinearMap.ker f' →ₗ[K] LinearMap.ker f :=
      LinearMap.codRestrict _ (p.subtype ∘ₗ (LinearMap.ker f').subtype) (fun x => x.2)
    apply LinearMap.finrank_le_finrank_of_injective (f := j)
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f => (z : V)) hxy))
  change Module.finrank K p ≤ _
  omega

/-! ### The rings `Ak` -/

instance instFiniteAk (μ₀ : ℂ) (k : ℕ) : Module.Finite ℂ (Ak μ₀ k) :=
  ((monic_X_sub_C μ₀).pow k).finite_quotient

/-- The reduction map `ℂ[X] → Ak`. -/
noncomputable abbrev red (μ₀ : ℂ) (k : ℕ) : ℂ[X] →+* Ak μ₀ k :=
  Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k})

theorem red_eq_zero {μ₀ : ℂ} {k : ℕ} {f : ℂ[X]} : red μ₀ k f = 0 ↔ (X - C μ₀) ^ k ∣ f := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem smul_red (μ₀ : ℂ) (k : ℕ) (c : ℂ) (f : ℂ[X]) : c • red μ₀ k f = red μ₀ k (C c * f) := by
  rw [← smul_eq_C_mul]
  exact (map_smul (Ideal.Quotient.mkₐ ℂ (Ideal.span {(X - C μ₀) ^ k})) c f).symm

section Ker

variable {m : ℕ}

theorem mem_kerA (M : Matrix (Fin m) (Fin m) ℂ[X]) (μ₀ : ℂ) (k : ℕ) (φ : Fin m → Ak μ₀ k) :
    φ ∈ kerA M μ₀ k ↔ (M.map (red μ₀ k)).mulVec φ = 0 := Iff.rfl

theorem kerA_eq (M : Matrix (Fin m) (Fin m) ℂ[X]) (μ₀ : ℂ) (k : ℕ) :
    kerA M μ₀ k =
      LinearMap.ker ((Matrix.mulVecLin (M.map (red μ₀ k))).restrictScalars ℂ) :=
  (LinearMap.ker_restrictScalars ℂ _).symm

theorem finrank_kerA_mul_le (M P : Matrix (Fin m) (Fin m) ℂ[X]) (μ₀ : ℂ) (k : ℕ) :
    Module.finrank ℂ (kerA (M * P) μ₀ k) ≤
      Module.finrank ℂ (kerA P μ₀ k) + Module.finrank ℂ (kerA M μ₀ k) := by
  rw [kerA_eq, kerA_eq, kerA_eq]
  have h : (Matrix.mulVecLin ((M * P).map (red μ₀ k))).restrictScalars ℂ =
      ((Matrix.mulVecLin (M.map (red μ₀ k))).restrictScalars ℂ) ∘ₗ
        ((Matrix.mulVecLin (P.map (red μ₀ k))).restrictScalars ℂ) := by
    rw [Matrix.map_mul, Matrix.mulVecLin_mul]
    rfl
  rw [h]
  exact finrank_ker_comp_le _ _

/-- If the determinant is prime to `(X - μ₀)^k`, the kernel over `Ak` vanishes. -/
theorem finrank_kerA_of_isCoprime (M : Matrix (Fin m) (Fin m) ℂ[X]) (μ₀ : ℂ) (k : ℕ)
    (h : IsCoprime M.det ((X - C μ₀) ^ k)) : Module.finrank ℂ (kerA M μ₀ k) = 0 := by
  have hbot : kerA M μ₀ k = ⊥ := by
    rw [eq_bot_iff]
    intro φ hφ
    rw [mem_kerA] at hφ
    obtain ⟨a, b, hab⟩ := h
    have hdet : (M.map (red μ₀ k)).det = red μ₀ k M.det :=
      (RingHom.map_det (red μ₀ k) M).symm
    have h1 : red μ₀ k a * (M.map (red μ₀ k)).det = 1 := by
      rw [hdet, ← map_mul]
      have h2 : red μ₀ k (b * (X - C μ₀) ^ k) = 0 := red_eq_zero.mpr (dvd_mul_left _ _)
      have h3 := congrArg (red μ₀ k) hab
      rw [map_add, h2, add_zero, map_one] at h3
      exact h3
    have h4 : (M.map (red μ₀ k)).det • φ = 0 := by
      have := congrArg (fun w => (Matrix.adjugate (M.map (red μ₀ k))).mulVec w) hφ
      simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
        Matrix.smul_mulVec, Matrix.one_mulVec] at this
      exact this
    have h5 : φ = 0 := by
      have := congrArg (fun w => red μ₀ k a • w) h4
      simp only [smul_smul, h1, one_smul, smul_zero] at this
      exact this
    simp [h5]
  rw [hbot]
  simp

theorem finrank_kerA_const (W : Matrix (Fin m) (Fin m) ℂ) (hW : W.det ≠ 0) (μ₀ : ℂ) (k : ℕ) :
    Module.finrank ℂ (kerA (W.map C) μ₀ k) = 0 := by
  apply finrank_kerA_of_isCoprime
  have h1 : (W.map C).det = C W.det := (RingHom.map_det C W).symm
  rw [h1]
  exact ⟨C (W.det)⁻¹, 0, by rw [← C_mul, inv_mul_cancel₀ hW]; simp⟩

/-- The elementary divisor matrix `diag(1, …, X - μ₀, …, 1)`. -/
noncomputable def elemDiag (μ₀ : ℂ) (j₀ : Fin m) : Matrix (Fin m) (Fin m) ℂ[X] :=
  Matrix.diagonal fun j => if j = j₀ then X - C μ₀ else 1

theorem finrank_kerA_elemDiag (μ₀ : ℂ) (k : ℕ) (j₀ : Fin m) :
    Module.finrank ℂ (kerA (elemDiag μ₀ j₀) μ₀ k) ≤ 1 := by
  have hle : kerA (elemDiag μ₀ j₀) μ₀ k ≤
      Submodule.span ℂ {(Pi.single j₀ (red μ₀ k ((X - C μ₀) ^ (k - 1))) : Fin m → Ak μ₀ k)} := by
    intro φ hφ
    rw [mem_kerA] at hφ
    have hrow : ∀ j, red μ₀ k (if j = j₀ then X - C μ₀ else 1) * φ j = 0 := by
      intro j
      have := congrFun hφ j
      rw [elemDiag, Matrix.diagonal_map (map_zero _), Matrix.mulVec_diagonal] at this
      exact this
    obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (φ j₀)
    have hf' : red μ₀ k f = φ j₀ := hf
    have h0 := hrow j₀
    simp only [↓reduceIte] at h0
    rw [← hf', ← map_mul, red_eq_zero] at h0
    -- `f ≡ c (X - μ₀)^(k-1)` modulo `(X - μ₀)^k`
    have hc : ∃ c : ℂ, (X - C μ₀) ^ k ∣ f - C c * (X - C μ₀) ^ (k - 1) := by
      rcases k with _ | k
      · exact ⟨0, by simp⟩
      · rw [pow_succ', mul_dvd_mul_iff_left (X_sub_C_ne_zero μ₀)] at h0
        obtain ⟨g, hg⟩ := h0
        have h1 : (X - C μ₀) ∣ g - C (g.eval μ₀) := by
          rw [dvd_iff_isRoot]; simp
        obtain ⟨e, he⟩ := h1
        refine ⟨g.eval μ₀, ⟨e, ?_⟩⟩
        rw [hg, Nat.add_sub_cancel, pow_succ]
        linear_combination (X - C μ₀) ^ k * he
    obtain ⟨c, hc⟩ := hc
    rw [Submodule.mem_span_singleton]
    refine ⟨c, ?_⟩
    funext j
    by_cases hj : j = j₀
    · subst hj
      rw [Pi.smul_apply, Pi.single_eq_same, smul_red, ← hf', eq_comm, ← sub_eq_zero, ← map_sub,
        red_eq_zero]
      exact hc
    · have h2 := hrow j
      simp only [hj, ↓reduceIte, map_one, one_mul] at h2
      rw [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, h2]
  refine (Submodule.finrank_mono hle).trans ((finrank_span_le_card _).trans ?_)
  simp

/-- Lower bound for the kernel of a scalar matrix. -/
theorem le_finrank_kerA_smul_one (D : ℂ[X]) (μ₀ : ℂ) (k v : ℕ) (hv : v ≤ k)
    (hD : (X - C μ₀) ^ v ∣ D) :
    m * v ≤ Module.finrank ℂ (kerA (D • (1 : Matrix (Fin m) (Fin m) ℂ[X])) μ₀ k) := by
  let ℓ : degreeLT ℂ v →ₗ[ℂ] Ak μ₀ k :=
    (Ideal.Quotient.mkₐ ℂ (Ideal.span {(X - C μ₀) ^ k})).toLinearMap ∘ₗ
      (LinearMap.mulLeft ℂ ((X - C μ₀) ^ (k - v))) ∘ₗ (degreeLT ℂ v).subtype
  have hℓ : ∀ f : degreeLT ℂ v, ℓ f = red μ₀ k ((X - C μ₀) ^ (k - v) * (f : ℂ[X])) := fun _ => rfl
  have hinj : Function.Injective ℓ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker, hℓ, red_eq_zero] at hf
    have hk : k = (k - v) + v := by omega
    rw [hk, pow_add, Nat.add_sub_cancel,
      mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero μ₀))] at hf
    have hdeg : degree (f : ℂ[X]) < degree ((X - C μ₀) ^ v) := by
      have := mem_degreeLT.mp f.2
      simpa [degree_pow, degree_X_sub_C] using this
    have := eq_zero_of_dvd_of_degree_lt hf hdeg
    rw [Submodule.mem_bot]
    exact Subtype.ext this
  let L : (Fin m → degreeLT ℂ v) →ₗ[ℂ] (Fin m → Ak μ₀ k) :=
    LinearMap.pi fun i => ℓ ∘ₗ LinearMap.proj i
  have hL : Function.Injective L := by
    intro x y hxy
    funext i
    exact hinj (congrFun hxy i)
  have hrange : LinearMap.range L ≤ kerA (D • (1 : Matrix (Fin m) (Fin m) ℂ[X])) μ₀ k := by
    rintro _ ⟨x, rfl⟩
    rw [mem_kerA]
    funext i
    have h1 : (D • (1 : Matrix (Fin m) (Fin m) ℂ[X])).map (red μ₀ k) =
        red μ₀ k D • (1 : Matrix (Fin m) (Fin m) (Ak μ₀ k)) := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    rw [h1, Matrix.smul_mulVec, Matrix.one_mulVec]
    change red μ₀ k D * ℓ (x i) = 0
    rw [hℓ, ← map_mul, red_eq_zero]
    obtain ⟨e, he⟩ := hD
    refine ⟨e * (x i : ℂ[X]), ?_⟩
    have hk : (X - C μ₀) ^ k = (X - C μ₀) ^ v * (X - C μ₀) ^ (k - v) := by
      rw [← pow_add]; congr 1; omega
    rw [he, hk]; ring
  have h1 := LinearMap.finrank_range_of_inj hL
  have h2 := Submodule.finrank_mono hrange
  have h3 : Module.finrank ℂ (Fin m → degreeLT ℂ v) = m * v := by
    rw [Module.finrank_pi_fintype]
    simp [(degreeLTEquiv ℂ v).finrank_eq]
  omega

theorem rootMultiplicity_pow' (p : ℂ[X]) (hp : p ≠ 0) (μ₀ : ℂ) (n : ℕ) :
    (p ^ n).rootMultiplicity μ₀ = n * p.rootMultiplicity μ₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih]
    ring

theorem finrank_kerA_le_aux (μ₀ : ℂ) (k : ℕ) : ∀ (v : ℕ) (M : Matrix (Fin m) (Fin m) ℂ[X]),
    M.det ≠ 0 → M.det.rootMultiplicity μ₀ = v → Module.finrank ℂ (kerA M μ₀ k) ≤ v := by
  intro v
  induction v with
  | zero =>
    intro M hM hv
    have hroot : ¬ IsRoot M.det μ₀ := fun h => hM (rootMultiplicity_eq_zero_iff.mp hv h)
    have hcop : IsCoprime M.det ((X - C μ₀) ^ k) := by
      apply IsCoprime.pow_right
      apply IsCoprime.symm
      rw [(irreducible_X_sub_C μ₀).coprime_iff_not_dvd, dvd_iff_isRoot]
      exact hroot
    exact (finrank_kerA_of_isCoprime M μ₀ k hcop).le
  | succ v ih =>
    intro M hM hv
    have hroot : IsRoot M.det μ₀ := by
      rw [← rootMultiplicity_pos hM]; omega
    have hdet0 : (M.map (evalRingHom μ₀)).det = 0 := by
      have := (RingHom.map_det (evalRingHom μ₀) M).symm
      rw [RingHom.mapMatrix_apply] at this
      rw [this]
      exact hroot
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu0
    have hj₀' : u j₀ ≠ 0 := hj₀
    let U : Matrix (Fin m) (Fin m) ℂ := (1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ u
    have hUdet : U.det = u j₀ := by
      change ((1 : Matrix (Fin m) (Fin m) ℂ).updateCol j₀ u).det = u j₀
      rw [← Matrix.cramer_apply, Matrix.cramer_one]
      rfl
    have hUdet0 : U.det ≠ 0 := by rw [hUdet]; exact hj₀'
    let N : Matrix (Fin m) (Fin m) ℂ[X] := M * U.map C
    have hcol : ∀ i, (X - C μ₀) ∣ N i j₀ := by
      intro i
      rw [dvd_iff_isRoot, IsRoot.def]
      have h1 := congrFun hu i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply,
        coe_evalRingHom] at h1
      simp only [N, U, Matrix.mul_apply, Matrix.map_apply, eval_finsetSum, eval_mul, eval_C,
        Matrix.updateCol_self]
      exact h1
    choose c hc using hcol
    let M' : Matrix (Fin m) (Fin m) ℂ[X] := N.updateCol j₀ c
    have hN : N = M' * elemDiag μ₀ j₀ := by
      ext i j
      rw [elemDiag, Matrix.mul_diagonal]
      by_cases hj : j = j₀
      · subst hj
        simp only [M', Matrix.updateCol_self, ↓reduceIte]
        rw [hc i, mul_comm]
      · simp only [M', Matrix.updateCol_ne hj, hj, ↓reduceIte, mul_one]
    have hdetN : M.det * C U.det = M'.det * (X - C μ₀) := by
      have h1 : (U.map C).det = C U.det := (RingHom.map_det C U).symm
      have h2 : (elemDiag μ₀ j₀).det = X - C μ₀ := by
        rw [elemDiag, Matrix.det_diagonal]
        simp
      have h3 := congrArg Matrix.det hN
      simp only [N, Matrix.det_mul, h1, h2] at h3
      exact h3
    have hCU : C U.det ≠ 0 := by simpa using hUdet0
    have hM' : M'.det ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hdetN
      exact mul_ne_zero hM hCU hdetN
    have hv' : M'.det.rootMultiplicity μ₀ = v := by
      have h1 := congrArg (rootMultiplicity μ₀) hdetN
      rw [rootMultiplicity_mul (mul_ne_zero hM hCU),
        rootMultiplicity_mul (mul_ne_zero hM' (X_sub_C_ne_zero μ₀)),
        rootMultiplicity_C, rootMultiplicity_X_sub_C_self, hv] at h1
      omega
    have hMN : M = N * (U⁻¹).map C := by
      have h1 : U.map C * (U⁻¹).map C = 1 := by
        rw [← Matrix.map_mul, Matrix.mul_nonsing_inv U (Ne.isUnit hUdet0)]
        simp
      simp only [N]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    have hUi : (U⁻¹).det ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det (Matrix.mul_nonsing_inv U (Ne.isUnit hUdet0))
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    have e1 := finrank_kerA_mul_le N ((U⁻¹).map C) μ₀ k
    rw [← hMN, finrank_kerA_const _ hUi] at e1
    have e2 := finrank_kerA_mul_le M' (elemDiag μ₀ j₀) μ₀ k
    rw [← hN] at e2
    have e3 := finrank_kerA_elemDiag (m := m) μ₀ k j₀
    have e4 := ih M' hM' hv'
    omega

end Ker

/-- Lemma 5.1, upper bound, any `k`. -/
theorem finrank_kerA_le {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ[X]) (hM : M.det ≠ 0)
    (μ₀ : ℂ) (k : ℕ) :
    Module.finrank ℂ (kerA M μ₀ k) ≤ M.det.rootMultiplicity μ₀ :=
  finrank_kerA_le_aux μ₀ k _ M hM rfl

/-- Lemma 5.1 (a): equality for large `k`. -/
theorem finrank_kerA_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ[X]) (hM : M.det ≠ 0)
    (μ₀ : ℂ) (k : ℕ) (hk : M.det.rootMultiplicity μ₀ ≤ k) :
    Module.finrank ℂ (kerA M μ₀ k) = M.det.rootMultiplicity μ₀ := by
  have hle := finrank_kerA_le M hM μ₀ k
  rcases m with _ | m
  · have h0 : M.det.rootMultiplicity μ₀ = 0 := by
      rw [Matrix.det_fin_zero]; simp
    omega
  · have hadj : (Matrix.adjugate M).det ≠ 0 := by
      rw [Matrix.det_adjugate]; exact pow_ne_zero _ hM
    have h1 := finrank_kerA_le (Matrix.adjugate M) hadj μ₀ k
    rw [Matrix.det_adjugate, rootMultiplicity_pow' _ hM] at h1
    simp only [Fintype.card_fin, Nat.add_sub_cancel] at h1
    have h2 := finrank_kerA_mul_le M (Matrix.adjugate M) μ₀ k
    rw [Matrix.mul_adjugate] at h2
    have h3 := le_finrank_kerA_smul_one (m := m + 1) M.det μ₀ k _ hk
      (pow_rootMultiplicity_dvd M.det μ₀)
    rw [Nat.succ_mul] at h3
    omega

/-- Lemma 5.2. -/
theorem symm_dim_le {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R T T' : V →ₗ[ℂ] V) (hR : R ∘ₗ R = LinearMap.id)
    (hT : T' ∘ₗ T = LinearMap.id) (hT' : T ∘ₗ T' = LinearMap.id)
    (hRT : R ∘ₗ T ∘ₗ R = T') :
    Module.finrank ℂ (LinearMap.ker (R - LinearMap.id)) ≤
      Module.finrank ℂ (LinearMap.ker (R + LinearMap.id))
        + Module.finrank ℂ (LinearMap.ker (T - LinearMap.id))
        + Module.finrank ℂ (LinearMap.ker (T + LinearMap.id)) := by
  have hRR : ∀ x, R (R x) = x := fun x => LinearMap.congr_fun hR x
  have hTT : ∀ x, T (T' x) = x := fun x => LinearMap.congr_fun hT' x
  have hT'x : ∀ x, T' x = R (T (R x)) := fun x => (LinearMap.congr_fun hRT x).symm
  have h1 : LinearMap.ker (R - LinearMap.id) ≤ LinearMap.ker ((R + LinearMap.id) ∘ₗ (T - T')) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.sub_apply, map_sub]
    have e1 : T' x = R (T x) := by rw [hT'x, hx]
    have e2 : R (T' x) = T x := by rw [e1, hRR]
    rw [e2, e1]
    abel
  have h2 : LinearMap.ker (T - T') ≤
      LinearMap.ker ((T + LinearMap.id) ∘ₗ (T - LinearMap.id)) := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    have e1 : T (T x) = x := by rw [hx, hTT]
    rw [e1]
    abel
  have a1 := Submodule.finrank_mono h1
  have a2 := finrank_ker_comp_le (T - T') (R + LinearMap.id)
  have a3 := Submodule.finrank_mono h2
  have a4 := finrank_ker_comp_le (T - LinearMap.id) (T + LinearMap.id)
  omega

end QPillow
