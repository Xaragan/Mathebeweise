/-
Module LL: the limit theorem (Satz B): Hanusa's conjecture, part 2.
-/
import Mathebeweise.QPillow.LRoots
import Mathebeweise.QPillow.LDet

open Polynomial Filter Topology

namespace QPillow

namespace LLimit

/-! ### The analysis part: a lemma about sequences -/

section Seq

variable {x e : ℕ → ℝ} {K Rho A B E : ℝ}

lemma seq_formula (hA : 0 < A) (hB : 0 < B)
    (hx : ∀ i, x i * (if i % 2 = 1 then A else B) = K * Rho ^ i * e i) (i : ℕ) :
    x i = K * Rho ^ i * e i / (if i % 2 = 1 then A else B) := by
  rw [eq_div_iff (by split_ifs <;> [exact hA.ne'; exact hB.ne'])]
  exact hx i

lemma seq_growth (hK : 0 < K) (hR : 0 < Rho) (hA : 0 < A) (hB : 0 < B) (hE : 0 < E)
    (he : Tendsto e atTop (𝓝 E))
    (hx : ∀ i, x i * (if i % 2 = 1 then A else B) = K * Rho ^ i * e i) :
    Tendsto (fun i => x (i + 2) / x i) atTop (𝓝 (Rho ^ 2)) := by
  have hpos : ∀ᶠ i in atTop, 0 < e i := he.eventually (lt_mem_nhds hE)
  have h2 : Tendsto (fun i => e (i + 2)) atTop (𝓝 E) := he.comp (tendsto_add_atTop_nat 2)
  have lim : Tendsto (fun i => Rho ^ 2 * (e (i + 2) / e i)) atTop (𝓝 (Rho ^ 2 * (E / E))) :=
    (h2.div he hE.ne').const_mul _
  rw [div_self hE.ne', mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [hpos] with i hi
  rw [seq_formula hA hB hx i, seq_formula hA hB hx (i + 2)]
  have hpar : (i + 2) % 2 = i % 2 := by omega
  rw [hpar]
  have hR' := hR.ne'
  have hK' := hK.ne'
  have hi' := hi.ne'
  have hA' := hA.ne'
  have hB' := hB.ne'
  split_ifs
  · field_simp
    ring
  · field_simp
    ring

lemma seq_mid_odd (hK : 0 < K) (hR : 0 < Rho) (hA : 0 < A) (hB : 0 < B) (hE : 0 < E)
    (he : Tendsto e atTop (𝓝 E))
    (hx : ∀ i, x i * (if i % 2 = 1 then A else B) = K * Rho ^ i * e i) :
    Tendsto (fun j => x (2 * j + 1) ^ 2 / (x (2 * j) * x (2 * j + 2))) atTop
      (𝓝 (B ^ 2 / A ^ 2)) := by
  have hpos : ∀ᶠ i in atTop, 0 < e i := he.eventually (lt_mem_nhds hE)
  have t0 : Tendsto (fun j : ℕ => 2 * j) atTop atTop :=
    tendsto_atTop_mono (fun j => by show j ≤ _; omega) tendsto_id
  have t1 : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by show j ≤ _; omega) tendsto_id
  have t2 : Tendsto (fun j : ℕ => 2 * j + 2) atTop atTop :=
    tendsto_atTop_mono (fun j => by show j ≤ _; omega) tendsto_id
  have lim : Tendsto (fun j => B ^ 2 / A ^ 2 *
      (e (2 * j + 1) ^ 2 / (e (2 * j) * e (2 * j + 2)))) atTop
      (𝓝 (B ^ 2 / A ^ 2 * (E ^ 2 / (E * E)))) :=
    ((((he.comp t1).pow 2).div ((he.comp t0).mul (he.comp t2))
      (mul_pos hE hE).ne')).const_mul _
  have hEE : E ^ 2 / (E * E) = 1 := by
    have := hE.ne'
    field_simp
  rw [hEE, mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [t0.eventually hpos, t1.eventually hpos, t2.eventually hpos] with j h0 h1 h2
  rw [seq_formula hA hB hx (2 * j), seq_formula hA hB hx (2 * j + 1),
    seq_formula hA hB hx (2 * j + 2)]
  simp only [show (2 * j) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega,
    show (2 * j + 2) % 2 = 0 by omega, zero_ne_one, ite_true, ite_false]
  have hR' := hR.ne'
  have hK' := hK.ne'
  have hA' := hA.ne'
  have hB' := hB.ne'
  have h0' := h0.ne'
  have h1' := h1.ne'
  have h2' := h2.ne'
  field_simp
  ring

lemma seq_mid_even (hK : 0 < K) (hR : 0 < Rho) (hA : 0 < A) (hB : 0 < B) (hE : 0 < E)
    (he : Tendsto e atTop (𝓝 E))
    (hx : ∀ i, x i * (if i % 2 = 1 then A else B) = K * Rho ^ i * e i) :
    Tendsto (fun j => x (2 * j + 2) ^ 2 / (x (2 * j + 1) * x (2 * j + 3))) atTop
      (𝓝 (A ^ 2 / B ^ 2)) := by
  have hpos : ∀ᶠ i in atTop, 0 < e i := he.eventually (lt_mem_nhds hE)
  have t0 : Tendsto (fun j : ℕ => 2 * j + 1) atTop atTop :=
    tendsto_atTop_mono (fun j => by show j ≤ _; omega) tendsto_id
  have t1 : Tendsto (fun j : ℕ => 2 * j + 2) atTop atTop :=
    tendsto_atTop_mono (fun j => by show j ≤ _; omega) tendsto_id
  have t2 : Tendsto (fun j : ℕ => 2 * j + 3) atTop atTop :=
    tendsto_atTop_mono (fun j => by show j ≤ _; omega) tendsto_id
  have lim : Tendsto (fun j => A ^ 2 / B ^ 2 *
      (e (2 * j + 2) ^ 2 / (e (2 * j + 1) * e (2 * j + 3)))) atTop
      (𝓝 (A ^ 2 / B ^ 2 * (E ^ 2 / (E * E)))) :=
    ((((he.comp t1).pow 2).div ((he.comp t0).mul (he.comp t2))
      (mul_pos hE hE).ne')).const_mul _
  have hEE : E ^ 2 / (E * E) = 1 := by
    have := hE.ne'
    field_simp
  rw [hEE, mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [t0.eventually hpos, t1.eventually hpos, t2.eventually hpos] with j h0 h1 h2
  rw [seq_formula hA hB hx (2 * j + 1), seq_formula hA hB hx (2 * j + 2),
    seq_formula hA hB hx (2 * j + 3)]
  simp only [show (2 * j + 2) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega,
    show (2 * j + 3) % 2 = 1 by omega, zero_ne_one, ite_true, ite_false]
  have hR' := hR.ne'
  have hK' := hK.ne'
  have hA' := hA.ne'
  have hB' := hB.ne'
  have h0' := h0.ne'
  have h1' := h1.ne'
  have h2' := h2.ne'
  field_simp
  ring

end Seq

/-! ### The determinants -/

variable {m : ℕ}

/-- The matrix `[v_j^e(a) + π v_j^(-e(a))]` for a general sign `π`. -/
noncomputable def gM (π : ℂ) (v : Fin m → ℂ) (e : ℕ → ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j a => v j ^ e a + π * (v j)⁻¹ ^ e a

lemma vMat_eq (h n : ℕ) (v : Fin (h - 1) → ℂ) (e : ℕ → ℕ) :
    vMat h n v e = gM (piS h n : ℂ) v e := rfl

/-- The numerator matrix after taking `v_j^r` out of row `j`. -/
noncomputable def dM (π : ℂ) (w : Fin m → ℂ) (r : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j (a : Fin m) =>
    w j ^ ((a : ℕ) + 1) + π * ((w j)⁻¹ ^ ((a : ℕ) + 1) * (w j)⁻¹ ^ r)

lemma det_num (π : ℂ) (v w : Fin m → ℂ) (hv : ∀ j, v j ^ 2 = w j) (hv0 : ∀ j, v j ≠ 0)
    (r : ℕ) :
    (gM π v (fun a => r + 2 * (a + 1))).det = (∏ j, v j ^ r) * (dM π w r).det := by
  rw [← Matrix.det_mul_column]
  congr 1
  ext j a
  simp only [gM, dM, Matrix.of_apply]
  rw [← hv j]
  have := hv0 j
  simp only [inv_pow, pow_add, ← pow_mul]
  field_simp
  ring

lemma tendsto_dM (w : Fin m → ℂ) (hw1 : ∀ j, 1 < ‖w j‖) (π : ℕ → ℂ) (hπ : ∀ n, ‖π n‖ = 1)
    (k : ℕ) :
    Tendsto (fun n => (dM (π n) w (n + k)).det) atTop
      (𝓝 (Matrix.of fun j (a : Fin m) => w j ^ ((a : ℕ) + 1)).det) := by
  have hmat : Tendsto (fun n => dM (π n) w (n + k)) atTop
      (𝓝 (Matrix.of fun j (a : Fin m) => w j ^ ((a : ℕ) + 1))) := by
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => ?_
    simp only [dM, Matrix.of_apply]
    have h0 : Tendsto (fun n => π n * ((w j)⁻¹ ^ ((a : ℕ) + 1) * (w j)⁻¹ ^ (n + k))) atTop
        (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_mul, hπ, one_mul, norm_pow, norm_inv]
      have h1 : Tendsto (fun n => ‖w j‖⁻¹ ^ (n + k)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat k).2 (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by positivity) (inv_lt_one_of_one_lt₀ (hw1 j)))
      simpa using h1.const_mul (‖w j‖⁻¹ ^ ((a : ℕ) + 1))
    simpa using (tendsto_const_nhds (x := w j ^ ((a : ℕ) + 1))).add h0
  exact (continuous_id.matrix_det.tendsto _).comp hmat

lemma det_V_ne_zero (w : Fin m → ℂ) (hinj : Function.Injective w) (hw0 : ∀ j, w j ≠ 0) :
    (Matrix.of fun j (a : Fin m) => w j ^ ((a : ℕ) + 1)).det ≠ 0 := by
  have : (Matrix.of fun j (a : Fin m) => w j ^ ((a : ℕ) + 1))
      = Matrix.of fun j a => w j * Matrix.vandermonde w j a := by
    ext j a
    simp [Matrix.vandermonde_apply, pow_succ, mul_comm]
  rw [this, Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => hw0 j)
    (Matrix.det_vandermonde_ne_zero_iff.2 hinj)

lemma sum_tri (F : ℕ → ℂ) (a : Fin m) :
    ∑ b : Fin m, F b * (if b ≤ a then (1 : ℂ) else 0) = ∑ b ∈ Finset.range (a + 1), F b := by
  have h1 : ∑ b : Fin m, F b * (if b ≤ a then (1 : ℂ) else 0)
      = ∑ b : Fin m, (fun i : ℕ => if i ≤ (a : ℕ) then F i else 0) b := by
    refine Finset.sum_congr rfl fun b _ => ?_
    show F b * _ = if (b : ℕ) ≤ (a : ℕ) then F b else 0
    by_cases hb : b ≤ a
    · rw [ite_eq_left hb, ite_eq_left (Fin.le_def.1 hb), mul_one]
    · rw [ite_eq_right hb, ite_eq_right (fun hc => hb (Fin.le_def.2 hc)), mul_zero]
  rw [h1, Fin.sum_univ_eq_sum_range (fun i : ℕ => if i ≤ (a : ℕ) then F i else 0) m,
    ← Finset.sum_filter]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_range]
  have := a.isLt
  omega

lemma det_minus (v : Fin m → ℂ) (hv0 : ∀ j, v j ≠ 0) :
    (gM (-1) v (fun a => 2 * a + 2)).det
      = (∏ j, (v j - (v j)⁻¹)) * (gM 1 v (fun a => 2 * a + 1)).det := by
  have key : gM (-1) v (fun a => 2 * a + 2)
      = (Matrix.of fun j a => (v j - (v j)⁻¹) * gM 1 v (fun a => 2 * a + 1) j a)
        * (Matrix.of fun (b a : Fin m) => if b ≤ a then (1 : ℂ) else 0) := by
    ext j a
    simp only [Matrix.mul_apply, Matrix.of_apply, gM]
    rw [sum_tri (fun b => (v j - (v j)⁻¹) * (v j ^ (2 * b + 1) + 1 * (v j)⁻¹ ^ (2 * b + 1))) a]
    obtain ⟨G, hG⟩ : ∃ G : ℕ → ℂ, ∀ b, G b = v j ^ (2 * b) - (v j)⁻¹ ^ (2 * b) :=
      ⟨_, fun _ => rfl⟩
    have hterm : ∀ b : ℕ, (v j - (v j)⁻¹) * (v j ^ (2 * b + 1) + 1 * (v j)⁻¹ ^ (2 * b + 1))
        = G (b + 1) - G b := by
      intro b
      have := hv0 j
      rw [hG, hG]
      simp only [mul_add, pow_add, pow_one, pow_two, one_mul, mul_one]
      field_simp
      ring
    rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_range_sub, hG, hG]
    simp only [mul_zero, pow_zero, sub_self, sub_zero]
    ring_nf
  have htri : (Matrix.of fun (b a : Fin m) => if b ≤ a then (1 : ℂ) else 0).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp
    · intro i j hij
      simp only [id] at hij
      simp [not_le.2 hij]
  rw [key, Matrix.det_mul, Matrix.det_mul_column, htri, mul_one]

lemma prod_norm_pow_four (h : ℕ) (w v : Fin (h - 1) → ℂ)
    (hw : symP h = C Complex.I * (X + 1) * ∏ j, ((X - C (w j)) * (X - C (w j)⁻¹)))
    (hv : ∀ j, v j ^ 2 = w j) (hv0 : ∀ j, v j ≠ 0) :
    (∏ j, ‖v j - (v j)⁻¹‖) ^ 4 = 2 := by
  have h1 := congrArg (Polynomial.eval 1) hw
  simp only [symP, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, eval_prod,
    eval_sub, eval_one] at h1
  have h2 := congrArg (fun z : ℂ => ‖z‖ ^ 2) h1
  simp only [norm_mul, norm_prod, Complex.norm_I, one_mul] at h2
  have h3 : ‖Complex.I + 1 + 1 + Complex.I‖ ^ 2 = 8 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    norm_num
  have h5 : ‖(1 : ℂ) + 1‖ = 2 := by
    rw [one_add_one_eq_two]
    simp
  have h4 : ∏ j, ‖v j - (v j)⁻¹‖ ^ 2 = ∏ j, (‖1 - w j‖ * ‖1 - (w j)⁻¹‖) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← norm_pow, ← norm_mul, ← hv j, ← norm_neg]
    congr 1
    have := hv0 j
    field_simp
    ring
  have h6 : (∏ j, ‖v j - (v j)⁻¹‖) ^ 4 = ((∏ j, ‖v j - (v j)⁻¹‖) ^ 2) ^ 2 := by ring
  rw [h6, ← Finset.prod_pow, h4]
  rw [h3, h5] at h2
  nlinarith [h2]

lemma norm_piS (h n : ℕ) : ‖((piS h n : ℤ) : ℂ)‖ = 1 := by
  rcases piS_eq h n with e | e <;> simp [e]

/-- Everything the three theorems need. -/
lemma limit_core (h : ℕ) (hh : 2 ≤ h) :
    ∃ (e : ℕ → ℝ) (K Rho A B E : ℝ), 0 < K ∧ 1 < Rho ∧ 0 < A ∧ 0 < B ∧ B ^ 2 = 2 * A ^ 2 ∧
      0 < E ∧ Tendsto e atTop (𝓝 E) ∧
      ∀ i, (sChi h (h + 1 + i) : ℝ) * (if i % 2 = 1 then A else B) = K * Rho ^ i * e i := by
  obtain ⟨w, hinj, hw1, hw⟩ := roots_symP h hh
  have hex : ∀ j, ∃ z : ℂ, z ^ 2 = w j := fun j =>
    IsAlgClosed.exists_pow_nat_eq (w j) (by norm_num)
  choose v hv using hex
  have hw0 : ∀ j, w j ≠ 0 := fun j => norm_pos_iff.1 (lt_trans one_pos (hw1 j))
  have hv0 : ∀ j, v j ≠ 0 := fun j hz => hw0 j (by rw [← hv j, hz]; simp)
  obtain ⟨Δp, hΔp⟩ : ∃ z : ℂ, z = (gM 1 v (fun a => 2 * a + 1)).det := ⟨_, rfl⟩
  obtain ⟨Δm, hΔm⟩ : ∃ z : ℂ, z = (gM (-1) v (fun a => 2 * a + 2)).det := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ j, ‖v j - (v j)⁻¹‖ := ⟨_, rfl⟩
  have hP4 : P ^ 4 = 2 := by rw [hP]; exact prod_norm_pow_four h w v hw hv hv0
  have hPm : ‖Δm‖ = P * ‖Δp‖ := by
    rw [hΔm, hΔp, hP, det_minus v hv0, norm_mul, norm_prod]
  obtain ⟨Rho, hRho⟩ : ∃ R : ℝ, R = ∏ j, ‖w j‖ := ⟨_, rfl⟩
  have hR1 : 1 < Rho := by
    have : Nonempty (Fin (h - 1)) := ⟨⟨0, by omega⟩⟩
    have := Finset.prod_lt_prod_of_nonempty₀ (s := (Finset.univ : Finset (Fin (h - 1))))
      (f := fun _ => (1 : ℝ)) (g := fun j => ‖w j‖) (fun _ _ => one_pos) (fun j _ => hw1 j)
      Finset.univ_nonempty
    simpa [hRho] using this
  have hR0 : 0 < Rho := by linarith
  obtain ⟨V, hVdef⟩ : ∃ z : ℂ, z = (Matrix.of fun j (a : Fin (h - 1)) => w j ^ ((a : ℕ) + 1)).det :=
    ⟨_, rfl⟩
  have hV : V ≠ 0 := by rw [hVdef]; exact det_V_ne_zero w hinj hw0
  obtain ⟨e, hedef⟩ : ∃ e : ℕ → ℝ,
      ∀ i, e i = ‖(dM ((piS h (h + 1 + i) : ℤ) : ℂ) w (i + 2 * h)).det‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have he : Tendsto e atTop (𝓝 (‖V‖ ^ 2)) := by
    have := ((tendsto_dM w hw1 (fun i => ((piS h (h + 1 + i) : ℤ) : ℂ))
      (fun i => norm_piS _ _) (2 * h)).norm).pow 2
    rw [hVdef]
    exact this.congr fun i => (hedef i).symm
  have hE : 0 < ‖V‖ ^ 2 := by positivity
  have hx : ∀ i, (sChi h (h + 1 + i) : ℝ) * (if i % 2 = 1 then ‖Δp‖ ^ 2 else ‖Δm‖ ^ 2)
      = Rho ^ (2 * h) * Rho ^ i * e i := by
    intro i
    have hd := det_formula h (h + 1 + i) hh (by omega) w v hw hinj hw1 hv
    have hnum : vMat h (h + 1 + i) v (fun a => h + 1 + i + h - 1 + 2 * (a + 1))
        = gM ((piS h (h + 1 + i) : ℤ) : ℂ) v (fun a => (i + 2 * h) + 2 * (a + 1)) := by
      rw [vMat_eq]
      congr 1
      funext a
      omega
    rw [hnum, det_num _ v w hv hv0, norm_mul] at hd
    have hnv : ‖∏ j, v j ^ (i + 2 * h)‖ ^ 2 = Rho ^ (i + 2 * h) := by
      rw [hRho, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [norm_pow, ← pow_mul, mul_comm, pow_mul, ← norm_pow, hv]
    have hden : ‖(vMat h (h + 1 + i) v (bExp h (h + 1 + i))).det‖ ^ 2
        = if i % 2 = 1 then ‖Δp‖ ^ 2 else ‖Δm‖ ^ 2 := by
      split_ifs with hi
      · have hb : bExp h (h + 1 + i) = fun a => 2 * a + 1 := by
          funext a
          unfold bExp
          rw [ite_eq_left (by omega)]
        have hp : piS h (h + 1 + i) = 1 := by
          unfold piS
          exact Even.neg_one_pow (by rw [Nat.even_iff]; omega)
        rw [vMat_eq, hb, hp, hΔp, Int.cast_one]
      · have hb : bExp h (h + 1 + i) = fun a => 2 * a + 2 := by
          funext a
          unfold bExp
          rw [ite_eq_right (by omega)]
        have hp : piS h (h + 1 + i) = -1 := by
          unfold piS
          exact Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)
        rw [vMat_eq, hb, hp, hΔm, Int.cast_neg, Int.cast_one]
    rw [sChi_eq, ← hden, ← mul_pow, hd, mul_pow, hnv, pow_add, hedef]
    ring
  -- positivity of the reference determinants
  have hpos : ∀ᶠ i in atTop, 0 < e i := he.eventually (lt_mem_nhds hE)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hpos
  have hA : 0 < ‖Δp‖ ^ 2 := by
    have h1 := hx (2 * N + 1)
    rw [ite_eq_left (by omega)] at h1
    have h2 : 0 < Rho ^ (2 * h) * Rho ^ (2 * N + 1) * e (2 * N + 1) := by
      have := hN (2 * N + 1) (by omega)
      positivity
    rcases (sq_nonneg ‖Δp‖).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h1
      linarith
    · exact h0
  have hP0 : 0 ≤ P := by rw [hP]; exact Finset.prod_nonneg fun j _ => norm_nonneg _
  have hAB : (‖Δm‖ ^ 2) ^ 2 = 2 * (‖Δp‖ ^ 2) ^ 2 := by
    rw [hPm]
    have : (((P * ‖Δp‖) ^ 2) ^ 2) = P ^ 4 * (‖Δp‖ ^ 2) ^ 2 := by ring
    rw [this, hP4]
  have hB : 0 < ‖Δm‖ ^ 2 := by
    rcases (sq_nonneg ‖Δm‖).eq_or_lt with h0 | h0
    · rw [← h0] at hAB
      nlinarith
    · exact h0
  exact ⟨e, Rho ^ (2 * h), Rho, ‖Δp‖ ^ 2, ‖Δm‖ ^ 2, ‖V‖ ^ 2, by positivity, hR1, hA, hB, hAB,
    hE, he, hx⟩

end LLimit

open LLimit

/-- For `n + h` even the quotient `s_n² / (s_{n-1} s_{n+1})` tends to `2`. -/
theorem hanusa_limit_even (h : ℕ) (hh : 2 ≤ h) :
    Tendsto (fun j : ℕ => ((sChi h (2 * j + h) : ℝ)) ^ 2 /
      ((sChi h (2 * j + h - 1) : ℝ) * (sChi h (2 * j + h + 1) : ℝ))) atTop (𝓝 2) := by
  obtain ⟨e, K, Rho, A, B, E, hK, hR, hA, hB, hAB, hE, he, hx⟩ := limit_core h hh
  have key := seq_mid_odd (x := fun i => (sChi h (h + 1 + i) : ℝ)) hK (by linarith) hA hB hE he hx
  have hlim : B ^ 2 / A ^ 2 = 2 := by
    rw [hAB]
    have := hA.ne'
    field_simp
  rw [hlim] at key
  rw [← tendsto_add_atTop_iff_nat 1]
  refine key.congr fun j => ?_
  have e1 : h + 1 + (2 * j + 1) = 2 * (j + 1) + h := by omega
  have e2 : h + 1 + 2 * j = 2 * (j + 1) + h - 1 := by omega
  have e3 : h + 1 + (2 * j + 2) = 2 * (j + 1) + h + 1 := by omega
  simp only [e1, e2, e3]

/-- For `n + h` odd the quotient tends to `1/2`. -/
theorem hanusa_limit_odd (h : ℕ) (hh : 2 ≤ h) :
    Tendsto (fun j : ℕ => ((sChi h (2 * j + h + 1) : ℝ)) ^ 2 /
      ((sChi h (2 * j + h) : ℝ) * (sChi h (2 * j + h + 2) : ℝ))) atTop (𝓝 (1 / 2)) := by
  obtain ⟨e, K, Rho, A, B, E, hK, hR, hA, hB, hAB, hE, he, hx⟩ := limit_core h hh
  have key := seq_mid_even (x := fun i => (sChi h (h + 1 + i) : ℝ)) hK (by linarith) hA hB hE he hx
  have hlim : A ^ 2 / B ^ 2 = 1 / 2 := by
    rw [hAB]
    have := hA.ne'
    field_simp
  rw [hlim] at key
  rw [← tendsto_add_atTop_iff_nat 1]
  refine key.congr fun j => ?_
  have e1 : h + 1 + (2 * j + 2) = 2 * (j + 1) + h + 1 := by omega
  have e2 : h + 1 + (2 * j + 1) = 2 * (j + 1) + h := by omega
  have e3 : h + 1 + (2 * j + 3) = 2 * (j + 1) + h + 2 := by omega
  simp only [e1, e2, e3]

/-- Growth: `s_{n+2} / s_n` tends to `ρ = ∏ |w_j|² > 1`. -/
theorem hanusa_growth (h : ℕ) (hh : 2 ≤ h) :
    ∃ ρ : ℝ, 1 < ρ ∧
      Tendsto (fun n : ℕ => (sChi h (n + 2) : ℝ) / (sChi h n : ℝ)) atTop (𝓝 ρ) := by
  obtain ⟨e, K, Rho, A, B, E, hK, hR, hA, hB, hAB, hE, he, hx⟩ := limit_core h hh
  have key := seq_growth (x := fun i => (sChi h (h + 1 + i) : ℝ)) hK (by linarith) hA hB hE he hx
  refine ⟨Rho ^ 2, by nlinarith, ?_⟩
  rw [← tendsto_add_atTop_iff_nat (h + 1)]
  refine key.congr fun i => ?_
  have e1 : h + 1 + (i + 2) = i + (h + 1) + 2 := by omega
  have e2 : h + 1 + i = i + (h + 1) := by omega
  simp only [e1, e2]

end QPillow
