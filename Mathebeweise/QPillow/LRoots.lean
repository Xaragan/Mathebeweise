/-
Module LR: the roots of the symbol at `μ = i` (Lemma 7.2).
-/
import Mathebeweise.QPillow.LDefs

open Polynomial

namespace QPillow

namespace LRoots

open Complex

lemma symP_eq (k : ℕ) :
    symP (k + 1) = C I * X ^ (2 * k + 1) + (X ^ (k + 1) + X ^ k + C I) := by
  have e : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  simp only [symP, e, Nat.add_sub_cancel]; ring

lemma eval_symP (k : ℕ) (w : ℂ) :
    (symP (k + 1)).eval w = I + w ^ k + w ^ (k + 1) + I * w ^ (2 * k + 1) := by
  rw [symP_eq]; simp; ring

lemma eval_deriv_symP (k : ℕ) (hk : 1 ≤ k) (w : ℂ) :
    w * (derivative (symP (k + 1))).eval w =
      (k : ℂ) * w ^ k + (k + 1) * w ^ (k + 1) + I * (2 * k + 1) * w ^ (2 * k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [symP_eq]; simp; ring

lemma natDegree_low (k : ℕ) : (X ^ (k + 1) + X ^ k + C I : ℂ[X]).natDegree ≤ k + 1 := by
  compute_degree

lemma natDegree_symP (k : ℕ) (hk : 1 ≤ k) : (symP (k + 1)).natDegree = 2 * k + 1 := by
  rw [symP_eq, natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_C_mul_X_pow _ _ I_ne_zero
  · rw [natDegree_C_mul_X_pow _ _ I_ne_zero]
    have := natDegree_low k
    omega

lemma leadingCoeff_symP (k : ℕ) (hk : 1 ≤ k) : (symP (k + 1)).leadingCoeff = I := by
  rw [symP_eq, leadingCoeff_add_of_degree_lt']
  · simp
  · apply degree_lt_degree
    rw [natDegree_C_mul_X_pow _ _ I_ne_zero]
    have := natDegree_low k
    omega

/-- A root on the unit circle is `-1`. -/
lemma unit_root (k : ℕ) (w : ℂ) (hw : ‖w‖ = 1)
    (hP : I + w ^ k + w ^ (k + 1) + I * w ^ (2 * k + 1) = 0) : w = -1 := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
  have hvn : ‖v‖ = 1 := by
    have : ‖v‖ ^ 2 = 1 := by rw [← norm_pow, hv, hw]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) (by norm_num)).mp this
  obtain ⟨c, hc⟩ : ∃ c, c = (starRingEnd ℂ) v := ⟨_, rfl⟩
  have hvc : v * c = 1 := by
    rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hvn]; simp
  obtain ⟨A, hA⟩ : ∃ A, A = v ^ (2 * k + 1) := ⟨_, rfl⟩
  have hAc : (starRingEnd ℂ) A = c ^ (2 * k + 1) := by simp [hA, hc]
  have hAB : A * c ^ (2 * k + 1) = 1 := by rw [hA, ← mul_pow, hvc, one_pow]
  have e1 : w ^ k = A * c := by
    rw [hA, ← hv, ← pow_mul, pow_succ, mul_assoc, hvc, mul_one]
  have e2 : w ^ (k + 1) = A * v := by
    rw [hA, ← hv, ← pow_mul]; ring
  have e3 : w ^ (2 * k + 1) = A ^ 2 := by rw [hA, ← hv, ← pow_mul, ← pow_mul]; ring_nf
  rw [e1, e2, e3] at hP
  have key : I * (A + (starRingEnd ℂ) A) + (v + (starRingEnd ℂ) v) = 0 := by
    rw [hAc, ← hc]; linear_combination (c ^ (2 * k + 1)) * hP - (c + v + I * A) * hAB
  have hre : v.re = 0 := by
    have := congrArg Complex.re key
    rw [Complex.add_conj, Complex.add_conj] at this
    simp at this
    linarith
  have him : v.im ^ 2 = 1 := by
    have := Complex.sq_norm v
    rw [hvn, Complex.normSq_apply, hre] at this; nlinarith
  rw [← hv]
  apply Complex.ext
  · simp [pow_two, hre]; nlinarith
  · simp [pow_two, hre]

lemma cheb (v vi : ℂ) (hv : v * vi = 1) (hc : (v + vi).re = 0) (k : ℕ) :
    (v ^ (2 * k) + vi ^ (2 * k)).im = 0 ∧ (v ^ (2 * k + 1) + vi ^ (2 * k + 1)).re = 0 := by
  induction k with
  | zero =>
    refine ⟨by simp, by simpa using hc⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have r1 : v ^ (2 * (n + 1)) + vi ^ (2 * (n + 1)) =
        (v + vi) * (v ^ (2 * n + 1) + vi ^ (2 * n + 1)) - (v ^ (2 * n) + vi ^ (2 * n)) := by
      linear_combination (-(vi ^ (2 * n) + v ^ (2 * n))) * hv
    have h1 : (v ^ (2 * (n + 1)) + vi ^ (2 * (n + 1))).im = 0 := by
      rw [r1, Complex.sub_im, Complex.mul_im, hc, ih2, ih1]; ring
    have r2 : v ^ (2 * (n + 1) + 1) + vi ^ (2 * (n + 1) + 1) =
        (v + vi) * (v ^ (2 * (n + 1)) + vi ^ (2 * (n + 1))) -
          (v ^ (2 * n + 1) + vi ^ (2 * n + 1)) := by
      linear_combination (-(vi ^ (2 * n + 1) + v ^ (2 * n + 1))) * hv
    refine ⟨h1, ?_⟩
    rw [r2, Complex.sub_re, Complex.mul_re, hc, h1, ih2]; ring

lemma re_zero_of_sq (c : ℂ) (r s : ℝ) (hr : 0 < r) (hs : s < 0) (h : (r : ℂ) * c ^ 2 = s) :
    c.re = 0 ∧ c ≠ 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [Complex.re_ofReal_mul, Complex.ofReal_re, pow_two, Complex.mul_re] at h1
  rw [Complex.im_ofReal_mul, Complex.ofReal_im, pow_two, Complex.mul_im] at h2
  have h3 : c.re * c.im = 0 := by
    rcases mul_eq_zero.mp h2 with h | h <;> linarith
  rcases mul_eq_zero.mp h3 with h | h
  · refine ⟨h, ?_⟩
    rintro rfl
    simp at h1
    linarith
  · exfalso
    rw [h] at h1
    nlinarith [mul_nonneg hr.le (mul_self_nonneg c.re)]

/-- All roots are simple. -/
lemma simple_root (k : ℕ) (hk : 1 ≤ k) (w : ℂ)
    (hP : I + w ^ k + w ^ (k + 1) + I * w ^ (2 * k + 1) = 0)
    (hD : (k : ℂ) * w ^ k + (k + 1) * w ^ (k + 1) + I * (2 * k + 1) * w ^ (2 * k + 1) = 0) :
    False := by
  have hk0 : k ≠ 0 := by omega
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp [hk0] at hP
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) (by norm_num)
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hw0 (by rw [← hv]; simp)
  obtain ⟨vi, hvi⟩ : ∃ vi, vi = v⁻¹ := ⟨_, rfl⟩
  have hvv : v * vi = 1 := by rw [hvi]; exact mul_inv_cancel₀ hv0
  obtain ⟨A, hA⟩ : ∃ A, A = v ^ (2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = vi ^ (2 * k + 1) := ⟨_, rfl⟩
  have hAB : A * B = 1 := by rw [hA, hB, ← mul_pow, hvv, one_pow]
  have e1 : w ^ k = A * vi := by
    rw [hA, ← hv, ← pow_mul, pow_succ, mul_assoc, hvv, mul_one]
  have e2 : w ^ (k + 1) = A * v := by
    rw [hA, ← hv, ← pow_mul]; ring
  have e3 : w ^ (2 * k + 1) = A ^ 2 := by rw [hA, ← hv, ← pow_mul, ← pow_mul]; ring_nf
  rw [e1, e2, e3] at hP hD
  have hc : I * (A + B) + (v + vi) = 0 := by
    linear_combination B * hP - (vi + v + I * A) * hAB
  have hd : I * (2 * k + 1) * (A - B) + (v - vi) = 0 := by
    linear_combination 2 * B * hD - (2 * k + 1) * B * hP - (v - vi + I * (2 * k + 1) * A) * hAB
  have ha : A + B = I * (v + vi) := by
    linear_combination (-I) * hc + (A + B) * Complex.I_sq
  have hd' : v - vi = -(I * (2 * k + 1) * (A - B)) := by linear_combination hd
  have h1 : (v + vi) ^ 2 - (v - vi) ^ 2 = 4 := by linear_combination 4 * hvv
  have hb2 : (A - B) ^ 2 = -(v + vi) ^ 2 - 4 := by
    have : (A - B) ^ 2 = (A + B) ^ 2 - 4 := by linear_combination (-4) * hAB
    rw [this, ha, mul_pow, Complex.I_sq]; ring
  have hsq : (-(I * (2 * k + 1) * (A - B))) ^ 2 = -((2 * k + 1) ^ 2 * (A - B) ^ 2) := by
    rw [neg_sq, mul_pow, mul_pow, Complex.I_sq]; ring
  rw [hd', hsq, hb2] at h1
  have hfin : ((2 * k + 1) ^ 2 - 1) * (v + vi) ^ 2 = -(4 * (2 * (k : ℂ) + 1) ^ 2 + 4) := by
    linear_combination (-1 : ℂ) * h1
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hre, hne⟩ := re_zero_of_sq (v + vi) ((2 * k + 1) ^ 2 - 1) (-(4 * (2 * (k : ℝ) + 1) ^ 2 + 4))
    (by nlinarith) (by nlinarith) (by push_cast; linear_combination hfin)
  have h2 := (cheb v vi hvv hre k).2
  rw [← hA, ← hB] at h2
  have h3 := congrArg Complex.re ha
  rw [h2, Complex.I_mul_re] at h3
  apply hne
  apply Complex.ext
  · simpa using hre
  · rw [Complex.zero_im]; linarith

end LRoots

theorem roots_symP (h : ℕ) (hh : 2 ≤ h) :
    ∃ w : Fin (h - 1) → ℂ, Function.Injective w ∧ (∀ j, 1 < ‖w j‖) ∧
      symP h = C Complex.I * (X + 1) * ∏ j, ((X - C (w j)) * (X - C (w j)⁻¹)) := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  change ∃ w : Fin k → ℂ, Function.Injective w ∧ (∀ j, 1 < ‖w j‖) ∧
      symP (k + 1) = C Complex.I * (X + 1) * ∏ j, ((X - C (w j)) * (X - C (w j)⁻¹))
  have hdeg := LRoots.natDegree_symP k hk
  have hP0 : symP (k + 1) ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hcard : (symP (k + 1)).roots.card = 2 * k + 1 := by
    rw [← hdeg]; exact IsAlgClosed.card_roots_eq_natDegree
  have hroot : ∀ a : ℂ, a ∈ (symP (k + 1)).roots ↔
      Complex.I + a ^ k + a ^ (k + 1) + Complex.I * a ^ (2 * k + 1) = 0 := by
    intro a
    rw [mem_roots hP0, IsRoot.def, LRoots.eval_symP]
  have hnodup : (symP (k + 1)).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [count_roots]
    by_contra hgt
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot (t := a) hP0).mp (by omega)
    rw [IsRoot.def, LRoots.eval_symP] at h1
    rw [IsRoot.def] at h2
    refine LRoots.simple_root k hk a h1 ?_
    rw [← LRoots.eval_deriv_symP k hk, h2, mul_zero]
  obtain ⟨S, hSdef⟩ : ∃ S, S = (symP (k + 1)).roots.toFinset := ⟨_, rfl⟩
  have hSval : S.val = (symP (k + 1)).roots := by
    rw [hSdef, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have hS : ∀ a : ℂ, a ∈ S ↔
      Complex.I + a ^ k + a ^ (k + 1) + Complex.I * a ^ (2 * k + 1) = 0 := by
    intro a
    rw [hSdef, Multiset.mem_toFinset, hroot]
  have hScard : S.card = 2 * k + 1 := by
    rw [Finset.card_def, hSval, hcard]
  have hprod : symP (k + 1) = C Complex.I * ∏ a ∈ S, (X - C a) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := symP (k + 1)) (by rw [hcard, hdeg])
    rw [LRoots.leadingCoeff_symP k hk, ← hSval] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  have hk0 : k ≠ 0 := by omega
  have h0 : ∀ a ∈ S, a ≠ 0 := by
    rintro a ha rfl
    have := (hS 0).mp ha
    simp [hk0] at this
  have hinv : ∀ a ∈ S, a⁻¹ ∈ S := by
    intro a ha
    have ha0 := h0 a ha
    have hP := (hS a).mp ha
    rw [hS]
    have hw : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0
    have hab : a ^ k * a⁻¹ ^ k = 1 := by rw [← mul_pow, hw, one_pow]
    have e1 : a ^ (2 * k + 1) = (a ^ k) ^ 2 * a := by ring
    have e2 : a⁻¹ ^ (2 * k + 1) = (a⁻¹ ^ k) ^ 2 * a⁻¹ := by ring
    rw [e1, pow_succ] at hP
    rw [e2, pow_succ]
    linear_combination (a⁻¹ ^ k) ^ 2 * a⁻¹ * hP
      - (a⁻¹ ^ k * a⁻¹ + a⁻¹ ^ k * a * a⁻¹ + Complex.I * (a ^ k * a⁻¹ ^ k + 1)) * hab
      - (a⁻¹ ^ k + Complex.I * (a ^ k * a⁻¹ ^ k) ^ 2) * hw
  have hneg1 : (-1 : ℂ) ∈ S := by
    rw [hS, pow_succ, Odd.neg_one_pow ⟨k, rfl⟩]; ring
  obtain ⟨T, hT⟩ : ∃ T, T = S.filter (fun a => 1 < ‖a‖) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = S.filter (fun a => ‖a‖ < 1) := ⟨_, rfl⟩
  have hSeq : S = insert (-1) (T ∪ U) := by
    ext a
    simp only [Finset.mem_insert, Finset.mem_union, hT, hU, Finset.mem_filter]
    constructor
    · intro ha
      rcases lt_trichotomy ‖a‖ 1 with h1 | h1 | h1
      · exact Or.inr (Or.inr ⟨ha, h1⟩)
      · exact Or.inl (LRoots.unit_root k a h1 ((hS a).mp ha))
      · exact Or.inr (Or.inl ⟨ha, h1⟩)
    · rintro (rfl | ⟨ha, -⟩ | ⟨ha, -⟩)
      · exact hneg1
      · exact ha
      · exact ha
  have hnotin : (-1 : ℂ) ∉ T ∪ U := by
    simp [hT, hU]
  have hdisj : Disjoint T U := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [hT, Finset.mem_filter] at ha
    rw [hU, Finset.mem_filter] at hb
    linarith [ha.2, hb.2]
  have hUT : U = T.image (fun a => a⁻¹) := by
    ext a
    simp only [hT, hU, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨ha, hlt⟩
      refine ⟨a⁻¹, ⟨hinv a ha, ?_⟩, inv_inv a⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr (h0 a ha))).mpr hlt
    · rintro ⟨b, ⟨hb, hlt⟩, rfl⟩
      refine ⟨hinv b hb, ?_⟩
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hlt
  have hinj : Function.Injective (fun a : ℂ => a⁻¹) := inv_injective
  have hTcard : T.card = k := by
    have h1 : S.card = (T ∪ U).card + 1 := by rw [hSeq, Finset.card_insert_of_notMem hnotin]
    rw [Finset.card_union_of_disjoint hdisj, hUT, Finset.card_image_of_injective _ hinj] at h1
    omega
  obtain ⟨e⟩ : Nonempty (T ≃ Fin k) := ⟨Finset.equivFinOfCardEq hTcard⟩
  refine ⟨fun j => (e.symm j : ℂ), Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
  · intro j
    have hmem : ∀ a ∈ T, 1 < ‖a‖ := by
      intro a ha
      rw [hT, Finset.mem_filter] at ha
      exact ha.2
    exact hmem _ (e.symm j).2
  · have hre : ∀ g : ℂ → ℂ[X], ∏ j, g (e.symm j : ℂ) = ∏ a ∈ T, g a := by
      intro g
      rw [← Finset.prod_coe_sort T g]
      exact Equiv.prod_comp e.symm (fun a : T => g a)
    rw [hre (fun a => (X - C a) * (X - C a⁻¹)), Finset.prod_mul_distrib, hprod, hSeq,
      Finset.prod_insert hnotin, Finset.prod_union hdisj, hUT,
      Finset.prod_image (fun x _ y _ hxy => hinj hxy)]
    simp only [map_neg, map_one, sub_neg_eq_add]
    ring

end QPillow
