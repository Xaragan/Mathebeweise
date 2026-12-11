/-
Module Y: the symmetric triples containing 0 contribute the cube of the cosine product.
-/
import Mathebeweise.Pillow.Common

namespace Pillow

/-! ### Arithmetic of `x ↦ (N - x) % N + r) % N` -/

private lemma sig0 {N r : ℕ} (hr : r < N) : ((N - 0) % N + r) % N = r := by
  simp [Nat.mod_eq_of_lt hr]

private lemma sig_le {N x r : ℕ} (hx : 0 < x) (hxr : x ≤ r) (hr : r < N) :
    ((N - x) % N + r) % N = r - x := by
  rw [Nat.mod_eq_of_lt (by omega : N - x < N)]
  have h : N - x + r = (r - x) + N := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma sig_gt {N x r : ℕ} (hxr : r < x) (hx : x < N) :
    ((N - x) % N + r) % N = N + r - x := by
  rw [Nat.mod_eq_of_lt (by omega : N - x < N)]
  have h : N - x + r = N + r - x := by omega
  rw [h, Nat.mod_eq_of_lt (by omega)]

/-! ### The three families -/

/-- The three families of symmetric triples containing `0`. -/
def symFam (N i a : ℕ) : Finset ℕ :=
  if i = 0 then {0, a, N - a} else if i = 1 then {0, a, 2 * a} else {0, N - 2 * a, N - a}

private lemma symFam_zero (N a : ℕ) : symFam N 0 a = {0, a, N - a} := by simp [symFam]
private lemma symFam_one (N a : ℕ) : symFam N 1 a = {0, a, 2 * a} := by simp [symFam]
private lemma symFam_two (N a : ℕ) : symFam N 2 a = {0, N - 2 * a, N - a} := by simp [symFam]

private lemma triple_mem {N x y : ℕ} (hx : 0 < x) (hxy : x < y) (hy : y < N) :
    ({0, x, y} : Finset ℕ) ∈ triples N := by
  rw [triples, Finset.mem_powersetCard]
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [Finset.mem_range]; omega
  · rw [Finset.card_eq_three]
    exact ⟨0, x, y, by omega, by omega, by omega, rfl⟩

private lemma symFam_mem {N i a : ℕ} (hi : i < 3) (ha : 1 ≤ a) (h2 : 2 * a < N) :
    symFam N i a ∈ triples N ∧ 0 ∈ symFam N i a ∧ IsSym N (symFam N i a) := by
  interval_cases i
  · rw [symFam_zero]
    refine ⟨triple_mem (by omega) (by omega) (by omega), by simp, 0, by omega, ?_⟩
    simp only [rot, neg, Finset.image_insert, Finset.image_singleton]
    rw [sig0 (by omega), sig_gt (x := a) (r := 0) (by omega) (by omega),
      sig_gt (x := N - a) (r := 0) (by omega) (by omega)]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · rw [symFam_one]
    refine ⟨triple_mem (by omega) (by omega) (by omega), by simp, 2 * a, by omega, ?_⟩
    simp only [rot, neg, Finset.image_insert, Finset.image_singleton]
    rw [sig0 (by omega), sig_le (x := a) (r := 2 * a) (by omega) (by omega) (by omega),
      sig_le (x := 2 * a) (r := 2 * a) (by omega) (by omega) (by omega)]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · rw [symFam_two]
    refine ⟨triple_mem (by omega) (by omega) (by omega), by simp, N - 2 * a, by omega, ?_⟩
    simp only [rot, neg, Finset.image_insert, Finset.image_singleton]
    rw [sig0 (by omega),
      sig_le (x := N - 2 * a) (r := N - 2 * a) (by omega) (by omega) (by omega),
      sig_gt (x := N - a) (r := N - 2 * a) (by omega) (by omega)]
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-! ### Classification -/

private lemma classify {N b c r : ℕ} (hb : 0 < b) (hbc : b < c) (hc : c < N) (hr : r < N)
    (h : rot N r (neg N {0, b, c}) = {0, b, c}) :
    ∃ i, i < 3 ∧ ∃ a, 1 ≤ a ∧ 2 * a < N ∧ symFam N i a = {0, b, c} := by
  have h' : ((({0, b, c} : Finset ℕ).image fun a => (N - a) % N).image fun a => (a + r) % N)
      = {0, b, c} := h
  have key : ∀ x ∈ ({0, b, c} : Finset ℕ), ((N - x) % N + r) % N ∈ ({0, b, c} : Finset ℕ) := by
    intro x hx
    have := Finset.mem_image_of_mem (fun a => (a + r) % N)
      (Finset.mem_image_of_mem (fun a => (N - a) % N) hx)
    exact (Finset.ext_iff.mp h' _).mp this
  have h0 := key 0 (by simp)
  have hB := key b (by simp)
  have hC := key c (by simp)
  rw [sig0 hr] at h0
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 hB hC
  rcases h0 with h0 | h0 | h0
  · -- r = 0
    rw [sig_gt (by omega) (by omega)] at hB hC
    refine ⟨0, by norm_num, b, by omega, by omega, ?_⟩
    have e : N - b = c := by omega
    rw [symFam_zero, e]
  · -- r = b
    rw [sig_gt (by omega) (by omega)] at hC
    refine ⟨2, by norm_num, N - c, by omega, by omega, ?_⟩
    have e1 : N - 2 * (N - c) = b := by omega
    have e2 : N - (N - c) = c := by omega
    rw [symFam_two, e1, e2]
  · -- r = c
    rw [sig_le (by omega) (by omega) (by omega)] at hB
    refine ⟨1, by norm_num, b, by omega, by omega, ?_⟩
    have e : 2 * b = c := by omega
    rw [symFam_one, e]

private lemma classify' {N : ℕ} {T : Finset ℕ} (hT : T ∈ triples N) (h0 : 0 ∈ T)
    (hs : IsSym N T) : ∃ i, i < 3 ∧ ∃ a, 1 ≤ a ∧ 2 * a < N ∧ symFam N i a = T := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hT
  have hc2 : (T.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0, hcard]
  obtain ⟨b, c, hbc, hE⟩ := Finset.card_eq_two.mp hc2
  have hTe : T = {0, b, c} := by rw [← Finset.insert_erase h0, hE]
  have hbm : b ∈ T.erase 0 := by rw [hE]; simp
  have hcm : c ∈ T.erase 0 := by rw [hE]; simp
  have hb0 : b ≠ 0 := (Finset.mem_erase.mp hbm).1
  have hc0 : c ≠ 0 := (Finset.mem_erase.mp hcm).1
  have hbN : b < N := Finset.mem_range.mp (hsub (Finset.mem_erase.mp hbm).2)
  have hcN : c < N := Finset.mem_range.mp (hsub (Finset.mem_erase.mp hcm).2)
  obtain ⟨r, hr, h⟩ := hs
  rcases lt_or_gt_of_ne hbc with hlt | hlt
  · subst hTe
    exact classify (by omega) hlt hcN hr h
  · have hTe' : T = {0, c, b} := by rw [hTe, Finset.pair_comm]
    subst hTe'
    exact classify (by omega) hlt hbN hr h

/-! ### Injectivity -/

private lemma triple_eq {x y u v : ℕ} (h : ({0, x, y} : Finset ℕ) = {0, u, v}) :
    (x = 0 ∨ x = u ∨ x = v) ∧ (y = 0 ∨ y = u ∨ y = v) ∧
    (u = 0 ∨ u = x ∨ u = y) ∧ (v = 0 ∨ v = x ∨ v = y) := by
  have e := Finset.ext_iff.mp h
  have hx := (e x).mp (by simp)
  have hy := (e y).mp (by simp)
  have hu := (e u).mpr (by simp)
  have hv := (e v).mpr (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hu hv
  exact ⟨hx, hy, hu, hv⟩

private lemma symFam_inj {N i j a b : ℕ} (hi : i < 3) (hj : j < 3) (ha : 1 ≤ a)
    (ha2 : 2 * a < N) (hb : 1 ≤ b) (hb2 : 2 * b < N) (h3 : 3 * a ≠ N)
    (h : symFam N i a = symFam N j b) : i = j ∧ a = b := by
  interval_cases i <;> interval_cases j <;>
    simp only [symFam_zero, symFam_one, symFam_two] at h <;>
    obtain ⟨h1, h2, h3', h4⟩ := triple_eq h <;> omega

/-! ### The value of `Ssum` -/

private lemma Ssum_triple (N : ℕ) {x y z : ℕ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Ssum N {x, y, z} = zeta N ^ x + zeta N ^ y + zeta N ^ z := by
  unfold Ssum
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]; ring

private lemma zeta_pow (N a : ℕ) :
    zeta N ^ a = Complex.exp (((2 * Real.pi * a / N : ℝ) : ℂ) * Complex.I) := by
  unfold zeta
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma zeta_pow_self {N : ℕ} (hN : N ≠ 0) : zeta N ^ N = 1 := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have : (N : ℂ) * (2 * Real.pi * Complex.I / N) = 2 * Real.pi * Complex.I := by field_simp
  rw [this, Complex.exp_two_pi_mul_I]

private lemma normSq_zeta_pow (N a : ℕ) : Complex.normSq (zeta N ^ a) = 1 := by
  rw [Complex.normSq_eq_norm_sq, zeta_pow, Complex.norm_exp_ofReal_mul_I]; norm_num

private lemma zeta_mul {N a : ℕ} (hN : N ≠ 0) (ha : a ≤ N) :
    zeta N ^ a * zeta N ^ (N - a) = 1 := by
  rw [← pow_add, show a + (N - a) = N by omega, zeta_pow_self hN]

private lemma one_add_cos {N a : ℕ} (hN : N ≠ 0) (ha : a ≤ N) :
    1 + zeta N ^ a + zeta N ^ (N - a)
      = ((1 + 2 * Real.cos (2 * Real.pi * a / N) : ℝ) : ℂ) := by
  have hm := zeta_mul hN ha
  have hinv : zeta N ^ (N - a) = (zeta N ^ a)⁻¹ := eq_inv_of_mul_eq_one_right hm
  rw [hinv, zeta_pow, ← Complex.exp_neg]
  push_cast
  rw [Complex.cos, neg_mul]
  ring

private lemma F_symFam {N i a : ℕ} (hi : i < 3) (ha : 1 ≤ a) (h2 : 2 * a < N) :
    1 + Complex.normSq (Ssum N (symFam N i a))
      = 1 + (1 + 2 * Real.cos (2 * Real.pi * a / N)) ^ 2 := by
  have hN : N ≠ 0 := by omega
  have hm := zeta_mul hN (by omega : a ≤ N)
  have hc := one_add_cos hN (by omega : a ≤ N)
  have hA : Complex.normSq (1 + zeta N ^ a + zeta N ^ (N - a))
      = (1 + 2 * Real.cos (2 * Real.pi * a / N)) ^ 2 := by
    rw [hc, Complex.normSq_ofReal, sq]
  congr 1
  interval_cases i
  · rw [symFam_zero, Ssum_triple N (by omega) (by omega) (by omega), pow_zero, hA]
  · rw [symFam_one, Ssum_triple N (by omega) (by omega) (by omega), pow_zero]
    have e : 1 + zeta N ^ a + zeta N ^ (2 * a)
        = zeta N ^ a * (1 + zeta N ^ a + zeta N ^ (N - a)) := by
      rw [pow_mul']; linear_combination (-1 : ℂ) * hm
    rw [e, Complex.normSq_mul, normSq_zeta_pow, one_mul, hA]
  · rw [symFam_two, Ssum_triple N (by omega) (by omega) (by omega), pow_zero]
    have e2 : zeta N ^ (N - 2 * a) = (zeta N ^ (N - a)) ^ 2 := by
      rw [← pow_mul, show (N - a) * 2 = (N - 2 * a) + N by omega, pow_add, zeta_pow_self hN,
        mul_one]
    have e : 1 + zeta N ^ (N - 2 * a) + zeta N ^ (N - a)
        = zeta N ^ (N - a) * (1 + zeta N ^ a + zeta N ^ (N - a)) := by
      rw [e2]; linear_combination (-1 : ℂ) * hm
    rw [e, Complex.normSq_mul, normSq_zeta_pow, one_mul, hA]

private lemma cos_third {N a : ℕ} (ha : 1 ≤ a) (h3 : 3 * a = N) :
    Real.cos (2 * Real.pi * a / N) = -1 / 2 := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have e : 2 * Real.pi * a / N = Real.pi - Real.pi / 3 := by
    rw [← h3]; push_cast; field_simp; ring
  rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]; ring

/-! ### The interface theorem -/

open Classical in
theorem sym_prod (N : ℕ) (hN : 3 ≤ N) :
    ∏ T ∈ (triples N).filter (fun T => 0 ∈ T ∧ IsSym N T), (1 + Complex.normSq (Ssum N T))
      = (∏ d ∈ Finset.Icc 1 ((N - 1) / 2),
          (1 + (1 + 2 * Real.cos (2 * Real.pi * d / N)) ^ 2)) ^ 3 := by
  have hmemI : ∀ a, a ∈ Finset.Icc 1 ((N - 1) / 2) ↔ 1 ≤ a ∧ 2 * a < N := by
    intro a; rw [Finset.mem_Icc]; omega
  have key : ∏ p ∈ Finset.range 3 ×ˢ Finset.Icc 1 ((N - 1) / 2),
        (1 + Complex.normSq (Ssum N (symFam N p.1 p.2)))
      = ∏ T ∈ (triples N).filter (fun T => 0 ∈ T ∧ IsSym N T),
        (1 + Complex.normSq (Ssum N T)) := by
    refine Finset.prod_bij_ne_one (fun p _ _ => symFam N p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp _
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      obtain ⟨ha, h2⟩ := (hmemI _).mp hp2
      rw [Finset.mem_filter]
      obtain ⟨m1, m2, m3⟩ := symFam_mem (Finset.mem_range.mp hp1) ha h2
      exact ⟨m1, m2, m3⟩
    · intro p hp hp1 q hq hq1 h
      obtain ⟨hpi, hpa⟩ := Finset.mem_product.mp hp
      obtain ⟨hqi, hqa⟩ := Finset.mem_product.mp hq
      obtain ⟨ha, h2⟩ := (hmemI _).mp hpa
      obtain ⟨hb, hb2⟩ := (hmemI _).mp hqa
      have h3 : 3 * p.2 ≠ N := by
        intro h3
        apply hp1
        rw [F_symFam (Finset.mem_range.mp hpi) ha h2, cos_third ha h3]
        norm_num
      obtain ⟨e1, e2⟩ := symFam_inj (Finset.mem_range.mp hpi) (Finset.mem_range.mp hqi)
        ha h2 hb hb2 h3 h
      exact Prod.ext e1 e2
    · intro T hT _
      obtain ⟨hT1, hT0, hTs⟩ := Finset.mem_filter.mp hT
      obtain ⟨i, hi, a, ha, h2, rfl⟩ := classify' hT1 hT0 hTs
      exact ⟨(i, a), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, (hmemI a).mpr ⟨ha, h2⟩⟩,
        by assumption, rfl⟩
    · intros; rfl
  rw [← key, Finset.prod_product]
  have step : ∀ i ∈ Finset.range 3, ∏ a ∈ Finset.Icc 1 ((N - 1) / 2),
        (1 + Complex.normSq (Ssum N (symFam N (i, a).1 (i, a).2)))
      = ∏ d ∈ Finset.Icc 1 ((N - 1) / 2),
          (1 + (1 + 2 * Real.cos (2 * Real.pi * d / N)) ^ 2) := by
    intro i hi
    refine Finset.prod_congr rfl fun a ha => ?_
    obtain ⟨ha1, h2⟩ := (hmemI a).mp ha
    exact F_symFam (Finset.mem_range.mp hi) ha1 h2
  rw [Finset.prod_congr rfl step, Finset.prod_const, Finset.card_range]

end Pillow

