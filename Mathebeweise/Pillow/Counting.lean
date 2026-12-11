/-
Module C: rotations of triples and counting.
-/
import Mathebeweise.Pillow.Common

namespace Pillow

open Finset

/-! ### Basic facts about `zeta` -/

private lemma zeta_prim (N : ℕ) (hN : N ≠ 0) : IsPrimitiveRoot (zeta N) N :=
  Complex.isPrimitiveRoot_exp N hN

private lemma zeta_pow_N (N : ℕ) : zeta N ^ N = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp
  · exact (zeta_prim N h.ne').pow_eq_one

private lemma zeta_ne_zero (N : ℕ) : zeta N ≠ 0 := Complex.exp_ne_zero _

private lemma zeta_inv (N : ℕ) : (zeta N)⁻¹ = (starRingEnd ℂ) (zeta N) := by
  unfold zeta
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
  ring

private lemma zeta_inv_pow_N (N : ℕ) : (zeta N)⁻¹ ^ N = 1 := by
  rw [inv_pow, zeta_pow_N, inv_one]

private lemma normSq_zeta (N : ℕ) : Complex.normSq (zeta N) = 1 := by
  have h2 : (zeta N) * (starRingEnd ℂ) (zeta N) = 1 := by
    rw [← zeta_inv, mul_inv_cancel₀ (zeta_ne_zero N)]
  rw [Complex.mul_conj] at h2
  exact_mod_cast h2

/-! ### Rotations -/

private lemma rot_injOn (N r : ℕ) (T : Finset ℕ) (hT : T ⊆ range N) :
    Set.InjOn (fun a => (a + r) % N) T := by
  intro a ha b hb h
  have ha' := mem_range.mp (hT (mem_coe.mp ha))
  have hb' := mem_range.mp (hT (mem_coe.mp hb))
  have h' : a + r ≡ b + r [MOD N] := h
  have h2 : a % N = b % N := Nat.ModEq.add_right_cancel' r h'
  rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2

private lemma triples_sub {N : ℕ} {T : Finset ℕ} (hT : T ∈ triples N) : T ⊆ range N :=
  (mem_powersetCard.mp hT).1

private lemma triples_card {N : ℕ} {T : Finset ℕ} (hT : T ∈ triples N) : T.card = 3 :=
  (mem_powersetCard.mp hT).2

theorem rot_mem (N : ℕ) (hN : 3 ≤ N) (r : ℕ) (T : Finset ℕ) (hT : T ∈ triples N) :
    rot N r T ∈ triples N := by
  unfold triples
  rw [mem_powersetCard]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [rot, mem_image] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · rw [rot, card_image_of_injOn (rot_injOn N r T (triples_sub hT)), triples_card hT]

private lemma Ssum_rot (N r : ℕ) (T : Finset ℕ) (hT : T ⊆ range N) :
    Ssum N (rot N r T) = zeta N ^ r * Ssum N T := by
  unfold Ssum rot
  rw [sum_image (rot_injOn N r T hT), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← pow_eq_pow_mod _ (zeta_pow_N N), pow_add, mul_comm]

private lemma Ssum'_rot (N r : ℕ) (T : Finset ℕ) (hT : T ⊆ range N) :
    Ssum' N (rot N r T) = (zeta N)⁻¹ ^ r * Ssum' N T := by
  unfold Ssum' rot
  rw [sum_image (rot_injOn N r T hT), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← pow_eq_pow_mod _ (zeta_inv_pow_N N), pow_add, mul_comm]

theorem SS_rot (N : ℕ) (hN : 3 ≤ N) (r : ℕ) (T : Finset ℕ) (hT : T ∈ triples N) :
    SS N (rot N r T) = SS N T := by
  unfold SS
  rw [Ssum_rot _ _ _ (triples_sub hT), Ssum'_rot _ _ _ (triples_sub hT)]
  have h1 : zeta N ^ r * (zeta N)⁻¹ ^ r = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (zeta_ne_zero N), one_pow]
  linear_combination (Ssum N T * Ssum' N T) * h1

private lemma Ssum'_eq_conj (N : ℕ) (T : Finset ℕ) :
    Ssum' N T = (starRingEnd ℂ) (Ssum N T) := by
  unfold Ssum Ssum'
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_pow, zeta_inv]

theorem SS_eq_normSq (N : ℕ) (T : Finset ℕ) :
    SS N T = ((Complex.normSq (Ssum N T) : ℝ) : ℂ) := by
  rw [SS, Ssum'_eq_conj, Complex.mul_conj]

private lemma SS_eq_zero_iff (N : ℕ) (T : Finset ℕ) : SS N T = 0 ↔ Ssum N T = 0 := by
  rw [SS_eq_normSq, Complex.ofReal_eq_zero, Complex.normSq_eq_zero]

theorem rot_inj (N : ℕ) (hN : 3 ≤ N) (T : Finset ℕ) (hT : T ∈ triples N) (hS : SS N T ≠ 0)
    (r r' : ℕ) (hr : r < N) (hr' : r' < N) (h : rot N r T = rot N r' T) : r = r' := by
  have hT' := triples_sub hT
  have hS' : Ssum N T ≠ 0 := fun h0 => hS ((SS_eq_zero_iff N T).mpr h0)
  have h1 := congrArg (Ssum N) h
  rw [Ssum_rot _ _ _ hT', Ssum_rot _ _ _ hT'] at h1
  have h2 := mul_right_cancel₀ hS' h1
  exact (zeta_prim N (by omega)).pow_inj hr hr' h2

/-! ### Triples with vanishing sum -/

private lemma exists_sorted (T : Finset ℕ) (h : T.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ T = {a, b, c} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp h
  have key : ∀ p q r : ℕ, ({x, y, z} : Finset ℕ) = {p, q, r} ↔
      ∀ w, (w = x ∨ w = y ∨ w = z) ↔ (w = p ∨ w = q ∨ w = r) := by
    intro p q r
    rw [Finset.ext_iff]
    simp only [mem_insert, mem_singleton]
  rcases lt_or_gt_of_ne hxy with h1 | h1 <;> rcases lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne hyz with h3 | h3
  · exact ⟨x, y, z, by omega, by omega, (key _ _ _).mpr fun w => by tauto⟩
  · exact ⟨x, z, y, by omega, by omega, (key _ _ _).mpr fun w => by tauto⟩
  · omega
  · exact ⟨z, x, y, by omega, by omega, (key _ _ _).mpr fun w => by tauto⟩
  · exact ⟨y, x, z, by omega, by omega, (key _ _ _).mpr fun w => by tauto⟩
  · omega
  · exact ⟨y, z, x, by omega, by omega, (key _ _ _).mpr fun w => by tauto⟩
  · exact ⟨z, y, x, by omega, by omega, (key _ _ _).mpr fun w => by tauto⟩

private lemma Ssum_three (N a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Ssum N {a, b, c} = zeta N ^ a + zeta N ^ b + zeta N ^ c := by
  unfold Ssum
  rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton, add_assoc]

private lemma cube_eq (u v w : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h : u + v + w = 0) (h' : u⁻¹ + v⁻¹ + w⁻¹ = 0) : u ^ 3 = v ^ 3 := by
  have h2 : u * v + v * w + w * u = 0 := by
    have e : u * v + v * w + w * u = u * v * w * (u⁻¹ + v⁻¹ + w⁻¹) := by
      field_simp
      ring
    rw [e, h', mul_zero]
  linear_combination (u - v) * (u + v) * h - (u - v) * h2

private lemma pair_dvd (N : ℕ) (hN : N ≠ 0) (a b : ℕ) (hab : a < b)
    (h : (zeta N ^ a) ^ 3 = (zeta N ^ b) ^ 3) : N ∣ 3 * (b - a) := by
  rw [← pow_mul, ← pow_mul] at h
  have e : zeta N ^ (b * 3) = zeta N ^ (a * 3) * zeta N ^ (3 * (b - a)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [e] at h
  have h1 : zeta N ^ (3 * (b - a)) = 1 := by
    have h2 : zeta N ^ (a * 3) * zeta N ^ (3 * (b - a)) = zeta N ^ (a * 3) * 1 := by
      rw [mul_one]; exact h.symm
    exact mul_left_cancel₀ (pow_ne_zero _ (zeta_ne_zero N)) h2
  exact (zeta_prim N hN).dvd_of_pow_eq_one _ h1

private lemma arith (N a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c < N)
    (h1 : N ∣ 3 * (b - a)) (h2 : N ∣ 3 * (c - b)) (h3 : N ∣ 3 * (c - a)) :
    ∃ k, N = 3 * k ∧ b = a + k ∧ c = a + 2 * k := by
  obtain ⟨q1, hq1⟩ := h1
  obtain ⟨q2, hq2⟩ := h2
  obtain ⟨q3, hq3⟩ := h3
  have b1 : q1 < 3 := by
    by_contra hh
    have : N * 3 ≤ N * q1 := Nat.mul_le_mul_left _ (by omega)
    omega
  have b2 : q2 < 3 := by
    by_contra hh
    have : N * 3 ≤ N * q2 := Nat.mul_le_mul_left _ (by omega)
    omega
  have b3 : q3 < 3 := by
    by_contra hh
    have : N * 3 ≤ N * q3 := Nat.mul_le_mul_left _ (by omega)
    omega
  interval_cases q1 <;> interval_cases q2 <;> interval_cases q3 <;>
    first
      | (exfalso; omega)
      | exact ⟨b - a, by omega, by omega, by omega⟩

private lemma zero_structure (N : ℕ) (hN : 3 ≤ N) (a b c : ℕ) (hab : a < b) (hbc : b < c)
    (hc : c < N) (h : Ssum N {a, b, c} = 0) : ∃ k, N = 3 * k ∧ b = a + k ∧ c = a + 2 * k := by
  have hN0 : N ≠ 0 := by omega
  have h' : (starRingEnd ℂ) (Ssum N {a, b, c}) = 0 := by rw [h, map_zero]
  rw [Ssum_three _ _ _ _ (by omega) (by omega) (by omega)] at h h'
  simp only [map_add, map_pow, ← zeta_inv, inv_pow] at h'
  have nz : ∀ n, zeta N ^ n ≠ 0 := fun n => pow_ne_zero _ (zeta_ne_zero N)
  have e1 := cube_eq _ _ _ (nz a) (nz b) (nz c) h h'
  have e2 := cube_eq (zeta N ^ b) (zeta N ^ c) (zeta N ^ a) (nz b) (nz c) (nz a)
    (by linear_combination h) (by linear_combination h')
  have e3 := e1.trans e2
  exact arith N a b c hab hbc hc (pair_dvd N hN0 a b hab e1) (pair_dvd N hN0 b c hbc e2)
    (pair_dvd N hN0 a c (by omega) e3)

private lemma equi_zero (N k a : ℕ) (hk : 0 < k) (hN : N = 3 * k) :
    zeta N ^ a + zeta N ^ (a + k) + zeta N ^ (a + 2 * k) = 0 := by
  have hp := zeta_prim N (by omega)
  have h1 : zeta N ^ k ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have h3 : (zeta N ^ k) ^ 3 = 1 := by
    rw [← pow_mul, mul_comm, ← hN]; exact zeta_pow_N N
  have h0 : 1 + zeta N ^ k + (zeta N ^ k) ^ 2 = 0 := by
    have h4 : (zeta N ^ k - 1) * (1 + zeta N ^ k + (zeta N ^ k) ^ 2) = 0 := by
      linear_combination h3
    exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr h1)
  rw [pow_add, pow_add, mul_comm 2 k, pow_mul]
  linear_combination zeta N ^ a * h0

/-- The equilateral triple starting at `a`. -/
private def equi (k a : ℕ) : Finset ℕ := {a, a + k, a + 2 * k}

private lemma zero_filter_of_not_dvd (N : ℕ) (hN : 3 ≤ N) (h : ¬ 3 ∣ N) :
    (triples N).filter (fun T => SS N T = 0) = ∅ := by
  rw [filter_eq_empty_iff]
  intro T hT h0
  rw [SS_eq_zero_iff] at h0
  obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted T (triples_card hT)
  have hcN : c < N := mem_range.mp (triples_sub hT (by simp))
  obtain ⟨k, hk, -, -⟩ := zero_structure N hN a b c hab hbc hcN h0
  exact h ⟨k, hk⟩

private lemma zero_filter_of_dvd (N k : ℕ) (hk : 0 < k) (hN : N = 3 * k) :
    (triples N).filter (fun T => SS N T = 0) = (range k).image (equi k) := by
  ext T
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨hT, h0⟩
    rw [SS_eq_zero_iff] at h0
    obtain ⟨a, b, c, hab, hbc, rfl⟩ := exists_sorted T (triples_card hT)
    have hcN : c < N := mem_range.mp (triples_sub hT (by simp))
    obtain ⟨k', hk', hb, hc⟩ := zero_structure N (by omega) a b c hab hbc hcN h0
    have hkk : k' = k := by omega
    subst hkk
    subst hb
    subst hc
    exact ⟨a, mem_range.mpr (by omega), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have ha := mem_range.mp ha
    refine ⟨?_, ?_⟩
    · unfold triples
      rw [mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [equi, mem_insert, mem_singleton] at hx
        rw [mem_range]
        omega
      · exact card_eq_three.mpr ⟨a, a + k, a + 2 * k, by omega, by omega, by omega, rfl⟩
    · rw [SS_eq_zero_iff, equi, Ssum_three _ _ _ _ (by omega) (by omega) (by omega)]
      exact equi_zero N k a hk hN

private lemma equi_injOn (k : ℕ) (hk : 0 < k) : Set.InjOn (equi k) (range k : Finset ℕ) := by
  intro a _ a' _ h
  have h1 : a ∈ equi k a' := by rw [← h]; simp [equi]
  have h2 : a' ∈ equi k a := by rw [h]; simp [equi]
  simp only [equi, mem_insert, mem_singleton] at h1 h2
  omega

private lemma six_choose (N : ℕ) : 6 * N.choose 3 = (N - 2) * ((N - 1) * N) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose N 3
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero] at h
  have h6 : Nat.factorial 3 = 6 := by decide
  rw [h6] at h
  rw [← h]
  simp

theorem card_SS_ne_zero (N : ℕ) (hN : 3 ≤ N) :
    ((triples N).filter fun T => SS N T ≠ 0).card = N * ((N - 1) * (N - 2) / 6) := by
  have hsplit : ((triples N).filter fun T => SS N T = 0).card
      + ((triples N).filter fun T => SS N T ≠ 0).card = (triples N).card :=
    card_filter_add_card_filter_not _
  have htot : (triples N).card = N.choose 3 := by
    rw [triples, card_powersetCard, card_range]
  have h6 := six_choose N
  by_cases h3 : 3 ∣ N
  · obtain ⟨k, hk⟩ := h3
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    subst hk
    have hz : ((triples (3 * (j + 1))).filter fun T => SS (3 * (j + 1)) T = 0).card = j + 1 := by
      rw [zero_filter_of_dvd _ (j + 1) (by omega) rfl,
        card_image_of_injOn (equi_injOn (j + 1) (by omega)), card_range]
    obtain ⟨t, ht⟩ : ∃ t, j * (j + 1) = 2 * t := by
      obtain ⟨t, ht⟩ := Nat.even_mul_succ_self j
      exact ⟨t, by omega⟩
    have e1 : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
    have e2 : 3 * (j + 1) - 2 = 3 * j + 1 := by omega
    have e3 : (3 * j + 2) * (3 * j + 1) = 6 * (3 * t) + 2 := by
      calc (3 * j + 2) * (3 * j + 1) = 9 * (j * (j + 1)) + 2 := by ring
        _ = 6 * (3 * t) + 2 := by rw [ht]; ring
    have e4 : (3 * j + 2) * (3 * j + 1) / 6 = 3 * t := by omega
    have e5 : (3 * (j + 1)).choose 3 = (j + 1) * (9 * t) + (j + 1) := by
      have e3' : (3 * j + 1) * ((3 * j + 2) * (3 * (j + 1)))
          = (3 * (j + 1)) * ((3 * j + 2) * (3 * j + 1)) := by ring
      have : 6 * (3 * (j + 1)).choose 3 = 6 * ((j + 1) * (9 * t) + (j + 1)) := by
        rw [h6, e1, e2, e3', e3]
        ring
      omega
    rw [e1, e2, e4]
    have e6 : (3 * (j + 1)) * (3 * t) = (j + 1) * (9 * t) := by ring
    rw [e6]
    omega
  · have hz : ((triples N).filter fun T => SS N T = 0).card = 0 := by
      rw [zero_filter_of_not_dvd N hN h3, card_empty]
    have d6 : 6 ∣ (N - 1) * (N - 2) := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
      have hc : N % 6 = 1 ∨ N % 6 = 2 ∨ N % 6 = 4 ∨ N % 6 = 5 := by omega
      rcases hc with hc | hc | hc | hc
      · have : (N - 1) % 6 = 0 := by omega
        rw [this]; simp
      · have : (N - 2) % 6 = 0 := by omega
        rw [this]; simp
      · have a1 : (N - 1) % 6 = 3 := by omega
        have a2 : (N - 2) % 6 = 2 := by omega
        rw [a1, a2]
      · have a1 : (N - 1) % 6 = 4 := by omega
        have a2 : (N - 2) % 6 = 3 := by omega
        rw [a1, a2]
    obtain ⟨q, hq⟩ := d6
    rw [hq, Nat.mul_div_cancel_left _ (by norm_num : 0 < 6)]
    have e : 6 * N.choose 3 = 6 * (N * q) := by
      rw [h6, mul_comm (N - 1) N, ← mul_assoc, mul_comm (N - 2) N, mul_assoc,
        mul_comm (N - 2) (N - 1), hq]
      ring
    omega

/-! ### Double counting -/

private lemma rot_rot (N r s : ℕ) (T : Finset ℕ) : rot N s (rot N r T) = rot N (r + s) T := by
  unfold rot
  rw [image_image]
  apply image_congr
  intro a _
  show ((a + r) % N + s) % N = (a + (r + s)) % N
  rw [Nat.mod_add_mod, add_assoc]

private lemma rot_N (N : ℕ) (T : Finset ℕ) (hT : T ⊆ range N) : rot N N T = T := by
  unfold rot
  conv_rhs => rw [← image_id (s := T)]
  apply image_congr
  intro a ha
  have h := mem_range.mp (hT (mem_coe.mp ha))
  show (a + N) % N = id a
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h]
  rfl

private lemma normSq_Ssum_rot (N r : ℕ) (T : Finset ℕ) (hT : T ⊆ range N) :
    Complex.normSq (Ssum N (rot N r T)) = Complex.normSq (Ssum N T) := by
  rw [Ssum_rot _ _ _ hT, map_mul, map_pow, normSq_zeta, one_pow, one_mul]

theorem prod_cube (N : ℕ) (hN : 3 ≤ N) :
    (∏ T ∈ triples N, (1 + Complex.normSq (Ssum N T))) ^ 3
      = (∏ T ∈ (triples N).filter (fun T => 0 ∈ T), (1 + Complex.normSq (Ssum N T))) ^ N := by
  have h1 : (∏ T ∈ triples N, (1 + Complex.normSq (Ssum N T))) ^ 3
      = ∏ T ∈ triples N, ∏ _a ∈ T, (1 + Complex.normSq (Ssum N T)) := by
    rw [← prod_pow]
    refine prod_congr rfl fun T hT => ?_
    rw [prod_const, triples_card hT]
  have h2 : ∏ T ∈ triples N, ∏ _a ∈ T, (1 + Complex.normSq (Ssum N T))
      = ∏ a ∈ range N, ∏ T ∈ (triples N).filter (fun T => a ∈ T),
          (1 + Complex.normSq (Ssum N T)) := by
    apply prod_comm'
    intro T a
    simp only [mem_filter]
    constructor
    · rintro ⟨hT, ha⟩
      exact ⟨⟨hT, ha⟩, triples_sub hT ha⟩
    · rintro ⟨⟨hT, ha⟩, _⟩
      exact ⟨hT, ha⟩
  have h3 : ∀ a ∈ range N, ∏ T ∈ (triples N).filter (fun T => a ∈ T),
      (1 + Complex.normSq (Ssum N T))
      = ∏ T ∈ (triples N).filter (fun T => 0 ∈ T), (1 + Complex.normSq (Ssum N T)) := by
    intro a ha
    have ha := mem_range.mp ha
    symm
    apply prod_bij (fun T _ => rot N a T)
    · intro T hT
      rw [mem_filter] at hT ⊢
      refine ⟨rot_mem N hN a T hT.1, ?_⟩
      rw [rot, mem_image]
      exact ⟨0, hT.2, by rw [zero_add, Nat.mod_eq_of_lt ha]⟩
    · intro T hT T' hT' h
      rw [mem_filter] at hT hT'
      have h4 := congrArg (rot N (N - a)) h
      rwa [rot_rot, rot_rot, show a + (N - a) = N by omega, rot_N _ _ (triples_sub hT.1),
        rot_N _ _ (triples_sub hT'.1)] at h4
    · intro T hT
      rw [mem_filter] at hT
      refine ⟨rot N (N - a) T, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨rot_mem N hN _ T hT.1, ?_⟩
        rw [rot, mem_image]
        exact ⟨a, hT.2, by rw [Nat.add_sub_cancel' ha.le, Nat.mod_self]⟩
      · rw [rot_rot, show N - a + a = N by omega, rot_N _ _ (triples_sub hT.1)]
    · intro T hT
      rw [mem_filter] at hT
      rw [normSq_Ssum_rot _ _ _ (triples_sub hT.1)]
  rw [h1, h2, prod_congr rfl h3, prod_const, card_range]

end Pillow

