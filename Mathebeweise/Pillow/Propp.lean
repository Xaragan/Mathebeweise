/-
Propp's conjecture for Aztec pillows, from the product formula.
-/
import Mathebeweise.Pillow.Main
import Mathebeweise.Pillow.Small
import Mathebeweise.Pillow.SymProd
import Mathebeweise.Pillow.Galois

open Polynomial

namespace Pillow

lemma nat_sq_of_cube_eq {A s l : ℕ} (hA : 0 < A) (h : A ^ 3 = s ^ 3 * l ^ 2) :
    ∃ j, A = s * j ^ 2 := by
  have hs : s ∣ A := (Nat.pow_dvd_pow_iff (by norm_num : (3 : ℕ) ≠ 0)).1 ⟨l ^ 2, h⟩
  obtain ⟨k, rfl⟩ := hs
  have hs0 : 0 < s := Nat.pos_of_mul_pos_right hA
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left hA
  have h2 : k ^ 3 = l ^ 2 := by
    have : s ^ 3 * k ^ 3 = s ^ 3 * l ^ 2 := by rw [← h]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hs0 3) this
  have hk : k ∣ l :=
    (Nat.pow_dvd_pow_iff (by norm_num : (2 : ℕ) ≠ 0)).1 ⟨k, by rw [← h2]; ring⟩
  obtain ⟨j, rfl⟩ := hk
  refine ⟨j, ?_⟩
  have h3 : k ^ 2 * k = k ^ 2 * j ^ 2 := by
    have : k ^ 3 = (k * j) ^ 2 := h2
    calc k ^ 2 * k = k ^ 3 := by ring
      _ = (k * j) ^ 2 := this
      _ = k ^ 2 * j ^ 2 := by ring
  rw [Nat.eq_of_mul_eq_mul_left (pow_pos hk0 2) h3]

lemma eval_one_Zpoly (n : ℕ) : (Zpoly n).eval 1 = (numTilings n : ℤ) := by
  rw [Zpoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp [numTilings]

lemma region_zero : region 0 = ∅ := by
  ext ⟨x, y⟩
  simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.notMem_empty,
    iff_false, not_and]
  intro _ h1 h2
  simp only [abs_le] at h1 h2
  push_cast at h1 h2
  omega

lemma numTilings_zero : numTilings 0 = 1 := by
  have h : tilings 0 = {∅} := by
    ext T
    simp only [tilings, region_zero, Finset.empty_product, Finset.powerset_empty,
      Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      refine ⟨rfl, ?_, ?_⟩ <;> simp [region_zero]
  simp [numTilings, h]

/-- The number of tilings of the pillow of order `n ≥ 1` in terms of the triples containing 0. -/
lemma cube_eq_prod (n : ℕ) (hn : 1 ≤ n) :
    (numTilings n : ℝ) ^ 3
      = ∏ T ∈ (triples (n + 3)).filter (fun T => 0 ∈ T),
          (1 + Complex.normSq (Ssum (n + 3) T)) := by
  have hpf := congrArg (Polynomial.eval (1 : ℂ)) (product_formula n hn)
  simp only [eval_pow, eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, one_pow, mul_one,
    eval_map] at hpf
  have hZ : eval₂ (Int.castRingHom ℂ) 1 (Zpoly n) = (numTilings n : ℂ) := by
    have := congrArg (Int.castRingHom ℂ) (eval_one_Zpoly n)
    rw [← Polynomial.eval₂_at_one] at this
    simpa using this
  rw [hZ] at hpf
  have hall : (numTilings n : ℝ) ^ (n + 3)
      = ∏ T ∈ triples (n + 3), (1 + Complex.normSq (Ssum (n + 3) T)) := by
    have : ((numTilings n : ℝ) ^ (n + 3) : ℂ)
        = ((∏ T ∈ triples (n + 3), (1 + Complex.normSq (Ssum (n + 3) T)) : ℝ) : ℂ) := by
      push_cast
      rw [hpf]
      exact Finset.prod_congr rfl fun T _ => by rw [SS_eq_normSq]
    exact_mod_cast this
  have hcube := prod_cube (n + 3) (by omega)
  rw [← hall] at hcube
  have hpos : ∀ T ∈ (triples (n + 3)).filter (fun T => 0 ∈ T),
      (0 : ℝ) ≤ 1 + Complex.normSq (Ssum (n + 3) T) :=
    fun T _ => add_nonneg zero_le_one (Complex.normSq_nonneg _)
  have h0 : (0 : ℝ) ≤ ∏ T ∈ (triples (n + 3)).filter (fun T => 0 ∈ T),
      (1 + Complex.normSq (Ssum (n + 3) T)) := Finset.prod_nonneg hpos
  have hA0 : (0 : ℝ) ≤ (numTilings n : ℝ) ^ 3 := by positivity
  refine (pow_left_inj₀ hA0 h0 (by omega : n + 3 ≠ 0)).1 ?_
  rw [← hcube]; ring

/-- **Propp's conjecture** (Problem 13 in Propp's 1999 list; Conjecture 5.6 in Hanusa's paper):
the number of domino tilings of the Aztec pillow of order `n` is `small n` (OEIS A112835)
times a perfect square. -/
theorem propp (n : ℕ) : ∃ l : ℕ, (numTilings n : ℤ) = small n * (l : ℤ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, by simp [numTilings_zero, small]⟩
  classical
  have hN : 3 ≤ n + 3 := by omega
  obtain ⟨l, hl⟩ := nonsym_prod_sq (n + 3) hN
  have hsym := sym_prod (n + 3) hN
  have hsmall := small_eq_prod n
  have hcube := cube_eq_prod n hn
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    ((triples (n + 3)).filter (fun T => 0 ∈ T)) (IsSym (n + 3))
    (fun T => (1 + Complex.normSq (Ssum (n + 3) T) : ℝ))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have e1 : (n + 3 - 1) / 2 = (n + 2) / 2 := by omega
  have hsym' : ∏ T ∈ (triples (n + 3)).filter (fun T => 0 ∈ T ∧ IsSym (n + 3) T),
      (1 + Complex.normSq (Ssum (n + 3) T)) = (small n : ℝ) ^ 3 := by
    rw [← hsmall]
    convert hsym using 3
    · rw [e1]
    · push_cast; ring_nf
  have hl' : ∏ T ∈ (triples (n + 3)).filter (fun T => 0 ∈ T ∧ ¬ IsSym (n + 3) T),
      (1 + Complex.normSq (Ssum (n + 3) T)) = (l : ℝ) ^ 2 := by
    convert hl using 2
  rw [hsym', hl'] at hsplit
  have hmain : ((numTilings n : ℤ) : ℝ) ^ 3 = ((small n ^ 3 * (l : ℤ) ^ 2 : ℤ) : ℝ) := by
    push_cast
    rw [hsplit]
    exact_mod_cast hcube
  have hmainZ : (numTilings n : ℤ) ^ 3 = small n ^ 3 * (l : ℤ) ^ 2 := by exact_mod_cast hmain
  -- positivity
  have hApos : 0 < numTilings n := by
    rcases Nat.eq_zero_or_pos (numTilings n) with h | h
    · exfalso
      have hp : (0 : ℝ) < ∏ T ∈ (triples (n + 3)).filter (fun T => 0 ∈ T),
          (1 + Complex.normSq (Ssum (n + 3) T)) :=
        Finset.prod_pos fun T _ => by
          have := Complex.normSq_nonneg (Ssum (n + 3) T); linarith
      rw [← hcube, h] at hp
      simp at hp
    · exact h
  have hspos : 0 < small n := by
    have h1 : (0 : ℤ) < (numTilings n : ℤ) ^ 3 := by positivity
    rw [hmainZ] at h1
    by_contra hneg
    have hneg' : small n ≤ 0 := not_lt.mp hneg
    have h3 : small n ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hneg'
    have := mul_nonpos_of_nonpos_of_nonneg h3 (sq_nonneg (l : ℤ))
    omega
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hspos.le
  rw [hs] at hmainZ ⊢
  have hN' : numTilings n ^ 3 = s ^ 3 * l ^ 2 := by exact_mod_cast hmainZ
  obtain ⟨j, hj⟩ := nat_sq_of_cube_eq hApos hN'
  exact ⟨j, by exact_mod_cast hj⟩

end Pillow
