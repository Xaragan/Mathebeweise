import Mathebeweise.A403080.Core.Param

/-!
# Kern, Teil 5: Anzahl der Parameter (Blaupause §5 Ende und §6)
-/

namespace A403080.Core

open Finset

/-- Explizite Bijektion `Band h ≃ Fin h × Fin (h+1)`. -/
def bandEquiv (h : ℕ) : Band h ≃ Fin h × Fin (h + 1) where
  toFun b :=
    if b.1 then (b.2.1.1, ⟨b.2.1.2.val + 1, by omega⟩)
    else (b.2.1.2, ⟨b.2.1.1.val, by omega⟩)
  invFun q :=
    if hq : q.1.val < q.2.val then
      (true, ⟨(q.1, ⟨q.2.val - 1, by omega⟩), by simp only; omega⟩)
    else
      (false, ⟨(⟨q.2.val, by omega⟩, q.1), by simp only; omega⟩)
  left_inv := by
    rintro ⟨b, ⟨⟨x, y⟩, hxy⟩⟩
    simp only at hxy
    cases b
    · have : ¬ (y.val < x.val) := by omega
      simp [this]
    · have : x.val < y.val + 1 := by omega
      simp [this]
  right_inv := by
    rintro ⟨a, c⟩
    by_cases hq : a.val < c.val
    · simp only [hq, dite_true, ite_true]
      ext
      · rfl
      · simp only; omega
    · simp [hq]

/-- Blaupause §5: ein Band der halben Länge `h` hat `h(h+1)` Parameter. -/
theorem card_band (h : ℕ) : Fintype.card (Band h) = h * (h + 1) := by
  rw [Fintype.card_congr (bandEquiv h)]
  simp

private theorem prod_odd_even (m : ℕ) :
    ∏ t ∈ range m, ((2 * t + 1) * (2 * t + 1 + 1)) = (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ]
    ring

/-- Blaupause §6: das Produkt über alle Bänder ist `n!²` bzw. `(n-1)!(n+1)!`. -/
theorem prod_hlen (n : ℕ) :
    ∏ t ∈ range n, (hlen n t * (hlen n t + 1)) = target n := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := he
    rw [target, ite_eq_left ⟨m, rfl⟩, prod_range_add]
    have h1 : ∏ t ∈ range m, (hlen (m + m) t * (hlen (m + m) t + 1))
        = (2 * m).factorial := by
      rw [← prod_odd_even m]
      refine prod_congr rfl fun t ht => ?_
      have ht' := mem_range.mp ht
      have : hlen (m + m) t = 2 * t + 1 := by simp only [hlen]; omega
      rw [this]
    have h2 : ∏ x ∈ range m, (hlen (m + m) (m + x) * (hlen (m + m) (m + x) + 1))
        = (2 * m).factorial := by
      rw [← prod_odd_even m,
        ← prod_range_reflect (fun t => (2 * t + 1) * (2 * t + 1 + 1)) m]
      refine prod_congr rfl fun t ht => ?_
      have ht' := mem_range.mp ht
      have : hlen (m + m) (m + t) = 2 * (m - 1 - t) + 1 := by simp only [hlen]; omega
      rw [this]
    rw [h1, h2, show m + m = 2 * m by omega, sq]
  · obtain ⟨m, rfl⟩ := ho
    rw [target, ite_eq_right (by simp), show 2 * m + 1 = m + (m + 1) by omega, prod_range_add]
    have h1 : ∏ t ∈ range m, (hlen (m + (m + 1)) t * (hlen (m + (m + 1)) t + 1))
        = (2 * m).factorial := by
      rw [← prod_odd_even m]
      refine prod_congr rfl fun t ht => ?_
      have ht' := mem_range.mp ht
      have : hlen (m + (m + 1)) t = 2 * t + 1 := by simp only [hlen]; omega
      rw [this]
    have h2 : ∏ x ∈ range (m + 1),
        (hlen (m + (m + 1)) (m + x) * (hlen (m + (m + 1)) (m + x) + 1))
        = (2 * (m + 1)).factorial := by
      rw [← prod_odd_even (m + 1),
        ← prod_range_reflect (fun t => (2 * t + 1) * (2 * t + 1 + 1)) (m + 1)]
      refine prod_congr rfl fun t ht => ?_
      have ht' := mem_range.mp ht
      have : hlen (m + (m + 1)) (m + t) = 2 * (m + 1 - 1 - t) + 1 := by
        simp only [hlen]; omega
      rw [this]
    rw [h1, h2, show m + (m + 1) - 1 = 2 * m by omega,
      show m + (m + 1) + 1 = 2 * (m + 1) by omega]

/-- Blaupause §6: Anzahl der Parameter. -/
theorem card_param (n : ℕ) : Fintype.card (Param n) = target n := by
  rw [Fintype.card_pi]
  simp only [card_band]
  rw [← prod_hlen n]
  exact Fin.prod_univ_eq_prod_range (fun t => hlen n t * (hlen n t + 1)) n

end A403080.Core
