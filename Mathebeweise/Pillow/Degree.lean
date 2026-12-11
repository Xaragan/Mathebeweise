/-
Module D: at most 2⌊(n+1)(n+2)/6⌋ vertical dominoes (Lemma 6.1 of Beweis.md).

Organisation (a dual certificate for the cut argument of Lemma 6.1):
* `wgt n c = 1 - 2 κ(c) |x|` with `κ = +1` on P-cells, `-1` on Q-cells. A vertical domino has weight
  sum `2`, a horizontal one `0` or `4`. Hence `2 * vcount T ≤ ∑ c ∈ region n, wgt n c`.
* Pairing the cells of each row (`partner`) shows `∑ wgt = 4 * #S`, where `S` (`special`) consists of
  the Q-cells with `y ≥ 1`, `x < 0` and the P-cells with `y ≤ 0`, `x ≥ 0`.
* `S` injects into the triangle `{(j, t) : t + 3j < n}`, which has `∑_j (n - 3j) ≤ (n+1)(n+2)/6` points.
-/
import Mathebeweise.Pillow.Common

namespace Pillow

private theorem mem_region_iff (n : ℕ) (c : Cell) : c ∈ region n ↔
    -(n : ℤ) ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ n ∧ -(n + 1 : ℤ) ≤ c.1 - 3 * c.2 + 2 ∧
      c.1 - 3 * c.2 + 2 ≤ n + 1 := by
  simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

/-- The weight `1 - 2 κ(c) |x|`. -/
private def wgt (n : ℕ) (c : Cell) : ℤ :=
  if (c.1 + c.2 - n) % 2 = 0 then (if 0 ≤ c.1 then 1 - 2 * c.1 else 1 + 2 * c.1)
  else (if 0 ≤ c.1 then 1 + 2 * c.1 else 1 - 2 * c.1)

/-- The special cells. -/
private def IsSpecial (n : ℕ) (c : Cell) : Prop :=
  (0 < c.2 ∧ (c.1 + c.2 - n) % 2 = 1 ∧ c.1 < 0) ∨ (c.2 ≤ 0 ∧ (c.1 + c.2 - n) % 2 = 0 ∧ 0 ≤ c.1)

private instance (n : ℕ) (c : Cell) : Decidable (IsSpecial n c) := by
  unfold IsSpecial; infer_instance

private def vv (n : ℕ) (c : Cell) : ℤ := if IsSpecial n c then 4 else 0

/-- The horizontal partner of a cell in its row. -/
private def partner (n : ℕ) (c : Cell) : Cell :=
  if 0 < c.2 then
    (if (c.1 + c.2 - n) % 2 = 0 then (c.1 - 1, c.2) else (c.1 + 1, c.2))
  else
    (if (c.1 + c.2 - n) % 2 = 0 then (c.1 + 1, c.2) else (c.1 - 1, c.2))

private theorem domino_wgt (n : ℕ) (d : Domino) :
    (if d.2 = true then (2 : ℤ) else 0) ≤ ∑ c ∈ d.cells, wgt n c := by
  obtain ⟨⟨x, y⟩, b⟩ := d
  cases b
  · have hne : ((x, y) : Cell) ≠ (x + 1, y) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    simp only [Domino.cells, Bool.false_eq_true, ite_false]
    rw [Finset.sum_pair hne]
    simp only [wgt]
    split_ifs <;> omega
  · have hne : ((x, y) : Cell) ≠ (x, y + 1) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    simp only [Domino.cells, ite_true]
    rw [Finset.sum_pair hne]
    simp only [wgt]
    split_ifs <;> omega

private theorem two_vcount_le (n : ℕ) (T : Finset Domino) (hT : IsTiling n T) :
    2 * (vcount T : ℤ) ≤ ∑ c ∈ region n, wgt n c := by
  obtain ⟨h1, h2⟩ := hT
  have e1 : ∑ c ∈ region n, wgt n c
      = ∑ c ∈ region n, ∑ d ∈ T, if c ∈ d.cells then wgt n c else 0 := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [← Finset.sum_filter, Finset.sum_const, h2 c hc, one_smul]
  have e2 : ∀ d ∈ T, (∑ c ∈ region n, if c ∈ d.cells then wgt n c else 0)
      = ∑ c ∈ d.cells, wgt n c := by
    intro d hd
    rw [← Finset.sum_filter]
    congr 1
    ext c
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨h1 d hd h, h⟩⟩
  rw [e1, Finset.sum_comm, Finset.sum_congr rfl e2]
  have e3 : 2 * (vcount T : ℤ) = ∑ d ∈ T, if d.2 = true then (2 : ℤ) else 0 := by
    simp only [vcount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  rw [e3]
  exact Finset.sum_le_sum fun d _ => domino_wgt n d

private theorem sum_wgt_sub_vv (n : ℕ) : ∑ c ∈ region n, (wgt n c - vv n c) = 0 := by
  refine Finset.sum_involution (fun c _ => partner n c) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hc
    rw [mem_region_iff] at hc
    simp only [partner, wgt, vv, IsSpecial] at hc ⊢
    split_ifs <;> omega
  · rintro ⟨x, y⟩ _ _ h
    simp only [partner] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
  · rintro ⟨x, y⟩ hc
    rw [mem_region_iff] at hc ⊢
    simp only [partner] at hc ⊢
    split_ifs <;> dsimp only <;> omega
  · rintro ⟨x, y⟩ _
    simp only [partner]
    split_ifs <;> (try dsimp only at *) <;>
      first
        | omega
        | (refine Prod.ext ?_ ?_ <;> dsimp only <;> omega)

/-- The triangle `{(j, t) : t + 3 j < n}`. -/
private def tri (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range n).sigma fun j => Finset.range (n - 3 * j)

private def triSum (n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (n - 3 * j)

private theorem card_tri (n : ℕ) : (tri n).card = triSum n := by
  simp [tri, triSum, Finset.card_sigma]

private theorem triSum_add_three (n : ℕ) : triSum (n + 3) = triSum n + (n + 3) := by
  unfold triSum
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ]
  have h : ∀ j ∈ Finset.range n, n + 3 - 3 * (j + 1) = n - 3 * j := fun j _ => by omega
  rw [Finset.sum_congr rfl h]
  omega

private theorem triSum_le : ∀ n : ℕ, triSum n * 6 ≤ (n + 1) * (n + 2)
  | 0 => by simp [triSum]
  | 1 => by simp [triSum]
  | 2 => by simp [triSum, Finset.sum_range_succ]
  | n + 3 => by
    have := triSum_le n
    rw [triSum_add_three]
    nlinarith

private theorem card_special_le (n : ℕ) :
    ((region n).filter (IsSpecial n)).card ≤ (tri n).card := by
  refine Finset.card_le_card_of_injOn
    (fun c => if 0 < c.2 then ⟨(c.2 - 1).toNat, (c.1 + n - 3 * (c.2 - 1)).toNat⟩
      else ⟨(-c.2).toNat, (n + 3 * c.2 - 1 - c.1).toNat⟩) ?_ ?_
  · rintro ⟨x, y⟩ hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_region_iff, IsSpecial] at hc
    simp only [tri, Finset.coe_sigma, Finset.coe_range]
    split_ifs <;> simp only [Set.mem_sigma_iff, Set.mem_Iio] <;> omega
  · rintro ⟨x, y⟩ hc ⟨x', y'⟩ hc' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_region_iff, IsSpecial] at hc hc'
    simp only [Prod.mk.injEq]
    dsimp only at h
    split_ifs at h <;> simp only [Sigma.mk.injEq, heq_eq_eq] at h <;> omega

theorem vcount_le (n : ℕ) (T : Finset Domino) (hT : T ∈ tilings n) :
    vcount T ≤ 2 * ((n + 1) * (n + 2) / 6) := by
  have hT' : IsTiling n T := (Finset.mem_filter.mp hT).2
  have h1 := two_vcount_le n T hT'
  have h2 : ∑ c ∈ region n, wgt n c = ∑ c ∈ region n, vv n c := by
    have := sum_wgt_sub_vv n
    rw [Finset.sum_sub_distrib] at this
    omega
  have h3 : ∑ c ∈ region n, vv n c = 4 * (((region n).filter (IsSpecial n)).card : ℤ) := by
    simp only [vv]
    rw [← Finset.sum_filter, Finset.sum_const]
    simp [mul_comm]
  have h4 := card_special_le n
  rw [card_tri] at h4
  have h5 := triSum_le n
  have h6 : triSum n ≤ (n + 1) * (n + 2) / 6 := (Nat.le_div_iff_mul_le (by norm_num)).mpr h5
  have h7 : (vcount T : ℤ) ≤ 2 * (((region n).filter (IsSpecial n)).card : ℤ) := by omega
  have h8 : vcount T ≤ 2 * ((region n).filter (IsSpecial n)).card := by exact_mod_cast h7
  omega

end Pillow

