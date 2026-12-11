/-
Module B: linear independence of kernel vectors with distinct Θ (Section 5 of Beweis.md).
-/
import Mathebeweise.Pillow.Common

namespace Pillow

private lemma mem_region_iff (n : ℕ) (x y : ℤ) :
    (x, y) ∈ region n ↔
      -(n : ℤ) ≤ x + y ∧ x + y ≤ n ∧ -((n : ℤ) + 1) ≤ x - 3 * y + 2 ∧ x - 3 * y + 2 ≤ n + 1 := by
  simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

private lemma mem_Pcells_iff (n : ℕ) (x y : ℤ) :
    (x, y) ∈ Pcells n ↔
      (-(n : ℤ) ≤ x + y ∧ x + y ≤ n ∧ -((n : ℤ) + 1) ≤ x - 3 * y + 2 ∧ x - 3 * y + 2 ≤ n + 1) ∧
        (x + y - n) % 2 = 0 := by
  rw [Pcells, Finset.mem_filter, mem_region_iff]; rfl

private lemma mem_Qcells_iff (n : ℕ) (x y : ℤ) :
    (x, y) ∈ Qcells n ↔
      (-(n : ℤ) ≤ x + y ∧ x + y ≤ n ∧ -((n : ℤ) + 1) ≤ x - 3 * y + 2 ∧ x - 3 * y + 2 ≤ n + 1) ∧
        (x + y - n) % 2 = 1 := by
  rw [Qcells, Finset.mem_filter, mem_region_iff]; rfl

private lemma ext0_sum (n : ℕ) {ι : Type} [Fintype ι] (b : ι → ℂ) (φ : ι → Cell → ℂ) (c : Cell) :
    ext0 n (fun c => ∑ i, b i * φ i c) c = ∑ i, b i * ext0 n (φ i) c := by
  unfold ext0
  split_ifs <;> simp

/-- Linear combinations of kernel functions are kernel functions. -/
private lemma isKer_sum (n : ℕ) (μ : ℂ) {ι : Type} [Fintype ι] (b : ι → ℂ) (φ : ι → Cell → ℂ)
    (hker : ∀ i, IsKer n μ (φ i)) : IsKer n μ (fun c => ∑ i, b i * φ i c) := by
  intro q hq
  simp only [ext0_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  linear_combination b i * hker i q hq

/-- Lemma 5.1 of `Beweis.md`. -/
private lemma vanish_step (n : ℕ) (μ : ℂ) (ψ : Cell → ℂ) (hk : IsKer n μ ψ) (s₀ : ℤ)
    (hs : -(n : ℤ) ≤ s₀) (h0 : ∀ c ∈ Pcells n, lvl c ≤ s₀ → ψ c = 0) :
    ∀ c ∈ Pcells n, lvl c ≤ s₀ + 2 → ψ c = 0 := by
  suffices H : ∀ k : ℕ, ∀ c ∈ Pcells n, lvl c ≤ s₀ + 2 → mm c + (n + 1) < (k : ℤ) → ψ c = 0 by
    intro c hc hl
    exact H (mm c + (n + 2)).toNat c hc hl (by omega)
  intro k
  induction k with
  | zero =>
    rintro ⟨x, y⟩ hc hl hm
    rw [mem_Pcells_iff] at hc
    simp only [mm] at hm
    omega
  | succ k ih =>
    rintro ⟨x, y⟩ hc hl hm
    by_cases hlow : lvl (x, y) ≤ s₀
    · exact h0 _ hc hlow
    have hc' := (mem_Pcells_iff n x y).1 hc
    simp only [lvl, mm] at hl hm hlow
    have hq : (x - 1, y) ∈ Qcells n := by
      rw [mem_Qcells_iff]; omega
    have key : ext0 n ψ (x, y) + ext0 n ψ (x - 2, y)
        + μ * (ext0 n ψ (x - 1, y + 1) + ext0 n ψ (x - 1, y - 1)) = 0 := by
      have := hk (x - 1, y) hq
      dsimp only at this
      rw [show x - 1 + 1 = x by ring, show x - 1 - 1 = x - 2 by ring] at this
      exact this
    have e1 : ext0 n ψ (x, y) = ψ (x, y) := by
      have h : (x, y) ∈ region n := by
        rw [mem_region_iff]; omega
      simp [ext0, h]
    have e2 : ext0 n ψ (x - 2, y) = 0 := by
      unfold ext0
      split_ifs with h
      · rw [mem_region_iff] at h
        refine h0 _ ?_ ?_
        · rw [mem_Pcells_iff]; omega
        · simp only [lvl]; omega
      · rfl
    have e3 : ext0 n ψ (x - 1, y - 1) = 0 := by
      unfold ext0
      split_ifs with h
      · rw [mem_region_iff] at h
        refine h0 _ ?_ ?_
        · rw [mem_Pcells_iff]; omega
        · simp only [lvl]; omega
      · rfl
    have e4 : ext0 n ψ (x - 1, y + 1) = 0 := by
      unfold ext0
      split_ifs with h
      · rw [mem_region_iff] at h
        refine ih _ ?_ ?_ ?_
        · rw [mem_Pcells_iff]; omega
        · simp only [lvl]; omega
        · simp only [mm]; omega
      · rfl
    rw [e1, e2, e3, e4] at key
    simpa using key

theorem ker_indep (n : ℕ) (μ : ℂ) {ι : Type} [Fintype ι] (hn : 2 ≤ n ∨ Subsingleton ι)
    (φ : ι → Cell → ℂ) (θ : ι → ℂ) (hθ : Function.Injective θ)
    (hker : ∀ i, IsKer n μ (φ i))
    (hshift : ∀ i, ∀ c ∈ Pcells n, (c.1 + 3, c.2 + 1) ∈ Pcells n →
      φ i (c.1 + 3, c.2 + 1) = θ i * φ i c)
    (hne : ∀ i, ∃ c ∈ Pcells n, φ i c ≠ 0)
    (a : ι → ℂ) (ha : ∀ c ∈ Pcells n, ∑ i, a i * φ i c = 0) : ∀ i, a i = 0 := by
  rcases hn with hn | hsub
  · -- all "moments" vanish on the P-cells
    have hall : ∀ k : ℕ, ∀ c ∈ Pcells n, ∑ i, a i * θ i ^ k * φ i c = 0 := by
      intro k
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        have hψ : IsKer n μ (fun c => ∑ i, a i * θ i ^ (k + 1) * φ i c) :=
          isKer_sum n μ (fun i => a i * θ i ^ (k + 1)) φ hker
        have hlow : ∀ c ∈ Pcells n, lvl c ≤ (n : ℤ) - 4 →
            (fun c => ∑ i, a i * θ i ^ (k + 1) * φ i c) c = 0 := by
          rintro ⟨x, y⟩ hc hl
          have hc' := (mem_Pcells_iff n x y).1 hc
          simp only [lvl] at hl
          have hc2 : (x + 3, y + 1) ∈ Pcells n := by
            rw [mem_Pcells_iff]; omega
          have := ih _ hc2
          rw [← this]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hshift i (x, y) hc hc2]
          ring
        have h1 := vanish_step n μ _ hψ ((n : ℤ) - 4) (by omega) hlow
        have h2 := vanish_step n μ _ hψ ((n : ℤ) - 4 + 2) (by omega) h1
        rintro ⟨x, y⟩ hc
        have hc' := (mem_Pcells_iff n x y).1 hc
        exact h2 _ hc (by simp only [lvl]; omega)
    -- Vandermonde
    have hzero : ∀ c ∈ Pcells n, ∀ i, a i * φ i c = 0 := by
      intro c hc i
      let e := Fintype.equivFin ι
      have hv : (fun j : Fin (Fintype.card ι) => a (e.symm j) * φ (e.symm j) c) = 0 := by
        refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
          (f := fun j => θ (e.symm j)) (hθ.comp e.symm.injective) fun k => ?_
        have := hall (k : ℕ) c hc
        rw [← Equiv.sum_comp e.symm] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have := congr_fun hv (e i)
      simpa using this
    intro i
    obtain ⟨c, hc, hne'⟩ := hne i
    exact (mul_eq_zero.1 (hzero c hc i)).resolve_right hne'
  · intro i
    obtain ⟨c, hc, hne'⟩ := hne i
    have := ha c hc
    rw [Fintype.sum_subsingleton _ i] at this
    exact (mul_eq_zero.1 this).resolve_right hne'

end Pillow

