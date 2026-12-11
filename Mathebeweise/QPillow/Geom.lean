/-
Module G: geometry of the q-pillow (Section 2 of `pillow/q-Kissen-Beweis.md`).
-/
import Mathebeweise.QPillow.Common

open Polynomial

namespace QPillow

/-- Lemma 2.1. -/
theorem mem_region_iff (h n : ℕ) (hh : 1 ≤ h) (c : Cell) :
    c ∈ region h n ↔ |lvl c| ≤ n ∧ |mm h c| ≤ (n : ℤ) + h - 1 := by
  obtain ⟨x, y⟩ := c
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have e1 : (2 * (h : ℤ) - 1) * (y - 1) = 2 * ((h : ℤ) * y) - y - 2 * h + 1 := by ring
  have e2 : (2 * (h : ℤ) - 1) * y = 2 * ((h : ℤ) * y) - y := by ring
  have f1 : 1 ≤ y → (h : ℤ) + (y - 1) ≤ (h : ℤ) * y := by
    intro hy
    nlinarith [mul_nonneg (sub_nonneg.2 hh') (sub_nonneg.2 hy)]
  have f2 : y ≤ 0 → (h : ℤ) * y ≤ y := by
    intro hy
    nlinarith [mul_nonneg (sub_nonneg.2 hh') (neg_nonneg.2 hy)]
  simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, lvl, mm, abs_le, e1, e2]
  generalize (h : ℤ) * y = t at f1 f2 ⊢
  constructor
  · rintro ⟨_, H | H⟩ <;> omega
  · intro H
    omega

theorem rot_rot (c : Cell) : rot (rot c) = c := by
  ext <;> simp only [rot] <;> ring

/-! ### Symmetry under `rot`, for `h ≥ 1`

The four interface statements below (`rot_mem_region`, `rot_mem_P`, `rot_mem_Q`,
`rotF_mem_kerSub`) carry no hypothesis `1 ≤ h` and are FALSE for `h = 0`
(see the report); the versions with the hypothesis are proved here. -/

theorem lvl_rot (c : Cell) : lvl (rot c) = -lvl c := by
  simp only [lvl, rot]; ring

theorem mm_rot (h : ℕ) (c : Cell) : mm h (rot c) = -mm h c := by
  simp only [mm, rot]; ring

theorem rot_mem_region_of_pos (h n : ℕ) (hh : 1 ≤ h) (c : Cell) :
    rot c ∈ region h n ↔ c ∈ region h n := by
  rw [mem_region_iff h n hh, mem_region_iff h n hh, lvl_rot, mm_rot, abs_neg, abs_neg]

theorem rot_mem_P_of_pos (h n : ℕ) (hh : 1 ≤ h) (c : Cell) :
    rot c ∈ Pcells h n ↔ c ∈ Pcells h n := by
  simp only [Pcells, Finset.mem_filter, rot_mem_region_of_pos h n hh, lvl_rot]
  have : (-lvl c - n) % 2 = 0 ↔ (lvl c - n) % 2 = 0 := by omega
  rw [this]

theorem rot_mem_Q_of_pos (h n : ℕ) (hh : 1 ≤ h) (c : Cell) :
    rot c ∈ Qcells h n ↔ c ∈ Qcells h n := by
  simp only [Qcells, Finset.mem_filter, rot_mem_region_of_pos h n hh, lvl_rot]
  have : (-lvl c - n) % 2 = 1 ↔ (lvl c - n) % 2 = 1 := by omega
  rw [this]

theorem rotF_mem_kerSub_of_pos {A : Type*} [CommRing A] (h n : ℕ) (hh : 1 ≤ h) (μ : A)
    (φ : Cell → A) (hφ : φ ∈ kerSub h n μ) : rotF φ ∈ kerSub h n μ := by
  obtain ⟨h1, h2⟩ := hφ
  refine ⟨fun c hc => h1 _ (by rwa [rot_mem_P_of_pos h n hh]), fun q hq => ?_⟩
  have key : ∀ c, ext0 h n (rotF φ) c = ext0 h n φ (rot c) := by
    intro c
    simp only [ext0, rotF, rot_mem_region_of_pos h n hh]
  have e := h2 (rot q) ((rot_mem_Q_of_pos h n hh q).2 hq)
  have r1 : rot (q.1 + 1, q.2) = ((rot q).1 - 1, (rot q).2) :=
    Prod.ext (by simp only [rot]; ring) rfl
  have r2 : rot (q.1 - 1, q.2) = ((rot q).1 + 1, (rot q).2) :=
    Prod.ext (by simp only [rot]; ring) rfl
  have r3 : rot (q.1, q.2 + 1) = ((rot q).1, (rot q).2 - 1) :=
    Prod.ext rfl (by simp only [rot]; ring)
  have r4 : rot (q.1, q.2 - 1) = ((rot q).1, (rot q).2 + 1) :=
    Prod.ext rfl (by simp only [rot]; ring)
  rw [key, key, key, key, r1, r2, r3, r4]
  linear_combination e


theorem rot_mem_region (h n : ℕ) (hh : 1 ≤ h) (c : Cell) :
    rot c ∈ region h n ↔ c ∈ region h n :=
  rot_mem_region_of_pos h n hh c

theorem rot_mem_P (h n : ℕ) (hh : 1 ≤ h) (c : Cell) : rot c ∈ Pcells h n ↔ c ∈ Pcells h n :=
  rot_mem_P_of_pos h n hh c

theorem rot_mem_Q (h n : ℕ) (hh : 1 ≤ h) (c : Cell) : rot c ∈ Qcells h n ↔ c ∈ Qcells h n :=
  rot_mem_Q_of_pos h n hh c

theorem rotF_mem_kerSub {A : Type*} [CommRing A] (h n : ℕ) (hh : 1 ≤ h) (μ : A) (φ : Cell → A)
    (hφ : φ ∈ kerSub h n μ) : rotF φ ∈ kerSub h n μ :=
  rotF_mem_kerSub_of_pos h n hh μ φ hφ

theorem mem_Pup (h n : ℕ) (c : Cell) :
    c ∈ Pup h n ↔ (c ∈ region h n ∧ (lvl c - n) % 2 = 0) ∧ 1 ≤ c.2 := by
  rw [Pup, Finset.mem_filter, Pcells, Finset.mem_filter]

theorem mem_Qup (h n : ℕ) (c : Cell) :
    c ∈ Qup h n ↔ (c ∈ region h n ∧ (lvl c - n) % 2 = 1) ∧ 1 ≤ c.2 := by
  rw [Qup, Finset.mem_filter, Qcells, Finset.mem_filter]

theorem card_Pup_eq_Qup (h n : ℕ) (hh : 1 ≤ h) : (Pup h n).card = (Qup h n).card := by
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  symm
  refine Finset.card_nbij' (fun c => (c.1 + 1, c.2)) (fun c => (c.1 - 1, c.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hc
    have e2 : (2 * (h : ℤ) - 1) * y = 2 * ((h : ℤ) * y) - y := by ring
    have f1 : 1 ≤ y → (h : ℤ) + (y - 1) ≤ (h : ℤ) * y := by
      intro hy
      nlinarith [mul_nonneg (sub_nonneg.2 hh') (sub_nonneg.2 hy)]
    simp only [Finset.mem_coe, mem_Pup, mem_Qup, mem_region_iff h n hh, lvl, mm, abs_le, e2]
      at hc ⊢
    generalize (h : ℤ) * y = t at f1 hc ⊢
    omega
  · rintro ⟨x, y⟩ hc
    have e2 : (2 * (h : ℤ) - 1) * y = 2 * ((h : ℤ) * y) - y := by ring
    have f1 : 1 ≤ y → (h : ℤ) + (y - 1) ≤ (h : ℤ) * y := by
      intro hy
      nlinarith [mul_nonneg (sub_nonneg.2 hh') (sub_nonneg.2 hy)]
    simp only [Finset.mem_coe, mem_Pup, mem_Qup, mem_region_iff h n hh, lvl, mm, abs_le, e2]
      at hc ⊢
    generalize (h : ℤ) * y = t at f1 hc ⊢
    omega
  · rintro ⟨x, y⟩ _
    simp
  · rintro ⟨x, y⟩ _
    simp

theorem enum_equivFin (S : Finset Cell) (m : ℕ) (e : S ≃ Fin m) :
    Enum S (fun i => ((e.symm i : S) : Cell)) := by
  refine ⟨Subtype.val_injective.comp e.symm.injective, fun x => ⟨fun hx => ⟨e ⟨x, hx⟩, by simp⟩, ?_⟩⟩
  rintro ⟨i, rfl⟩
  exact (e.symm i).2

/-- Enumerations of the upper halves by a common index type. -/
theorem exists_enum_up (h n : ℕ) (hh : 1 ≤ h) :
    ∃ (m : ℕ) (q p : Fin m → Cell), Enum (Qup h n) q ∧ Enum (Pup h n) p :=
  ⟨(Qup h n).card, _, _, enum_equivFin _ _ (Qup h n).equivFin,
    enum_equivFin _ _ ((Pup h n).equivFinOfCardEq (card_Pup_eq_Qup h n hh))⟩

end QPillow
