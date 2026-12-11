/-
Module S2: the hidden shift on the kernel (Section 4 of `pillow/q-Kissen-Beweis.md`).
-/
import Mathebeweise.QPillow.Strip

open Polynomial

namespace QPillow

variable {A : Type*} [CommRing A]

namespace Shift

/-! ### The shift and the rotation on cells -/

/-- The shift `(x + q, y + 1)`. -/
def sh (h : ℕ) (c : Cell) : Cell := (c.1 + (2 * (h : ℤ) - 1), c.2 + 1)

theorem lvl_sh (h : ℕ) (c : Cell) : lvl (sh h c) = lvl c + 2 * h := by
  simp only [lvl, sh]; ring

theorem mm_sh (h : ℕ) (c : Cell) : mm h (sh h c) = mm h c := by
  simp only [mm, sh]; ring

theorem inStrip_sh (h n : ℕ) (c : Cell) : inStrip h n (sh h c) ↔ inStrip h n c := by
  simp only [inStrip, mm_sh]

theorem inStrip_rot (h n : ℕ) (c : Cell) : inStrip h n (rot c) ↔ inStrip h n c := by
  simp only [inStrip, mm_rot, abs_neg]

theorem extS_rotF (h n : ℕ) (ψ : Cell → A) (c : Cell) :
    extS h n (rotF ψ) c = extS h n ψ (rot c) := by
  simp only [extS, rotF, inStrip_rot]

theorem extS_sh (h n : ℕ) (ψ : Cell → A) (c : Cell) :
    extS h n (fun c => ψ (sh h c)) c = extS h n ψ (sh h c) := by
  simp only [extS, inStrip_sh]

theorem eqnAt_rotF (h n : ℕ) (μ : A) (ψ : Cell → A) (q : Cell) :
    eqnAt h n μ (rotF ψ) q ↔ eqnAt h n μ ψ (rot q) := by
  have r1 : rot (q.1 + 1, q.2) = ((rot q).1 - 1, (rot q).2) :=
    Prod.ext (by simp only [rot]; ring) rfl
  have r2 : rot (q.1 - 1, q.2) = ((rot q).1 + 1, (rot q).2) :=
    Prod.ext (by simp only [rot]; ring) rfl
  have r3 : rot (q.1, q.2 + 1) = ((rot q).1, (rot q).2 - 1) :=
    Prod.ext rfl (by simp only [rot]; ring)
  have r4 : rot (q.1, q.2 - 1) = ((rot q).1, (rot q).2 + 1) :=
    Prod.ext rfl (by simp only [rot]; ring)
  unfold eqnAt
  rw [extS_rotF, extS_rotF, extS_rotF, extS_rotF, r1, r2, r3, r4]
  constructor <;> intro e <;> linear_combination e

theorem eqnAt_sh (h n : ℕ) (μ : A) (ψ : Cell → A) (q : Cell) :
    eqnAt h n μ (fun c => ψ (sh h c)) q ↔ eqnAt h n μ ψ (sh h q) := by
  have s1 : sh h (q.1 + 1, q.2) = ((sh h q).1 + 1, (sh h q).2) :=
    Prod.ext (by simp only [sh]; ring) rfl
  have s2 : sh h (q.1 - 1, q.2) = ((sh h q).1 - 1, (sh h q).2) :=
    Prod.ext (by simp only [sh]; ring) rfl
  have s3 : sh h (q.1, q.2 + 1) = ((sh h q).1, (sh h q).2 + 1) :=
    Prod.ext rfl rfl
  have s4 : sh h (q.1, q.2 - 1) = ((sh h q).1, (sh h q).2 - 1) :=
    Prod.ext rfl (by simp only [sh]; ring)
  unfold eqnAt
  rw [extS_sh, extS_sh, extS_sh, extS_sh, s1, s2, s3, s4]

/-! ### Linearity of the equations -/

theorem eqnAt_sub (h n : ℕ) (μ : A) (ψ1 ψ2 : Cell → A) (q : Cell)
    (e1 : eqnAt h n μ ψ1 q) (e2 : eqnAt h n μ ψ2 q) : eqnAt h n μ (ψ1 - ψ2) q := by
  have k : ∀ c, extS h n (ψ1 - ψ2) c = extS h n ψ1 c - extS h n ψ2 c := by
    intro c; simp only [extS, Pi.sub_apply]; split_ifs <;> simp
  unfold eqnAt at *
  rw [k, k, k, k]; linear_combination e1 - e2

theorem eqnAt_add (h n : ℕ) (μ : A) (ψ1 ψ2 : Cell → A) (q : Cell)
    (e1 : eqnAt h n μ ψ1 q) (e2 : eqnAt h n μ ψ2 q) : eqnAt h n μ (ψ1 + ψ2) q := by
  have k : ∀ c, extS h n (ψ1 + ψ2) c = extS h n ψ1 c + extS h n ψ2 c := by
    intro c; simp only [extS, Pi.add_apply]; split_ifs <;> simp
  unfold eqnAt at *
  rw [k, k, k, k]; linear_combination e1 + e2

theorem eqnAt_smul (h n : ℕ) (μ : A) (a : A) (ψ : Cell → A) (q : Cell)
    (e : eqnAt h n μ ψ q) : eqnAt h n μ (a • ψ) q := by
  have k : ∀ c, extS h n (a • ψ) c = a * extS h n ψ c := by
    intro c; simp only [extS, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  unfold eqnAt at *
  rw [k, k, k, k]; linear_combination a * e

/-! ### The forward half strip -/

/-- P-parity cells of the strip with level `≥ -n`. -/
def FH (h n : ℕ) (c : Cell) : Prop := (lvl c - n) % 2 = 0 ∧ inStrip h n c ∧ -(n : ℤ) ≤ lvl c

theorem FH_of_P (h n : ℕ) (hh : 1 ≤ h) {c : Cell} (hc : c ∈ Pcells h n) : FH h n c := by
  simp only [Pcells, Finset.mem_filter, mem_region_iff h n hh] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact ⟨h3, h2, (abs_le.1 h1).1⟩

theorem P_lvl_le (h n : ℕ) (hh : 1 ≤ h) {c : Cell} (hc : c ∈ Pcells h n) : lvl c ≤ n := by
  simp only [Pcells, Finset.mem_filter, mem_region_iff h n hh] at hc
  exact (abs_le.1 hc.1.1).2

theorem P_of_FH (h n : ℕ) (hh : 1 ≤ h) {c : Cell} (hc : FH h n c) (hle : lvl c ≤ n) :
    c ∈ Pcells h n := by
  simp only [Pcells, Finset.mem_filter, mem_region_iff h n hh]
  exact ⟨⟨abs_le.2 ⟨hc.2.2, hle⟩, hc.2.1⟩, hc.1⟩

theorem FH_sh (h n : ℕ) {c : Cell} (hc : FH h n c) : FH h n (sh h c) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨by rw [lvl_sh]; omega, (inStrip_sh h n c).2 h2, by rw [lvl_sh]; omega⟩

theorem fwd_eq (h n : ℕ) (hh : 1 ≤ h) (μ : A) (ψ1 ψ2 : Cell → A)
    (h1 : IsFwd h n μ ψ1) (h2 : IsFwd h n μ ψ2) (he : ∀ c ∈ Pcells h n, ψ1 c = ψ2 c) :
    ∀ c, FH h n c → ψ1 c = ψ2 c := by
  rintro c ⟨a, b, d⟩
  have := fwd_unique h n hh μ (ψ1 - ψ2)
    (fun q a b c => eqnAt_sub h n μ ψ1 ψ2 q (h1 q a b c) (h2 q a b c))
    (fun c hc => by simp [he c hc]) c a b d
  simpa [sub_eq_zero] using this

/-- One layer backward: `step_zero` transported by `rot`. -/
theorem step_zero_back (h n : ℕ) (hh : 1 ≤ h) (μ : A) (ψ : Cell → A) (s : ℤ)
    (hs : (s - n) % 2 = 1)
    (heq : ∀ q : Cell, lvl q = s → inStrip h n q → eqnAt h n μ ψ q)
    (h0 : ∀ c : Cell, lvl c = s + 1 → inStrip h n c → ψ c = 0) :
    ∀ c : Cell, lvl c = s - 1 → inStrip h n c → ψ c = 0 := by
  intro c hc hci
  have := step_zero h n hh μ (rotF ψ) (-s) (by omega)
    (fun q hq hqi => (eqnAt_rotF h n μ ψ q).2
      (heq (rot q) (by rw [lvl_rot]; omega) ((inStrip_rot h n q).2 hqi)))
    (fun c hc hci => h0 (rot c) (by rw [lvl_rot]; omega) ((inStrip_rot h n c).2 hci))
    (rot c) (by rw [lvl_rot]; omega) ((inStrip_rot h n c).2 hci)
  simpa [rotF, rot_rot] using this

/-- Backward uniqueness on the levels `-n - 2h ≤ s ≤ n`. -/
theorem back_zero (h n : ℕ) (hh : 1 ≤ h) (μ : A) (δ : Cell → A)
    (hδeq : ∀ q : Cell, (lvl q - n) % 2 = 1 → inStrip h n q → -(n : ℤ) - 2 * h < lvl q →
      lvl q < n → eqnAt h n μ δ q)
    (hδP : ∀ c ∈ Pcells h n, δ c = 0) :
    ∀ c : Cell, (lvl c - n) % 2 = 0 → inStrip h n c → -(n : ℤ) - 2 * h ≤ lvl c → lvl c ≤ n →
      δ c = 0 := by
  have ind : ∀ k : ℕ, k ≤ h → ∀ c : Cell, lvl c = -(n : ℤ) - 2 * k → inStrip h n c → δ c = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ c hc hci
      exact hδP c (P_of_FH h n hh ⟨by rw [hc]; omega, hci, by rw [hc]; omega⟩ (by rw [hc]; omega))
    | succ k ih =>
      intro hk c hc hci
      refine step_zero_back h n hh μ δ (-(n : ℤ) - 2 * k - 1) (by omega) ?_ ?_ c
        (by rw [hc]; push_cast; ring) hci
      · intro q hq hqi
        exact hδeq q (by rw [hq]; omega) hqi (by rw [hq]; omega) (by rw [hq]; omega)
      · intro c' hc' hci'
        exact ih (by omega) c' (by rw [hc']; ring) hci'
  intro c hp hci hl hu
  by_cases hge : -(n : ℤ) ≤ lvl c
  · exact hδP c (P_of_FH h n hh ⟨hp, hci, hge⟩ hu)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, lvl c = -(n : ℤ) - 2 * k :=
      ⟨((-(n : ℤ) - lvl c) / 2).toNat, by omega⟩
    exact ind k (by omega) c hk hci

/-! ### The forward extension -/

/-- A chosen forward extension of a kernel function. -/
noncomputable def fwdExt (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    Cell → A :=
  Classical.choose (fwd_exists h n hh hn μ φ.1 φ.2)

theorem fwdExt_fwd (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    IsFwd h n μ (fwdExt h n hh hn μ φ) :=
  (Classical.choose_spec (fwd_exists h n hh hn μ φ.1 φ.2)).1

theorem fwdExt_P (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    ∀ c ∈ Pcells h n, fwdExt h n hh hn μ φ c = φ.1 c :=
  (Classical.choose_spec (fwd_exists h n hh hn μ φ.1 φ.2)).2

theorem fwdExt_unique (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ)
    (ψ : Cell → A) (hψ : IsFwd h n μ ψ) (he : ∀ c ∈ Pcells h n, ψ c = φ.1 c) :
    ∀ c, FH h n c → fwdExt h n hh hn μ φ c = ψ c :=
  fwd_eq h n hh μ _ _ (fwdExt_fwd h n hh hn μ φ) hψ
    (fun c hc => by rw [fwdExt_P h n hh hn μ φ c hc, he c hc])

theorem fwdExt_add (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ1 φ2 : kerSub h n μ)
    {c : Cell} (hc : FH h n c) :
    fwdExt h n hh hn μ (φ1 + φ2) c = fwdExt h n hh hn μ φ1 c + fwdExt h n hh hn μ φ2 c :=
  fwdExt_unique h n hh hn μ (φ1 + φ2) (fwdExt h n hh hn μ φ1 + fwdExt h n hh hn μ φ2)
    (fun q a b c => eqnAt_add h n μ _ _ q (fwdExt_fwd h n hh hn μ φ1 q a b c)
      (fwdExt_fwd h n hh hn μ φ2 q a b c))
    (fun c hc => by
      simp only [Pi.add_apply, fwdExt_P h n hh hn μ _ c hc, Submodule.coe_add]) c hc

theorem fwdExt_smul (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (a : A) (φ : kerSub h n μ)
    {c : Cell} (hc : FH h n c) :
    fwdExt h n hh hn μ (a • φ) c = a * fwdExt h n hh hn μ φ c :=
  fwdExt_unique h n hh hn μ (a • φ) (a • fwdExt h n hh hn μ φ)
    (fun q b c d => eqnAt_smul h n μ a _ q (fwdExt_fwd h n hh hn μ φ q b c d))
    (fun c hc => by
      simp only [Pi.smul_apply, fwdExt_P h n hh hn μ _ c hc, Submodule.coe_smul]) c hc

/-! ### Restriction to the pillow -/

/-- Restriction of a function to the P-cells of the pillow. -/
def res (h n : ℕ) (χ : Cell → A) : Cell → A := fun c => if c ∈ Pcells h n then χ c else 0

theorem res_mem (h n : ℕ) (hh : 1 ≤ h) (μ : A) (χ : Cell → A)
    (hχ : ∀ q ∈ Qcells h n, eqnAt h n μ χ q) : res h n χ ∈ kerSub h n μ := by
  refine ⟨fun c hc => by simp [res, hc], fun q hq => ?_⟩
  have key : ∀ c : Cell, (lvl c = lvl q + 1 ∨ lvl c = lvl q - 1) →
      ext0 h n (res h n χ) c = extS h n χ c := by
    intro c hc
    simp only [Qcells, Finset.mem_filter, mem_region_iff h n hh] at hq
    obtain ⟨⟨hq1, _⟩, hq3⟩ := hq
    have hl : |lvl c| ≤ n := by
      rw [abs_le] at hq1 ⊢; omega
    have hp : (lvl c - n) % 2 = 0 := by omega
    simp only [ext0, res, extS, Pcells, Finset.mem_filter, mem_region_iff h n hh, inStrip]
    by_cases hm : |mm h c| ≤ (n : ℤ) + h - 1 <;> simp [hl, hm, hp]
  have e := hχ q hq
  unfold eqnAt at e
  rw [key _ (Or.inl (by simp only [lvl]; ring)), key _ (Or.inr (by simp only [lvl]; ring)),
    key _ (Or.inl (by simp only [lvl]; ring)), key _ (Or.inr (by simp only [lvl]; ring))]
  exact e

/-- The shift on the kernel, as a function. -/
noncomputable def shiftFun (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    Cell → A :=
  res h n (fun c => fwdExt h n hh hn μ φ (sh h c))

theorem shiftFun_mem (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    shiftFun h n hh hn μ φ ∈ kerSub h n μ := by
  apply res_mem h n hh
  intro q hq
  rw [eqnAt_sh]
  simp only [Qcells, Finset.mem_filter, mem_region_iff h n hh] at hq
  obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
  rw [abs_le] at hq1
  exact fwdExt_fwd h n hh hn μ φ (sh h q) (by rw [lvl_sh]; omega) ((inStrip_sh h n q).2 hq2)
    (by rw [lvl_sh]; omega)

/-- The shift `T = T₊` on the kernel. -/
noncomputable def T0 (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) :
    kerSub h n μ →ₗ[A] kerSub h n μ where
  toFun φ := ⟨shiftFun h n hh hn μ φ, shiftFun_mem h n hh hn μ φ⟩
  map_add' φ1 φ2 := by
    apply Subtype.ext
    funext c
    simp only [shiftFun, res, Submodule.coe_add, Pi.add_apply]
    split_ifs with hc
    · exact fwdExt_add h n hh hn μ φ1 φ2 (FH_sh h n (FH_of_P h n hh hc))
    · simp
  map_smul' a φ := by
    apply Subtype.ext
    funext c
    simp only [shiftFun, res, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs with hc
    · exact fwdExt_smul h n hh hn μ a φ (FH_sh h n (FH_of_P h n hh hc))
    · simp

theorem T0_apply_P (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ)
    {c : Cell} (hc : c ∈ Pcells h n) :
    (T0 h n hh hn μ φ : Cell → A) c = fwdExt h n hh hn μ φ (sh h c) := by
  show shiftFun h n hh hn μ φ c = _
  simp only [shiftFun, res]; rw [if_pos hc]

theorem T0_apply_not_P (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ)
    {c : Cell} (hc : c ∉ Pcells h n) :
    (T0 h n hh hn μ φ : Cell → A) c = 0 := by
  show shiftFun h n hh hn μ φ c = _
  simp only [shiftFun, res]; rw [if_neg hc]

theorem rotK_rotK (h n : ℕ) (hh : 1 ≤ h) (μ : A) (φ : kerSub h n μ) :
    rotK h n hh μ (rotK h n hh μ φ) = φ := by
  apply Subtype.ext
  funext c
  rw [rotK_apply, rotK_apply, rot_rot]

/-- Lemma 4.1: `R T R T = id`. -/
theorem RTRT (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    rotK h n hh μ (T0 h n hh hn μ (rotK h n hh μ (T0 h n hh hn μ φ))) = φ := by
  obtain ⟨φ2, hφ2⟩ : ∃ φ2, φ2 = rotK h n hh μ (T0 h n hh hn μ φ) := ⟨_, rfl⟩
  rw [← hφ2]
  have hz := back_zero h n hh μ
    (rotF (fwdExt h n hh hn μ φ2) - fun c => fwdExt h n hh hn μ φ (sh h c)) ?_ ?_
  · apply Subtype.ext
    funext c
    rw [rotK_apply]
    by_cases hc : c ∈ Pcells h n
    · rw [T0_apply_P h n hh hn μ φ2 ((rot_mem_P h n hh c).2 hc)]
      have hc' := FH_of_P h n hh hc
      have hle := P_lvl_le h n hh hc
      obtain ⟨x, y⟩ := c
      have e1 : rot (x - (2 * (h : ℤ) - 1), y - 1) = sh h (rot (x, y)) :=
        Prod.ext (by simp only [rot, sh]; ring) (by simp only [rot, sh]; ring)
      have e2 : sh h (x - (2 * (h : ℤ) - 1), y - 1) = (x, y) :=
        Prod.ext (by simp only [sh]; ring) (by simp only [sh]; ring)
      have hl : lvl (x - (2 * (h : ℤ) - 1), y - 1) = lvl (x, y) - 2 * h := by
        simp only [lvl]; ring
      have hm : inStrip h n (x - (2 * (h : ℤ) - 1), y - 1) := by
        rw [← inStrip_sh, e2]; exact hc'.2.1
      obtain ⟨hp1, -, hp3⟩ := hc'
      have := hz (x - (2 * (h : ℤ) - 1), y - 1) (by rw [hl]; omega) hm (by rw [hl]; omega)
        (by rw [hl]; omega)
      simp only [Pi.sub_apply, rotF, e1, e2, sub_eq_zero] at this
      rw [this, fwdExt_P h n hh hn μ φ _ hc]
    · rw [φ.2.1 c hc]
      exact T0_apply_not_P h n hh hn μ φ2 (mt (rot_mem_P h n hh c).1 hc)
  · intro q hp hi hl hu
    refine eqnAt_sub h n μ _ _ q ((eqnAt_rotF h n μ _ q).2 ?_) ((eqnAt_sh h n μ _ q).2 ?_)
    · exact fwdExt_fwd h n hh hn μ φ2 (rot q) (by rw [lvl_rot]; omega)
        ((inStrip_rot h n q).2 hi) (by rw [lvl_rot]; omega)
    · exact fwdExt_fwd h n hh hn μ φ (sh h q) (by rw [lvl_sh]; omega)
        ((inStrip_sh h n q).2 hi) (by rw [lvl_sh]; omega)
  · intro c hc
    have e1 : fwdExt h n hh hn μ φ2 (rot c) = fwdExt h n hh hn μ φ (sh h c) := by
      rw [fwdExt_P h n hh hn μ φ2 (rot c) ((rot_mem_P h n hh c).2 hc), hφ2, rotK_apply, rot_rot]
      exact T0_apply_P h n hh hn μ φ hc
    show fwdExt h n hh hn μ φ2 (rot c) - fwdExt h n hh hn μ φ (sh h c) = 0
    rw [e1, sub_self]

/-! ### Lemma 4.2 -/

/-- The cell in row `y = n + 1` with second coordinate `m`. -/
def cellP (h n : ℕ) (m : ℤ) : Cell := (m + (2 * (h : ℤ) - 1) * ((n : ℤ) + 1) - h, (n : ℤ) + 1)

theorem mm_cellP (h n : ℕ) (m : ℤ) : mm h (cellP h n m) = m := by
  simp only [mm, cellP]; ring

theorem lvl_cellP (h n : ℕ) (m : ℤ) : lvl (cellP h n m) = m + 2 * ((h : ℤ) * n) + h := by
  simp only [lvl, cellP]; ring

theorem FH_cellP (h n : ℕ) (m : ℤ) (hm : |m| ≤ (n : ℤ) + h - 1) (hpar : (m - (n + h)) % 2 = 0) :
    FH h n (cellP h n m) := by
  have h0 : (0 : ℤ) ≤ (h : ℤ) * n := by positivity
  rw [abs_le] at hm
  refine ⟨by rw [lvl_cellP]; omega, ?_, by rw [lvl_cellP]; omega⟩
  simp only [inStrip, mm_cellP]
  exact abs_le.2 hm

theorem FH_cellP_site (h n : ℕ) (j : ℕ) (hj : j < n + h - 1) :
    FH h n (cellP h n (siteP h n j)) := by
  apply FH_cellP
  · rw [abs_le]; simp only [siteP]; omega
  · simp only [siteP]; omega

theorem sum_site (h n : ℕ) (G : ℤ → A) (t : ℤ) (hpar : (t - (n + h)) % 2 = 0)
    (hG : ¬ |t| ≤ (n : ℤ) + h - 1 → G t = 0) :
    ∑ j : Fin (n + h - 1), (if t = siteP h n j then G (siteP h n j) else 0) = G t := by
  by_cases ht : |t| ≤ (n : ℤ) + h - 1
  · rw [abs_le] at ht
    have hj : ((t + n + h - 2) / 2).toNat < n + h - 1 := by omega
    have hts : t = siteP h n (((t + n + h - 2) / 2).toNat) := by simp only [siteP]; omega
    rw [Finset.sum_eq_single ⟨_, hj⟩]
    · dsimp only
      rw [if_pos hts, ← hts]
    · intro j _ hne
      rw [if_neg]
      intro e
      apply hne
      apply Fin.ext
      simp only [siteP] at e
      dsimp only
      omega
    · intro hni
      exact absurd (Finset.mem_univ _) hni
  · rw [hG ht]
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro e
    apply ht
    rw [abs_le]
    simp only [siteP] at e
    have := j.2
    omega

theorem ite_or_excl {a b : Prop} [Decidable a] [Decidable b] (x : A) (hab : ¬ (a ∧ b)) :
    (if a ∨ b then x else 0) = (if a then x else 0) + (if b then x else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

/-- The map `f` of Lemma 4.2. -/
noncomputable def fmap (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) :
    kerSub h n μ →ₗ[A] (Fin (n + h - 1) → A) where
  toFun φ j := ε ^ (n + 1) * fwdExt h n hh hn μ φ (cellP h n (siteP h n j))
  map_add' φ1 φ2 := by
    funext j
    simp only [Pi.add_apply]
    rw [fwdExt_add h n hh hn μ φ1 φ2 (FH_cellP_site h n j j.2)]
    ring
  map_smul' a φ := by
    funext j
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [fwdExt_smul h n hh hn μ a φ (FH_cellP_site h n j j.2)]
    ring

theorem eig_shift (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (φ : kerSub h n μ)
    (hT : T0 h n hh hn μ φ = ε • φ) :
    ∀ c, FH h n c → fwdExt h n hh hn μ φ (sh h c) = ε * fwdExt h n hh hn μ φ c := by
  intro c hc
  refine fwd_eq h n hh μ (fun c => fwdExt h n hh hn μ φ (sh h c)) (ε • fwdExt h n hh hn μ φ)
    ?_ ?_ ?_ c hc
  · intro q hp hi hl
    exact (eqnAt_sh h n μ _ q).2 (fwdExt_fwd h n hh hn μ φ (sh h q) (by rw [lvl_sh]; omega)
      ((inStrip_sh h n q).2 hi) (by rw [lvl_sh]; omega))
  · intro q hp hi hl
    exact eqnAt_smul h n μ ε _ q (fwdExt_fwd h n hh hn μ φ q hp hi hl)
  · intro c hc
    show fwdExt h n hh hn μ φ (sh h c) = ε * fwdExt h n hh hn μ φ c
    rw [← T0_apply_P h n hh hn μ φ hc, hT, fwdExt_P h n hh hn μ φ c hc]
    rfl

theorem extS_eig (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (φ : kerSub h n μ)
    (hT : T0 h n hh hn μ φ = ε • φ) (c : Cell) (hp : (lvl c - n) % 2 = 0)
    (hl : -(n : ℤ) ≤ lvl c) :
    extS h n (fwdExt h n hh hn μ φ) (sh h c) = ε * extS h n (fwdExt h n hh hn μ φ) c := by
  simp only [extS, inStrip_sh]
  split_ifs with hi
  · exact eig_shift h n hh hn μ ε φ hT c ⟨hp, hi, hl⟩
  · simp

/-- `Γ` without the sign: the forward extension on the row `y = n + 1`. -/
noncomputable def gfun (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) (m : ℤ) : A :=
  extS h n (fwdExt h n hh hn μ φ) (cellP h n m)

theorem row_eq (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (hε : ε * ε = 1)
    (φ : kerSub h n μ) (hT : T0 h n hh hn μ φ = ε • φ) (m : ℤ)
    (hm : |m| ≤ (n : ℤ) + h - 1) (hpar : (m - (n + h)) % 2 = 1) :
    gfun h n hh hn μ φ (m + 1) + gfun h n hh hn μ φ (m - 1)
      + ε * μ * (gfun h n hh hn μ φ (m + (2 * (h : ℤ) - 1))
        + gfun h n hh hn μ φ (m - (2 * (h : ℤ) - 1))) = 0 := by
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hhn : (h : ℤ) ≤ (h : ℤ) * n := by
    nlinarith [mul_nonneg (Int.natCast_nonneg h) (sub_nonneg.2 hn')]
  rw [abs_le] at hm
  have e := fwdExt_fwd h n hh hn μ φ (cellP h n m) (by rw [lvl_cellP]; omega)
    (by simp only [inStrip, mm_cellP]; exact abs_le.2 hm) (by rw [lvl_cellP]; omega)
  unfold eqnAt at e
  have c1 : ((cellP h n m).1 + 1, (cellP h n m).2) = cellP h n (m + 1) :=
    Prod.ext (by simp only [cellP]; ring) rfl
  have c2 : ((cellP h n m).1 - 1, (cellP h n m).2) = cellP h n (m - 1) :=
    Prod.ext (by simp only [cellP]; ring) rfl
  have c3 : ((cellP h n m).1, (cellP h n m).2 + 1) = sh h (cellP h n (m - (2 * (h : ℤ) - 1))) :=
    Prod.ext (by simp only [cellP, sh]; ring) rfl
  have c4 : sh h ((cellP h n m).1, (cellP h n m).2 - 1) = cellP h n (m + (2 * (h : ℤ) - 1)) :=
    Prod.ext (by simp only [cellP, sh]; ring) (by simp only [cellP, sh]; ring)
  have hl4 : lvl ((cellP h n m).1, (cellP h n m).2 - 1) = m + 2 * ((h : ℤ) * n) + h - 1 := by
    simp only [lvl, cellP]; ring
  have e3 := extS_eig h n hh hn μ ε φ hT (cellP h n (m - (2 * (h : ℤ) - 1)))
    (by rw [lvl_cellP]; omega) (by rw [lvl_cellP]; omega)
  have e4 := extS_eig h n hh hn μ ε φ hT ((cellP h n m).1, (cellP h n m).2 - 1)
    (by rw [hl4]; omega) (by rw [hl4]; omega)
  rw [c4] at e4
  rw [c1, c2, c3, e3] at e
  simp only [gfun]
  linear_combination e + μ * ε * e4
    + μ * extS h n (fwdExt h n hh hn μ φ) ((cellP h n m).1, (cellP h n m).2 - 1) * hε

theorem gfun_out (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) (t : ℤ)
    (ht : ¬ |t| ≤ (n : ℤ) + h - 1) : gfun h n hh hn μ φ t = 0 := by
  simp only [gfun, extS, inStrip, mm_cellP]
  rw [if_neg ht]

theorem mulVec_zero (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (hε : ε * ε = 1)
    (φ : kerSub h n μ) (hT : T0 h n hh hn μ φ = ε • φ) :
    ((Bcyl h n).map (Polynomial.aeval (ε * μ))).mulVec (fmap h n hh hn μ ε φ) = 0 := by
  funext i
  have hi := i.2
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hterm : ∀ j : Fin (n + h - 1),
      (Polynomial.aeval (ε * μ)) (Bcyl h n i j) * fmap h n hh hn μ ε φ j =
      ε ^ (n + 1) *
        (((if siteQ h n i + 1 = siteP h n j then gfun h n hh hn μ φ (siteP h n j) else 0)
          + (if siteQ h n i - 1 = siteP h n j then gfun h n hh hn μ φ (siteP h n j) else 0))
        + ε * μ *
          ((if siteQ h n i + (2 * (h : ℤ) - 1) = siteP h n j
              then gfun h n hh hn μ φ (siteP h n j) else 0)
          + (if siteQ h n i - (2 * (h : ℤ) - 1) = siteP h n j
              then gfun h n hh hn μ φ (siteP h n j) else 0))) := by
    intro j
    have hg : gfun h n hh hn μ φ (siteP h n j)
        = fwdExt h n hh hn μ φ (cellP h n (siteP h n j)) := by
      simp only [gfun, extS]
      rw [if_pos (FH_cellP_site h n j j.2).2.1]
    rw [hg]
    show (Polynomial.aeval (ε * μ)) (Bcyl h n i j)
      * (ε ^ (n + 1) * fwdExt h n hh hn μ φ (cellP h n (siteP h n j))) = _
    simp only [Bcyl, Matrix.of_apply]
    rw [ite_or_excl (1 : ℤ[X]) (by omega), ite_or_excl (X : ℤ[X]) (by omega)]
    split_ifs <;> simp only [map_add, map_one, map_zero, aeval_X] <;> ring
  show ∑ j, (Polynomial.aeval (ε * μ)) (Bcyl h n i j) * fmap h n hh hn μ ε φ j = 0
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [sum_site h n (gfun h n hh hn μ φ) (siteQ h n i + 1) (by simp only [siteQ]; omega)
      (gfun_out h n hh hn μ φ _),
    sum_site h n (gfun h n hh hn μ φ) (siteQ h n i - 1) (by simp only [siteQ]; omega)
      (gfun_out h n hh hn μ φ _),
    sum_site h n (gfun h n hh hn μ φ) (siteQ h n i + (2 * (h : ℤ) - 1))
      (by simp only [siteQ]; omega) (gfun_out h n hh hn μ φ _),
    sum_site h n (gfun h n hh hn μ φ) (siteQ h n i - (2 * (h : ℤ) - 1))
      (by simp only [siteQ]; omega) (gfun_out h n hh hn μ φ _),
    row_eq h n hh hn μ ε hε φ hT (siteQ h n i) (by rw [abs_le]; simp only [siteQ]; omega)
      (by simp only [siteQ]; omega), mul_zero]

theorem eig_iter (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (φ : kerSub h n μ)
    (hT : T0 h n hh hn μ φ = ε • φ) (k : ℕ) :
    ∀ c : Cell, FH h n c →
      fwdExt h n hh hn μ φ (c.1 + k * (2 * (h : ℤ) - 1), c.2 + k)
        = ε ^ k * fwdExt h n hh hn μ φ c := by
  induction k with
  | zero =>
    intro c _
    have : (c.1 + ((0 : ℕ) : ℤ) * (2 * (h : ℤ) - 1), c.2 + ((0 : ℕ) : ℤ)) = c :=
      Prod.ext (by push_cast; ring) (by push_cast; ring)
    rw [this, pow_zero, one_mul]
  | succ k ih =>
    intro c hc
    have : (c.1 + ((k + 1 : ℕ) : ℤ) * (2 * (h : ℤ) - 1), c.2 + ((k + 1 : ℕ) : ℤ))
        = ((sh h c).1 + (k : ℤ) * (2 * (h : ℤ) - 1), (sh h c).2 + (k : ℤ)) :=
      Prod.ext (by simp only [sh]; push_cast; ring) (by simp only [sh]; push_cast; ring)
    rw [this, ih (sh h c) (FH_sh h n hc), eig_shift h n hh hn μ ε φ hT c hc]
    ring

theorem fmap_inj (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (hε : ε * ε = 1)
    (φ : kerSub h n μ) (hT : T0 h n hh hn μ φ = ε • φ) (hf : fmap h n hh hn μ ε φ = 0) :
    φ = 0 := by
  have hpow : ∀ k : ℕ, ε ^ k * ε ^ k = 1 := by
    intro k; rw [← mul_pow, hε, one_pow]
  have hψ0 : ∀ j : Fin (n + h - 1), fwdExt h n hh hn μ φ (cellP h n (siteP h n j)) = 0 := by
    intro j
    have e : ε ^ (n + 1) * fwdExt h n hh hn μ φ (cellP h n (siteP h n j)) = 0 := congrFun hf j
    linear_combination ε ^ (n + 1) * e
      - fwdExt h n hh hn μ φ (cellP h n (siteP h n j)) * hpow (n + 1)
  apply Subtype.ext
  funext c
  show (φ : Cell → A) c = 0
  by_cases hc : c ∈ Pcells h n
  · rw [← fwdExt_P h n hh hn μ φ c hc]
    have hF := FH_of_P h n hh hc
    obtain ⟨x, y⟩ := c
    have hc2 := hc
    simp only [Pcells, Finset.mem_filter] at hc2
    obtain ⟨hreg, hpar⟩ := hc2
    have hreg2 := (mem_region_iff h n hh _).1 hreg
    simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hreg
    have hy : y ≤ (n : ℤ) + 1 := hreg.1.2.2
    have hmm : mm h (x, y) = lvl (x, y) - 2 * ((h : ℤ) * y) + h := by
      simp only [mm, lvl]; ring
    obtain ⟨hl, hmabs⟩ := hreg2
    rw [abs_le] at hmabs
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = n + 1 - y := ⟨((n : ℤ) + 1 - y).toNat, by omega⟩
    have hjlt : ((mm h (x, y) + n + h - 2) / 2).toNat < n + h - 1 := by omega
    have hj : siteP h n (((mm h (x, y) + n + h - 2) / 2).toNat) = mm h (x, y) := by
      simp only [siteP]; omega
    have hcell : ((x, y).1 + (k : ℤ) * (2 * (h : ℤ) - 1), (x, y).2 + (k : ℤ))
        = cellP h n (siteP h n (((mm h (x, y) + n + h - 2) / 2).toNat)) := by
      rw [hj]
      exact Prod.ext (by simp only [cellP, mm, hk]; ring) (by simp only [cellP, hk]; ring)
    have e1 := eig_iter h n hh hn μ ε φ hT k (x, y) hF
    rw [hcell, hψ0 ⟨_, hjlt⟩] at e1
    linear_combination -(ε ^ k) * e1 - fwdExt h n hh hn μ φ (x, y) * hpow k
  · exact φ.2.1 c hc

end Shift

/-- Lemmas 4.1 and 4.2. -/
theorem exists_shift (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) :
    ∃ T : kerSub h n μ ≃ₗ[A] kerSub h n μ,
      (∀ φ, rotK h n hh μ (T (rotK h n hh μ (T φ))) = φ) ∧
      ∀ ε : A, ε * ε = 1 →
        ∃ f : kerSub h n μ →ₗ[A] (Fin (n + h - 1) → A),
          ∀ φ, T φ = ε • φ →
            ((Bcyl h n).map (Polynomial.aeval (ε * μ))).mulVec (f φ) = 0 ∧ (f φ = 0 → φ = 0) := by
  refine ⟨LinearEquiv.ofLinearMap (Shift.T0 h n hh hn μ)
    ((rotK h n hh μ).comp ((Shift.T0 h n hh hn μ).comp (rotK h n hh μ))) ?_ ?_, ?_, ?_⟩
  · refine LinearMap.ext fun φ => ?_
    show Shift.T0 h n hh hn μ (rotK h n hh μ (Shift.T0 h n hh hn μ (rotK h n hh μ φ))) = φ
    have := congrArg (rotK h n hh μ) (Shift.RTRT h n hh hn μ (rotK h n hh μ φ))
    rwa [Shift.rotK_rotK, Shift.rotK_rotK] at this
  · refine LinearMap.ext fun φ => ?_
    exact Shift.RTRT h n hh hn μ φ
  · intro φ
    exact Shift.RTRT h n hh hn μ φ
  · intro ε hε
    refine ⟨Shift.fmap h n hh hn μ ε, fun φ hT => ⟨?_, ?_⟩⟩
    · exact Shift.mulVec_zero h n hh hn μ ε hε φ hT
    · exact Shift.fmap_inj h n hh hn μ ε hε φ hT

end QPillow
