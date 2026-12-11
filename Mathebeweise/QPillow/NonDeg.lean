/-
Module N: a null vector of the cylinder matrix at `μ₀` gives a root of the full determinant.
-/
import Mathebeweise.QPillow.Strip

open Polynomial

namespace QPillow

namespace NonDeg

/-- The value of `Γ` at the site `m` (zero if `m` is not a P-site). -/
noncomputable def Gs (h n : ℕ) (Γ : Fin (n + h - 1) → ℂ) (m : ℤ) : ℂ :=
  ∑ j : Fin (n + h - 1), if siteP h n j = m then Γ j else 0

theorem Gs_ne_zero {h n : ℕ} (Γ : Fin (n + h - 1) → ℂ) (m : ℤ) (hne : Gs h n Γ m ≠ 0) :
    ∃ j : Fin (n + h - 1), siteP h n j = m := by
  by_contra hcon
  push Not at hcon
  exact hne (Finset.sum_eq_zero fun j _ => (by simp [hcon j]))

theorem Gs_site {h n : ℕ} (Γ : Fin (n + h - 1) → ℂ) (j : Fin (n + h - 1)) :
    Gs h n Γ (siteP h n j) = Γ j := by
  unfold Gs
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [ite_eq_right_iff]
    intro e
    exfalso
    apply hb
    apply Fin.ext
    simp only [siteP] at e
    omega
  · simp

theorem Gs_inStrip {h n : ℕ} (Γ : Fin (n + h - 1) → ℂ) (c : Cell)
    (hne : Gs h n Γ (mm h c) ≠ 0) : inStrip h n c := by
  obtain ⟨j, hj⟩ := Gs_ne_zero Γ _ hne
  have := j.2
  unfold inStrip
  rw [← hj]
  simp only [siteP]
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem extS_Gs {h n : ℕ} (Γ : Fin (n + h - 1) → ℂ) (c : Cell) :
    extS h n (fun c => Gs h n Γ (mm h c)) c = Gs h n Γ (mm h c) := by
  unfold extS
  split_ifs with hc
  · rfl
  · by_contra hne
    exact hc (Gs_inStrip Γ c (Ne.symm hne))

theorem aeval_ite_one (μ₀ : ℂ) (P : Prop) [Decidable P] :
    Polynomial.aeval μ₀ (if P then (1 : ℤ[X]) else 0) = if P then (1 : ℂ) else 0 := by
  split_ifs <;> simp

theorem aeval_ite_X (μ₀ : ℂ) (P : Prop) [Decidable P] :
    Polynomial.aeval μ₀ (if P then (X : ℤ[X]) else 0) = if P then μ₀ else 0 := by
  split_ifs <;> simp

theorem row_term (μ₀ : ℂ) (s m r : ℤ) (g : ℂ) (hr : 1 ≤ r) :
    ((if s = m + 1 then g else 0) + if s = m - 1 then g else 0)
      + μ₀ * ((if s = m - r then g else 0) + if s = m + r then g else 0)
    = (Polynomial.aeval μ₀ (if m + 1 = s ∨ m - 1 = s then (1 : ℤ[X]) else 0)
        + Polynomial.aeval μ₀ (if m + r = s ∨ m - r = s then (X : ℤ[X]) else 0)) * g := by
  rw [aeval_ite_one, aeval_ite_X]
  split_ifs <;> first | (exfalso; omega) | ring1

/-- The row `i` of `B(μ₀) Γ = 0`, in terms of `Gs`. -/
theorem Gs_row (h n : ℕ) (hh : 1 ≤ h) (μ₀ : ℂ) (Γ : Fin (n + h - 1) → ℂ)
    (hB : ((Bcyl h n).map (Polynomial.aeval μ₀)).mulVec Γ = 0) (i : Fin (n + h - 1 + 1)) :
    Gs h n Γ (siteQ h n i + 1) + Gs h n Γ (siteQ h n i - 1)
      + μ₀ * (Gs h n Γ (siteQ h n i - (2 * (h : ℤ) - 1))
        + Gs h n Γ (siteQ h n i + (2 * (h : ℤ) - 1))) = 0 := by
  have hi := congrFun hB i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Bcyl, Matrix.of_apply,
    Pi.zero_apply] at hi
  rw [← hi]
  unfold Gs
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  rw [map_add]
  exact row_term μ₀ _ _ _ _ (by omega)

theorem mm_right (h : ℕ) (a : Cell) : mm h (a.1 + 1, a.2) = mm h a + 1 := by
  simp only [mm]; ring
theorem mm_left (h : ℕ) (a : Cell) : mm h (a.1 - 1, a.2) = mm h a - 1 := by
  simp only [mm]; ring
theorem mm_up (h : ℕ) (a : Cell) : mm h (a.1, a.2 + 1) = mm h a - (2 * (h : ℤ) - 1) := by
  simp only [mm]; ring
theorem mm_down (h : ℕ) (a : Cell) : mm h (a.1, a.2 - 1) = mm h a + (2 * (h : ℤ) - 1) := by
  simp only [mm]; ring

/-- The equation at a Q-parity cell of the strip. -/
theorem Gs_eqn (h n : ℕ) (hh : 1 ≤ h) (μ₀ : ℂ) (Γ : Fin (n + h - 1) → ℂ)
    (hB : ((Bcyl h n).map (Polynomial.aeval μ₀)).mulVec Γ = 0) (a : Cell)
    (hpar : (lvl a - n) % 2 = 1) (hstrip : inStrip h n a) :
    Gs h n Γ (mm h (a.1 + 1, a.2)) + Gs h n Γ (mm h (a.1 - 1, a.2))
      + μ₀ * (Gs h n Γ (mm h (a.1, a.2 + 1)) + Gs h n Γ (mm h (a.1, a.2 - 1))) = 0 := by
  rw [mm_right, mm_left, mm_up, mm_down]
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  obtain ⟨k, hk, hkl⟩ : ∃ k : ℕ, mm h a = -((n : ℤ) + h - 1) + 2 * k ∧ k < n + h - 1 + 1 := by
    unfold inStrip at hstrip
    rw [abs_le] at hstrip
    have e : mm h a = lvl a + h - 2 * ((h : ℤ) * a.2) := by simp only [mm, lvl]; ring
    generalize (h : ℤ) * a.2 = t at e
    refine ⟨((mm h a + n + h - 1) / 2).toNat, ?_, ?_⟩ <;> omega
  have hs : siteQ h n ((⟨k, hkl⟩ : Fin (n + h - 1 + 1)) : ℕ) = mm h a := by
    simp only [siteQ]; omega
  rw [← hs]
  exact Gs_row h n hh μ₀ Γ hB ⟨k, hkl⟩

theorem wt0_eval (μ₀ : ℂ) (a b : Cell) :
    Polynomial.aeval μ₀ (wt0 a b) =
      (if b = (a.1 + 1, a.2) then 1 else 0) + (if b = (a.1 - 1, a.2) then 1 else 0)
        + (if b = (a.1, a.2 + 1) then μ₀ else 0) + (if b = (a.1, a.2 - 1) then μ₀ else 0) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := b
  simp only [wt0, Prod.mk.injEq]
  split_ifs <;> first | (exfalso; omega) | simp

/-- A neighbour of a Q-cell of the pillow outside the pillow carries the value `0`. -/
theorem nb_ite (h n : ℕ) (hh : 1 ≤ h) (Γ : Fin (n + h - 1) → ℂ) (a r : Cell)
    (ha : a ∈ Qcells h n) (hl : lvl r = lvl a + 1 ∨ lvl r = lvl a - 1) (k : ℂ) :
    (if r ∈ Pcells h n then k * Gs h n Γ (mm h r) else 0) = k * Gs h n Γ (mm h r) := by
  split_ifs with hr
  · rfl
  · suffices hz : Gs h n Γ (mm h r) = 0 by rw [hz, mul_zero]
    by_contra hne
    apply hr
    have hs := Gs_inStrip Γ r hne
    rw [Qcells, Finset.mem_filter, mem_region_iff h n hh, abs_le] at ha
    rw [Pcells, Finset.mem_filter, mem_region_iff h n hh, abs_le]
    exact ⟨⟨⟨by omega, by omega⟩, hs⟩, by omega⟩

end NonDeg

open NonDeg in
theorem cyl_nondeg (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) {ι : Type} [Fintype ι] [DecidableEq ι]
    (q p : ι → Cell) (hq : Enum (Qcells h n) q) (hp : Enum (Pcells h n) p)
    (μ₀ : ℂ) (Γ : Fin (n + h - 1) → ℂ) (hΓ : Γ ≠ 0)
    (hB : ((Bcyl h n).map (Polynomial.aeval μ₀)).mulVec Γ = 0) :
    Polynomial.aeval μ₀ (Matrix.det (Matrix.of fun i j => wt0 (q i) (p j))) = 0 := by
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  set ψ : Cell → ℂ := fun c => Gs h n Γ (mm h c) with hψ
  -- `ψ` is a forward solution
  have hfwd : IsFwd h n μ₀ ψ := by
    intro a hpar hstrip _
    unfold eqnAt
    rw [hψ, extS_Gs, extS_Gs, extS_Gs, extS_Gs]
    exact Gs_eqn h n hh μ₀ Γ hB a hpar hstrip
  -- `ψ` does not vanish on the pillow
  have hex : ∃ c ∈ Pcells h n, ψ c ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hz := fwd_unique h n hh μ₀ ψ hfwd hcon
    apply hΓ
    funext j
    have hj := j.2
    set c : Cell := (siteP h n j + (2 * (h : ℤ) - 1) * (n + 1) - h, (n : ℤ) + 1) with hc
    have hm : mm h c = siteP h n j := by simp only [mm, hc]; ring
    have hlv : lvl c = -(n : ℤ) + 2 + 2 * (j : ℕ) + 2 * ((h : ℤ) * n) := by
      simp only [lvl, hc, siteP]; ring
    have ht : (0 : ℤ) ≤ (h : ℤ) * n := by positivity
    generalize (h : ℤ) * n = t at hlv ht
    have h1 := hz c (by omega)
      (by unfold inStrip; rw [hm]; simp only [siteP]; exact abs_le.mpr ⟨by omega, by omega⟩)
      (by omega)
    rw [hψ] at h1
    simp only [hm, Gs_site] at h1
    simpa using h1
  obtain ⟨c, hc, hcne⟩ := hex
  obtain ⟨j₀, hj₀⟩ := (hp.2 c).1 hc
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => ψ (p j), ?_, ?_⟩
  · intro hv
    apply hcne
    have := congrFun hv j₀
    simpa [hj₀] using this
  · funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
    have ha : q i ∈ Qcells h n := (hq.2 _).2 ⟨i, rfl⟩
    have hsum : ∑ j, Polynomial.aeval μ₀ (wt0 (q i) (p j)) * ψ (p j)
        = ∑ b ∈ Pcells h n, Polynomial.aeval μ₀ (wt0 (q i) b) * ψ b := by
      have hP : Pcells h n = Finset.univ.image p := by
        ext x; simp [hp.2 x]
      rw [hP, Finset.sum_image (fun _ _ _ _ e => hp.1 e)]
    rw [hsum]
    simp only [wt0_eval, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    rw [hψ]
    simp only []
    have e1 := nb_ite h n hh Γ (q i) ((q i).1 + 1, (q i).2) ha (by simp only [lvl]; omega) 1
    have e2 := nb_ite h n hh Γ (q i) ((q i).1 - 1, (q i).2) ha (by simp only [lvl]; omega) 1
    rw [one_mul] at e1 e2
    rw [e1, e2, nb_ite h n hh Γ (q i) _ ha (by simp only [lvl]; omega),
      nb_ite h n hh Γ (q i) _ ha (by simp only [lvl]; omega)]
    have hQ := ha
    rw [Qcells, Finset.mem_filter, mem_region_iff h n hh] at hQ
    have := Gs_eqn h n hh μ₀ Γ hB (q i) hQ.2 hQ.1.2
    linear_combination this

end QPillow
