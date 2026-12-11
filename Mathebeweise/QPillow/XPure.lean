/-
Module XP: Lemma 4.1 of `pillow/q-Kissen-Hanusa-exakt.md`, in a form valid over every commutative
ring: on `ker (Θ - ε)` modulo relations the rotation is `επ`, up to an element killed by `χ(εμ)`.
-/
import Mathebeweise.QPillow.XDefs

open Polynomial

namespace QPillow

variable {A : Type*} [CommRing A]

namespace XPure

/-! ### The maps `Θ`, `R` and the relations -/

/-- `z ↦ Σ_d z_d g_d`. -/
noncomputable def gL (h n : ℕ) (μ : A) : (Cell →₀ A) →ₗ[A] (Cell →₀ A) :=
  Finsupp.linearCombination A (gen h n μ)

theorem gL_single (h n : ℕ) (μ : A) (d : Cell) (x : A) :
    gL h n μ (Finsupp.single d x) = x • gen h n μ d := by
  simp [gL]

/-- Site sums. -/
noncomputable def rho (h : ℕ) : (Cell →₀ A) →ₗ[A] (ℤ →₀ A) := Finsupp.lmapDomain A A (mm h)

/-- One cell over every site. -/
noncomputable def sig (h : ℕ) : (ℤ →₀ A) →ₗ[A] (Cell →₀ A) :=
  Finsupp.lmapDomain A A (fun m => ((m - h, 0) : Cell))

theorem shS_single (h : ℕ) (c : Cell) (x : A) :
    shS h (Finsupp.single c x) = Finsupp.single (Shift.sh h c) x := by
  simp [shS]

theorem rotS_single (c : Cell) (x : A) :
    rotS (Finsupp.single c x) = Finsupp.single (rot c) x := by
  simp [rotS]

theorem rho_single (h : ℕ) (c : Cell) (x : A) :
    rho h (Finsupp.single c x) = Finsupp.single (mm h c) x := by
  simp [rho]

theorem shS_sgl (h n : ℕ) (c : Cell) :
    shS h (sgl h n c : Cell →₀ A) = sgl h n (Shift.sh h c) := by
  simp only [sgl, Shift.inStrip_sh]
  split_ifs <;> simp [shS_single]

theorem rotS_sgl (h n : ℕ) (c : Cell) :
    rotS (sgl h n c : Cell →₀ A) = sgl h n (rot c) := by
  simp only [sgl, Shift.inStrip_rot]
  split_ifs <;> simp [rotS_single]

theorem shS_gen (h n : ℕ) (μ : A) (d : Cell) :
    shS h (gen h n μ d) = gen h n μ (Shift.sh h d) := by
  have s1 : Shift.sh h (d.1 + 1, d.2) = ((Shift.sh h d).1 + 1, (Shift.sh h d).2) :=
    Prod.ext (by simp only [Shift.sh]; ring) rfl
  have s2 : Shift.sh h (d.1 - 1, d.2) = ((Shift.sh h d).1 - 1, (Shift.sh h d).2) :=
    Prod.ext (by simp only [Shift.sh]; ring) rfl
  have s3 : Shift.sh h (d.1, d.2 + 1) = ((Shift.sh h d).1, (Shift.sh h d).2 + 1) :=
    Prod.ext rfl rfl
  have s4 : Shift.sh h (d.1, d.2 - 1) = ((Shift.sh h d).1, (Shift.sh h d).2 - 1) :=
    Prod.ext rfl (by simp only [Shift.sh]; ring)
  simp only [gen, map_add, map_smul, shS_sgl, s1, s2, s3, s4]

theorem rotS_gen (h n : ℕ) (μ : A) (d : Cell) :
    rotS (gen h n μ d) = gen h n μ (rot d) := by
  have r1 : rot (d.1 + 1, d.2) = ((rot d).1 - 1, (rot d).2) :=
    Prod.ext (by simp only [rot]; ring) rfl
  have r2 : rot (d.1 - 1, d.2) = ((rot d).1 + 1, (rot d).2) :=
    Prod.ext (by simp only [rot]; ring) rfl
  have r3 : rot (d.1, d.2 + 1) = ((rot d).1, (rot d).2 - 1) :=
    Prod.ext rfl (by simp only [rot]; ring)
  have r4 : rot (d.1, d.2 - 1) = ((rot d).1, (rot d).2 + 1) :=
    Prod.ext rfl (by simp only [rot]; ring)
  simp only [gen, map_add, map_smul, rotS_sgl, r1, r2, r3, r4]
  module

theorem shS_gL (h n : ℕ) (μ : A) (z : Cell →₀ A) :
    shS h (gL h n μ z) = gL h n μ (shS h z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single d x => simp only [gL_single, shS_single, map_smul, shS_gen]

theorem rotS_gL (h n : ℕ) (μ : A) (z : Cell →₀ A) :
    rotS (gL h n μ z) = gL h n μ (rotS z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single d x => simp only [gL_single, rotS_single, map_smul, rotS_gen]

theorem sh_rot_sh (h : ℕ) (c : Cell) : Shift.sh h (rot (Shift.sh h c)) = rot c := by
  ext <;> simp only [Shift.sh, rot] <;> ring

theorem shS_rotS_shS (h : ℕ) (v : Cell →₀ A) : shS h (rotS (shS h v)) = rotS v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single d x => simp only [rotS_single, shS_single, sh_rot_sh]

theorem rho_shS (h : ℕ) (v : Cell →₀ A) : rho h (shS h v) = rho h v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single d x => simp only [rho_single, shS_single, Shift.mm_sh]

theorem rho_rotS_apply (h : ℕ) (v : Cell →₀ A) (m : ℤ) :
    rho h (rotS v) m = rho h v (-m) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]
  | single d x =>
    simp only [rho_single, rotS_single, mm_rot, Finsupp.single_apply]
    have : (-mm h d = m) ↔ (mm h d = -m) := by constructor <;> intro e <;> omega
    simp only [this]

/-! ### `Θ - 1` is injective -/

theorem shS_apply_sh (h : ℕ) (v : Cell →₀ A) (c : Cell) : shS h v (Shift.sh h c) = v c := by
  have hinj : Function.Injective (Shift.sh h) := by
    intro a b e
    simp only [Shift.sh, Prod.mk.injEq] at e
    exact Prod.ext (by omega) (by omega)
  exact Finsupp.mapDomain_apply_of_injective hinj v c

theorem eq_zero_of_shS_eq (h : ℕ) (v : Cell →₀ A) (hv : shS h v = v) : v = 0 := by
  by_contra hne
  have hs : v.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image v.support (fun c : Cell => c.2) hs
  have h1 : v (Shift.sh h c) ≠ 0 := by
    rw [← hv, shS_apply_sh]
    exact Finsupp.mem_support_iff.1 hc
  have h2 := hmax _ (Finsupp.mem_support_iff.2 h1)
  simp only [Shift.sh] at h2
  omega

/-! ### Kernel of the site sums -/

/-- `t`-fold shift, `t ∈ ℤ`. -/
def shz (h : ℕ) (t : ℤ) (c : Cell) : Cell := (c.1 + (2 * (h : ℤ) - 1) * t, c.2 + t)

theorem shz_succ (h : ℕ) (t : ℤ) (c : Cell) : shz h (t + 1) c = Shift.sh h (shz h t c) := by
  ext <;> simp only [Shift.sh, shz] <;> ring

theorem tele (h : ℕ) (d : Cell) (t : ℤ) :
    ∃ W : Cell →₀ A, Finsupp.single (shz h t d) 1 - Finsupp.single d 1 = shS h W - W ∧
      ∀ c ∈ W.support, ∃ k : ℤ, c = shz h k d := by
  induction t using Int.induction_on with
  | zero =>
    refine ⟨0, ?_, by simp⟩
    have : shz h 0 d = d := by ext <;> simp [shz]
    simp [this]
  | succ t ih =>
    obtain ⟨W, hW, hs⟩ := ih
    refine ⟨W + Finsupp.single (shz h t d) 1, ?_, ?_⟩
    · have e2 : shS h W = Finsupp.single (shz h t d) 1 - Finsupp.single d 1 + W := by
        rw [hW]; abel
      rw [map_add, shS_single, shz_succ, e2]
      abel
    · intro c hc
      rcases Finset.mem_union.1 (Finsupp.support_add hc) with h1 | h1
      · exact hs c h1
      · exact ⟨t, by simpa using (Finsupp.support_single_subset h1)⟩
  | pred t ih =>
    obtain ⟨W, hW, hs⟩ := ih
    refine ⟨W - Finsupp.single (shz h (-(t : ℤ) - 1) d) 1, ?_, ?_⟩
    · have e : Shift.sh h (shz h (-(t : ℤ) - 1) d) = shz h (-(t : ℤ)) d := by
        rw [← shz_succ]; congr 1; ring
      have e2 : shS h W = Finsupp.single (shz h (-(t : ℤ)) d) 1 - Finsupp.single d 1 + W := by
        rw [hW]; abel
      rw [map_sub, shS_single, e, e2]
      abel
    · intro c hc
      rcases Finset.mem_union.1 (Finsupp.support_sub hc) with h1 | h1
      · exact hs c h1
      · exact ⟨-(t : ℤ) - 1, by simpa using (Finsupp.support_single_subset h1)⟩

theorem isQS_shz (h n : ℕ) (k : ℤ) (d : Cell) (hd : IsQS h n d) : IsQS h n (shz h k d) := by
  obtain ⟨h1, h2⟩ := hd
  have em : mm h (shz h k d) = mm h d := by simp only [mm, shz]; ring
  have el : lvl (shz h k d) = lvl d + 2 * ((h : ℤ) * k) := by simp only [lvl, shz]; ring
  refine ⟨?_, ?_⟩
  · rw [el]; generalize (h : ℤ) * k = t; omega
  · simpa only [inStrip, em] using h2

theorem tele' (h : ℕ) (d : Cell) :
    ∃ W : Cell →₀ A,
      Finsupp.single d 1 - Finsupp.single ((mm h d - h, 0) : Cell) 1 = shS h W - W ∧
      ∀ n, IsQS h n d → ∀ c ∈ W.support, IsQS h n c := by
  obtain ⟨W, hW, hs⟩ := tele (A := A) h ((mm h d - h, 0) : Cell) d.2
  have e : shz h d.2 ((mm h d - h, 0) : Cell) = d := by
    ext <;> simp only [shz, mm] <;> ring
  rw [e] at hW
  refine ⟨W, hW, fun n hd c hc => ?_⟩
  obtain ⟨k, rfl⟩ := hs c hc
  have h0 : IsQS h n ((mm h d - h, 0) : Cell) := by
    have := isQS_shz h n (-d.2) d hd
    have e2 : shz h (-d.2) d = ((mm h d - h, 0) : Cell) := by
      ext <;> simp only [shz, mm] <;> ring
    rwa [e2] at this
  exact isQS_shz h n k _ h0

theorem ker_rho (h n : ℕ) (v : Cell →₀ A) (hv : ∀ c ∈ v.support, IsQS h n c) :
    ∃ w : Cell →₀ A, (∀ c ∈ w.support, IsQS h n c) ∧ v - sig h (rho h v) = shS h w - w := by
  choose W hW hs using fun d : Cell => tele' (A := A) h d
  refine ⟨Finsupp.linearCombination A W v, ?_, ?_⟩
  · intro c hc
    by_contra hcon
    apply Finsupp.mem_support_iff.1 hc
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    have : W d c = 0 := by
      by_contra h0
      exact hcon (hs d n (hv d hd) c (Finsupp.mem_support_iff.2 h0))
    simp [this]
  · have key : (LinearMap.id - (sig h).comp (rho h) : (Cell →₀ A) →ₗ[A] (Cell →₀ A)) =
        (shS h).comp (Finsupp.linearCombination A W) - Finsupp.linearCombination A W := by
      apply Finsupp.lhom_ext
      intro d x
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, rho_single,
        Finsupp.linearCombination_single, map_smul, ← smul_sub, ← hW d]
      simp [sig, smul_sub]
    exact LinearMap.congr_fun key v

/-! ### The cylinder matrix -/

/-- Entry of the cylinder matrix over `A`, rows and columns indexed by sites. -/
def bq (h n : ℕ) (μ : A) (m' m : ℤ) : A :=
  if |m| ≤ (n : ℤ) + h - 1 then
    ((if m = m' + 1 then 1 else 0) + (if m = m' - 1 then 1 else 0))
      + μ * ((if m = m' + (2 * (h : ℤ) - 1) then 1 else 0)
        + (if m = m' - (2 * (h : ℤ) - 1) then 1 else 0))
  else 0

theorem bq_neg (h n : ℕ) (μ : A) (m' m : ℤ) : bq h n μ (-m') (-m) = bq h n μ m' m := by
  have e1 : (-m = -m' + 1) ↔ (m = m' - 1) := by omega
  have e2 : (-m = -m' - 1) ↔ (m = m' + 1) := by omega
  have e3 : (-m = -m' + (2 * (h : ℤ) - 1)) ↔ (m = m' - (2 * (h : ℤ) - 1)) := by omega
  have e4 : (-m = -m' - (2 * (h : ℤ) - 1)) ↔ (m = m' + (2 * (h : ℤ) - 1)) := by omega
  simp only [bq, abs_neg, e1, e2, e3, e4]
  by_cases hm : |m| ≤ (n : ℤ) + h - 1
  · simp only [hm, ite_true]; ring
  · simp only [hm, ite_false]

theorem bq_zero_zero (h n : ℕ) (hh : 1 ≤ h) (μ : A) : bq h n μ 0 0 = 0 := by
  have e3 : ¬ ((0 : ℤ) = 0 + (2 * (h : ℤ) - 1)) := by have := hh; omega
  have e4 : ¬ ((0 : ℤ) = 0 - (2 * (h : ℤ) - 1)) := by omega
  simp only [bq, e3, e4, ite_false]
  simp

theorem rho_sgl_apply (h n : ℕ) (c : Cell) (m : ℤ) :
    rho h (sgl h n c : Cell →₀ A) m = if |m| ≤ (n : ℤ) + h - 1 ∧ m = mm h c then 1 else 0 := by
  by_cases hc : inStrip h n c
  · simp only [sgl, hc, ite_true, rho_single, Finsupp.single_apply]
    unfold inStrip at hc
    by_cases e : mm h c = m
    · subst e; simp [hc]
    · have : ¬ m = mm h c := fun e' => e e'.symm
      simp [e, this]
  · simp only [sgl, hc, ite_false, map_zero, Finsupp.zero_apply]
    unfold inStrip at hc
    symm; rw [ite_eq_right_iff]; rintro ⟨h1, rfl⟩; exact absurd h1 hc

theorem rho_gen_apply (h n : ℕ) (μ : A) (d : Cell) (m : ℤ) :
    rho h (gen h n μ d) m = bq h n μ (mm h d) m := by
  simp only [gen, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, rho_sgl_apply,
    smul_eq_mul, mm_right, mm_left, mm_up, mm_down, bq]
  by_cases hm : |m| ≤ (n : ℤ) + h - 1
  · simp only [hm, true_and, ite_true]; ring
  · simp [hm]

theorem rho_gL_apply (h n : ℕ) (μ : A) (z : Cell →₀ A) (m : ℤ) :
    rho h (gL h n μ z) m = (rho h z).sum fun m' x => x * bq h n μ m' m := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Finsupp.add_apply, hf, hg]
    rw [Finsupp.sum_add_index']
    · intro a; simp
    · intro a b c; ring
  | single d x =>
    rw [gL_single, map_smul, Finsupp.smul_apply, rho_gen_apply, rho_single,
      Finsupp.sum_single_index]
    · simp
    · simp

theorem Bcyl_eval (h n : ℕ) (hh : 1 ≤ h) (μ : A) (i : Fin (n + h - 1 + 1))
    (j : Fin (n + h - 1)) :
    aeval μ (Bcyl h n i j) = bq h n μ (siteQ h n i) (siteP h n j) := by
  have hj : |siteP h n j| ≤ (n : ℤ) + h - 1 := by
    rw [abs_le]; have := j.2; simp only [siteP]; omega
  simp only [Bcyl, Matrix.of_apply, bq, hj, ite_true, map_add, apply_ite (aeval μ), map_one,
    map_zero, aeval_X]
  generalize siteQ h n i = a
  generalize siteP h n j = b
  have k1 : (if a + 1 = b ∨ a - 1 = b then (1 : A) else 0) =
      (if b = a + 1 then 1 else 0) + (if b = a - 1 then 1 else 0) := by
    split_ifs <;> first | omega | simp
  have k2 : (if a + (2 * (h : ℤ) - 1) = b ∨ a - (2 * (h : ℤ) - 1) = b then μ else 0) =
      μ * ((if b = a + (2 * (h : ℤ) - 1) then 1 else 0)
        + (if b = a - (2 * (h : ℤ) - 1) then 1 else 0)) := by
    split_ifs <;> first | omega | simp
  rw [k1, k2]

/-- The folded matrix, indexed by sites. -/
def Fb (h n : ℕ) (μ : A) (m' m : ℤ) : A :=
  bq h n μ m' m + (if m = 0 then 0 else ((piS h n : ℤ) : A) * bq h n μ m' (-m))

theorem Fchi_eval (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (i j : Fin ((n + h) / 2)) :
    aeval μ (Fchi h n i j) =
      Fb h n μ ((n : ℤ) + h - 1 - 2 * ((i : ℕ) : ℤ)) ((n : ℤ) + h - 2 - 2 * ((j : ℕ) : ℤ)) := by
  have hi := i.2
  have hj := j.2
  have hj' : (j : ℕ) < n + h - 1 := by omega
  have q1 : siteQ h n (n + h - 1 - i) = (n : ℤ) + h - 1 - 2 * ((i : ℕ) : ℤ) := by
    simp only [siteQ]; omega
  have p1 : siteP h n (n + h - 1 - 1 - j) = (n : ℤ) + h - 2 - 2 * ((j : ℕ) : ℤ) := by
    simp only [siteP]; omega
  have p2 : siteP h n j = -((n : ℤ) + h - 2 - 2 * ((j : ℕ) : ℤ)) := by
    simp only [siteP]; omega
  have c0 : (2 * (j : ℕ) + 1 = n + h - 1) ↔ ((n : ℤ) + h - 2 - 2 * ((j : ℕ) : ℤ) = 0) := by
    omega
  simp only [Fchi, Matrix.of_apply, hj', dite_true, map_add, apply_ite (aeval μ), map_zero,
    map_mul, aeval_C, Bcyl_eval h n hh, q1, p1, p2, c0, Fb]
  simp

theorem sum_split3 (S : Finset ℤ) (hS : ∀ m ∈ S, -m ∈ S) (f : ℤ → A) :
    ∑ m ∈ S, f m = ∑ m ∈ S.filter (fun m => 0 < m), (f m + f (-m))
      + ∑ m ∈ S.filter (fun m => m = 0), f m := by
  have a1 := Finset.sum_filter_add_sum_filter_not S (fun m => 0 < m) f
  have a2 := Finset.sum_filter_add_sum_filter_not (S.filter (fun m => ¬ 0 < m))
    (fun m => m < 0) f
  have e1 : S.filter (fun m => ¬ 0 < m ∧ m < 0) = S.filter (fun m => m < 0) :=
    Finset.filter_congr (fun m _ => by omega)
  have e2 : S.filter (fun m => ¬ 0 < m ∧ ¬ m < 0) = S.filter (fun m => m = 0) :=
    Finset.filter_congr (fun m _ => by omega)
  have e3 : ∑ m ∈ S.filter (fun m => m < 0), f m =
      ∑ m ∈ S.filter (fun m => 0 < m), f (-m) := by
    refine Finset.sum_nbij' (fun m => -m) (fun m => -m) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hS m hm.1, by omega⟩
    · intro m hm; simp only [Finset.mem_filter] at hm ⊢; exact ⟨hS m hm.1, by omega⟩
    · intro m _; simp
    · intro m _; simp
    · intro m _; simp
  rw [Finset.filter_filter, Finset.filter_filter, e1, e2, e3] at a2
  rw [Finset.sum_add_distrib]
  linear_combination -a1 - a2

theorem core (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (c : ℤ →₀ A)
    (hsupp : ∀ m, c m ≠ 0 → |m| ≤ (n : ℤ) + h - 1 ∧ (m - ((n : ℤ) + h - 1)) % 2 = 0)
    (hker : ∀ m, (c.sum fun m' x => x * bq h n μ m' m) = 0) (m : ℤ) :
    aeval μ (chi h n) * (c m + ((piS h n : ℤ) : A) * c (-m)) = 0 := by
  classical
  have hππ : ((piS h n : ℤ) : A) * ((piS h n : ℤ) : A) = 1 := by
    rw [← Int.cast_mul, piS_sq, Int.cast_one]
  set S : Finset ℤ := (Finset.Icc (-((n : ℤ) + h - 1)) ((n : ℤ) + h - 1)).filter
    (fun m => (m - ((n : ℤ) + h - 1)) % 2 = 0) with hSdef
  have memS : ∀ m, m ∈ S ↔ (-((n : ℤ) + h - 1) ≤ m ∧ m ≤ (n : ℤ) + h - 1) ∧
      (m - ((n : ℤ) + h - 1)) % 2 = 0 := by
    intro m; simp [hSdef]
  have hSneg : ∀ m ∈ S, -m ∈ S := by
    intro m hm; rw [memS] at hm ⊢; omega
  have hc0 : ∀ m, m ∉ S → c m = 0 := by
    intro m hm; by_contra h0
    apply hm; rw [memS]
    obtain ⟨h1, h2⟩ := hsupp m h0
    exact ⟨abs_le.1 h1, h2⟩
  have hS : ∀ m, ∑ m' ∈ S, c m' * bq h n μ m' m = 0 := by
    intro m
    rw [← hker m]
    symm
    apply Finsupp.sum_of_support_subset
    · intro x hx; by_contra hx'; exact (Finsupp.mem_support_iff.1 hx) (hc0 x hx')
    · intro i _; simp
  have F1 : (1 + ((piS h n : ℤ) : A)) * c 0 = 0 := by
    rcases Nat.even_or_odd (n + h) with e | o
    · have : c 0 = 0 := by
        apply hc0; rw [memS]; rcases e with ⟨k, hk⟩; omega
      rw [this, mul_zero]
    · have : ((piS h n : ℤ) : A) = -1 := by unfold piS; rw [o.neg_one_pow]; simp
      rw [this]; ring
  have F2 : (0 - ((n : ℤ) + h - 2)) % 2 = 0 → ((piS h n : ℤ) : A) = 1 := by
    intro e
    have : Even (n + h) := by rw [Nat.even_iff]; omega
    unfold piS; rw [this.neg_one_pow]; simp
  have split : ∀ m, ∑ m' ∈ S.filter (fun m' => 0 < m'),
      (c m' * bq h n μ m' m + c (-m') * bq h n μ (-m') m) =
      - ∑ m' ∈ S.filter (fun m' => m' = 0), c m' * bq h n μ m' m := by
    intro m
    have := sum_split3 S hSneg (fun m' => c m' * bq h n μ m' m)
    rw [hS m] at this
    linear_combination -this
  have Zneg : ∀ m, ∑ m' ∈ S.filter (fun m' => m' = 0), c m' * bq h n μ m' (-m) =
      ∑ m' ∈ S.filter (fun m' => m' = 0), c m' * bq h n μ m' m := by
    intro m
    refine Finset.sum_congr rfl fun m' hm' => ?_
    have h0 : m' = 0 := (Finset.mem_filter.1 hm').2
    have := bq_neg h n μ 0 m
    rw [neg_zero] at this
    rw [h0, this]
  have Zπ : ∀ m, (1 + ((piS h n : ℤ) : A)) *
      ∑ m' ∈ S.filter (fun m' => m' = 0), c m' * bq h n μ m' m = 0 := by
    intro m; rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    have h0 : m' = 0 := (Finset.mem_filter.1 hm').2
    rw [h0, ← mul_assoc, F1, zero_mul]
  have Z0 : ∑ m' ∈ S.filter (fun m' => m' = 0), c m' * bq h n μ m' 0 = 0 := by
    refine Finset.sum_eq_zero fun m' hm' => ?_
    have h0 : m' = 0 := (Finset.mem_filter.1 hm').2
    rw [h0, bq_zero_zero h n hh, mul_zero]
  have T : ∀ m, (m - ((n : ℤ) + h - 2)) % 2 = 0 →
      ∑ m' ∈ S.filter (fun m' => 0 < m'),
        (c m' + ((piS h n : ℤ) : A) * c (-m')) * Fb h n μ m' m = 0 := by
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      have hp := F2 hm
      have := split 0
      rw [Z0, neg_zero] at this
      refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) this
      have e := bq_neg h n μ m' 0
      rw [neg_zero] at e
      simp only [Fb, ite_true, hp, e]; ring
    · have s1 := split m
      have s2 := split (-m)
      have e : ∑ m' ∈ S.filter (fun m' => 0 < m'),
            (c m' + ((piS h n : ℤ) : A) * c (-m')) * Fb h n μ m' m =
          ∑ m' ∈ S.filter (fun m' => 0 < m'),
            (c m' * bq h n μ m' m + c (-m') * bq h n μ (-m') m)
          + ((piS h n : ℤ) : A) * ∑ m' ∈ S.filter (fun m' => 0 < m'),
            (c m' * bq h n μ m' (-m) + c (-m') * bq h n μ (-m') (-m)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m' _ => ?_
        have e1 := bq_neg h n μ m' m
        have e2 := bq_neg h n μ m' (-m)
        rw [neg_neg] at e2
        simp only [Fb, hm0, ite_false, e1, e2]
        linear_combination (c (-m') * bq h n μ m' (-m)) * hππ
      rw [e, s1, s2, Zneg]
      linear_combination - Zπ m
  -- the matrix
  let v : Fin ((n + h) / 2) → A := fun i =>
    c ((n : ℤ) + h - 1 - 2 * ((i : ℕ) : ℤ))
      + ((piS h n : ℤ) : A) * c (-((n : ℤ) + h - 1 - 2 * ((i : ℕ) : ℤ)))
  let Fm : Matrix (Fin ((n + h) / 2)) (Fin ((n + h) / 2)) A := (Fchi h n).map (aeval μ)
  have hvF : Matrix.vecMul v Fm = 0 := by
    funext j
    have hj := j.2
    have hT := T ((n : ℤ) + h - 2 - 2 * ((j : ℕ) : ℤ)) (by omega)
    refine Eq.trans ?_ hT
    show ∑ i, v i * Fm i j = _
    refine Finset.sum_bij (fun i _ => (n : ℤ) + h - 1 - 2 * ((i : ℕ) : ℤ)) ?_ ?_ ?_ ?_
    · intro i _; have := i.2; rw [Finset.mem_filter, memS]; omega
    · intro i _ i' _ e; exact Fin.ext (by omega)
    · intro m' hm'
      rw [Finset.mem_filter, memS] at hm'
      refine ⟨⟨(((n : ℤ) + h - 1 - m') / 2).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
      show (n : ℤ) + h - 1 - 2 * (((((n : ℤ) + h - 1 - m') / 2).toNat : ℕ) : ℤ) = m'
      omega
    · intro i _
      simp only [v, Fm, Matrix.map_apply, Fchi_eval h n hh hn]
  have hdet : Fm.det = aeval μ (chi h n) := by
    simp only [Fm, chi]; rw [AlgHom.map_det]; rfl
  have hv : ∀ i, aeval μ (chi h n) * v i = 0 := by
    intro i
    have e : Matrix.vecMul (Matrix.vecMul v Fm) Fm.adjugate = 0 := by rw [hvF]; simp
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      hdet] at e
    simpa using congrFun e i
  have hpos : ∀ m ∈ S, 0 < m →
      aeval μ (chi h n) * (c m + ((piS h n : ℤ) : A) * c (-m)) = 0 := by
    intro m hm hpos
    rw [memS] at hm
    have e : (n : ℤ) + h - 1 - 2 * (((((n : ℤ) + h - 1 - m) / 2).toNat : ℕ) : ℤ) = m := by
      omega
    have := hv ⟨(((n : ℤ) + h - 1 - m) / 2).toNat, by omega⟩
    simp only [v] at this
    rwa [e] at this
  by_cases hm : m ∈ S
  · rcases lt_trichotomy m 0 with h1 | h1 | h1
    · have := hpos (-m) (hSneg m hm) (by omega)
      rw [neg_neg] at this
      linear_combination ((piS h n : ℤ) : A) * this - (aeval μ (chi h n) * c m) * hππ
    · subst h1; rw [neg_zero]; linear_combination aeval μ (chi h n) * F1
    · exact hpos m hm h1
  · rw [hc0 m hm, hc0 (-m) (fun h' => hm (by simpa using hSneg _ h'))]; ring

/-! ### Supports -/

/-- `v` vanishes outside `P`. -/
def SuppIn (P : Cell → Prop) (v : Cell →₀ A) : Prop := ∀ c, ¬ P c → v c = 0

theorem suppIn_iff (P : Cell → Prop) (v : Cell →₀ A) :
    SuppIn P v ↔ ∀ c ∈ v.support, P c :=
  ⟨fun H c hc => by_contra fun hP => Finsupp.mem_support_iff.1 hc (H c hP),
   fun H c hP => by_contra fun h0 => hP (H c (Finsupp.mem_support_iff.2 h0))⟩

theorem SuppIn.add {P : Cell → Prop} {v w : Cell →₀ A} (hv : SuppIn P v) (hw : SuppIn P w) :
    SuppIn P (v + w) := fun c hc => by simp [hv c hc, hw c hc]

theorem SuppIn.sub {P : Cell → Prop} {v w : Cell →₀ A} (hv : SuppIn P v) (hw : SuppIn P w) :
    SuppIn P (v - w) := fun c hc => by simp [hv c hc, hw c hc]

theorem SuppIn.neg {P : Cell → Prop} {v : Cell →₀ A} (hv : SuppIn P v) :
    SuppIn P (-v) := fun c hc => by simp [hv c hc]

theorem SuppIn.smul {P : Cell → Prop} {v : Cell →₀ A} (x : A) (hv : SuppIn P v) :
    SuppIn P (x • v) := fun c hc => by simp [hv c hc]

theorem suppIn_mapDomain (f : Cell → Cell) {P Q : Cell → Prop} (hPQ : ∀ c, P c → Q (f c))
    {v : Cell →₀ A} (hv : SuppIn P v) : SuppIn Q (Finsupp.mapDomain f v) := by
  rw [suppIn_iff] at hv ⊢
  intro c hc
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hc)
  exact hPQ d (hv d hd)

theorem isQS_rot (h n : ℕ) (c : Cell) (hc : IsQS h n c) : IsQS h n (rot c) := by
  obtain ⟨h1, h2⟩ := hc
  exact ⟨by rw [lvl_rot]; omega, (Shift.inStrip_rot h n c).2 h2⟩

theorem isPS_rot (h n : ℕ) (c : Cell) (hc : IsPS h n c) : IsPS h n (rot c) := by
  obtain ⟨h1, h2⟩ := hc
  exact ⟨by rw [lvl_rot]; omega, (Shift.inStrip_rot h n c).2 h2⟩

theorem isQS_sh (h n : ℕ) (c : Cell) (hc : IsQS h n c) : IsQS h n (Shift.sh h c) := by
  obtain ⟨h1, h2⟩ := hc
  exact ⟨by rw [Shift.lvl_sh]; omega, (Shift.inStrip_sh h n c).2 h2⟩

theorem suppIn_rotS_Q (h n : ℕ) {v : Cell →₀ A} (hv : SuppIn (IsQS h n) v) :
    SuppIn (IsQS h n) (rotS v) :=
  suppIn_mapDomain rot (isQS_rot h n) hv

theorem suppIn_rotS_P (h n : ℕ) {v : Cell →₀ A} (hv : SuppIn (IsPS h n) v) :
    SuppIn (IsPS h n) (rotS v) :=
  suppIn_mapDomain rot (isPS_rot h n) hv

theorem suppIn_shS_Q (h n : ℕ) {v : Cell →₀ A} (hv : SuppIn (IsQS h n) v) :
    SuppIn (IsQS h n) (shS h v) :=
  suppIn_mapDomain (Shift.sh h) (isQS_sh h n) hv

theorem suppIn_sgl (h n : ℕ) (c : Cell) (hc : (lvl c - n) % 2 = 0) :
    SuppIn (IsPS h n) (sgl h n c : Cell →₀ A) := by
  intro c' hc'
  unfold sgl
  split_ifs with hs
  · have : c ≠ c' := by rintro rfl; exact hc' ⟨hc, hs⟩
    simp [this]
  · rfl

theorem suppIn_gen (h n : ℕ) (μ : A) (d : Cell) (hd : IsQS h n d) :
    SuppIn (IsPS h n) (gen h n μ d) := by
  have h1 := hd.1
  simp only [lvl] at h1
  unfold gen
  refine ((suppIn_sgl h n _ ?_).add (suppIn_sgl h n _ ?_)).add
    (((suppIn_sgl h n _ ?_).add (suppIn_sgl h n _ ?_)).smul μ) <;>
  · simp only [lvl]; omega

theorem suppIn_gL (h n : ℕ) (μ : A) (w : Cell →₀ A) (hw : SuppIn (IsQS h n) w) :
    SuppIn (IsPS h n) (gL h n μ w) := by
  intro c hc
  rw [gL, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [Finsupp.smul_apply, suppIn_gen h n μ d ((suppIn_iff _ _).1 hw d hd) c hc, smul_zero]

theorem exists_z (h n : ℕ) (μ : A) (x : Cell →₀ A) (hx : x ∈ Grel h n μ) :
    ∃ z : Cell →₀ A, SuppIn (IsQS h n) z ∧ x = gL h n μ z := by
  unfold Grel at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    refine ⟨Finsupp.single d 1, ?_, by simp [gL_single]⟩
    intro c hc
    have : d ≠ c := by rintro rfl; exact hc hd
    simp [this]
  | zero => exact ⟨0, fun _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z1, h1, rfl⟩ := hx
    obtain ⟨z2, h2, rfl⟩ := hy
    exact ⟨z1 + z2, h1.add h2, by simp⟩
  | smul a x _ hx =>
    obtain ⟨z, h1, rfl⟩ := hx
    exact ⟨a • z, h1.smul a, by simp⟩

theorem gL_mem (h n : ℕ) (μ : A) (w : Cell →₀ A) (hw : SuppIn (IsQS h n) w) :
    gL h n μ w ∈ Grel h n μ := by
  rw [gL, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun d hd =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, (suppIn_iff _ _).1 hw d hd, rfl⟩)

theorem site_of_QS (h n : ℕ) (d : Cell) (hd : IsQS h n d) :
    |mm h d| ≤ (n : ℤ) + h - 1 ∧ (mm h d - ((n : ℤ) + h - 1)) % 2 = 0 := by
  obtain ⟨h1, h2⟩ := hd
  refine ⟨h2, ?_⟩
  have e : mm h d = lvl d + h - 2 * ((h : ℤ) * d.2) := by simp only [mm, lvl]; ring
  rw [e]
  generalize (h : ℤ) * d.2 = t
  omega

/-! ### The case `ε = 1` -/

theorem c1_plus (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (a : Cell →₀ A)
    (haP : SuppIn (IsPS h n) a) (haG : shS h a - a ∈ Grel h n μ) :
    ∃ y : Cell →₀ A, aeval μ (chi h n) • y = 0 ∧ SuppIn (IsPS h n) y ∧
      rotS a - ((piS h n : ℤ) : A) • a - y ∈ Grel h n μ := by
  obtain ⟨z, hzQ, hz⟩ := exists_z h n μ _ haG
  have hππ : ((piS h n : ℤ) : A) * ((piS h n : ℤ) : A) = 1 := by
    rw [← Int.cast_mul, piS_sq, Int.cast_one]
  have hker : ∀ m, ((rho h z).sum fun m' x => x * bq h n μ m' m) = 0 := by
    intro m
    rw [← rho_gL_apply, ← hz, map_sub, rho_shS, sub_self]; rfl
  have hsupp : ∀ m, rho h z m ≠ 0 →
      |m| ≤ (n : ℤ) + h - 1 ∧ (m - ((n : ℤ) + h - 1)) % 2 = 0 := by
    intro m hm
    have hm' : m ∈ (Finsupp.mapDomain (mm h) z).support := Finsupp.mem_support_iff.2 hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm')
    exact site_of_QS h n d ((suppIn_iff _ _).1 hzQ d hd)
  have hcore := core h n hh hn μ (rho h z) hsupp hker
  have hz2Q : SuppIn (IsQS h n) (-(shS h (rotS z)) - ((piS h n : ℤ) : A) • z) :=
    ((suppIn_shS_Q h n (suppIn_rotS_Q h n hzQ)).neg).sub (hzQ.smul _)
  have hρ : aeval μ (chi h n) • rho h (-(shS h (rotS z)) - ((piS h n : ℤ) : A) • z) = 0 := by
    ext m
    simp only [map_sub, map_neg, map_smul, rho_shS, Finsupp.smul_apply, Finsupp.sub_apply,
      Finsupp.neg_apply, rho_rotS_apply, smul_eq_mul, Finsupp.zero_apply]
    linear_combination (-((piS h n : ℤ) : A)) * hcore m
      + (aeval μ (chi h n) * rho h z (-m)) * hππ
  have hg2 : gL h n μ (-(shS h (rotS z)) - ((piS h n : ℤ) : A) • z) =
      shS h (rotS a - ((piS h n : ℤ) : A) • a) - (rotS a - ((piS h n : ℤ) : A) • a) := by
    simp only [map_sub, map_neg, map_smul, ← shS_gL, ← rotS_gL, ← hz, shS_rotS_shS]
    module
  obtain ⟨w, hwQ, hw⟩ := ker_rho h n _ ((suppIn_iff _ _).1 hz2Q)
  rw [← suppIn_iff] at hwQ
  refine ⟨rotS a - ((piS h n : ℤ) : A) • a - gL h n μ w, ?_, ?_, ?_⟩
  · apply eq_zero_of_shS_eq h
    have hh1 : sig h (rho h (-(shS h (rotS z)) - ((piS h n : ℤ) : A) • z)) =
        (-(shS h (rotS z)) - ((piS h n : ℤ) : A) • z) - (shS h w - w) := by
      rw [← hw]; abel
    have e1 : shS h (rotS a - ((piS h n : ℤ) : A) • a - gL h n μ w)
        - (rotS a - ((piS h n : ℤ) : A) • a - gL h n μ w) =
        gL h n μ (sig h (rho h (-(shS h (rotS z)) - ((piS h n : ℤ) : A) • z))) := by
      rw [hh1, map_sub (gL h n μ) _ (shS h w - w), hg2, map_sub (gL h n μ), ← shS_gL]
      simp only [map_sub]
      abel
    have e2 : aeval μ (chi h n) •
        gL h n μ (sig h (rho h (-(shS h (rotS z)) - ((piS h n : ℤ) : A) • z))) = 0 := by
      rw [← map_smul, ← map_smul, hρ, map_zero, map_zero]
    rw [map_smul, ← sub_eq_zero, ← smul_sub, e1, e2]
  · exact ((suppIn_rotS_P h n haP).sub (haP.smul _)).sub (suppIn_gL h n μ w hwQ)
  · have : rotS a - ((piS h n : ℤ) : A) • a
        - (rotS a - ((piS h n : ℤ) : A) • a - gL h n μ w) = gL h n μ w := by abel
    rw [this]; exact gL_mem h n μ w hwQ

/-! ### The twist -/

/-- The sign `(-1)^y`. -/
def sg (c : Cell) : A := if c.2 % 2 = 0 then 1 else -1

theorem sg_of_even (c : Cell) (hc : c.2 % 2 = 0) : (sg c : A) = 1 := ite_eq_left hc

theorem sg_of_odd (c : Cell) (hc : c.2 % 2 = 1) : (sg c : A) = -1 :=
  ite_eq_right (by omega)

theorem sg_mul_self (c : Cell) : (sg c : A) * sg c = 1 := by
  rcases Int.emod_two_eq_zero_or_one c.2 with e | e
  · rw [sg_of_even c e, mul_one]
  · rw [sg_of_odd c e]; ring

theorem sg_flip (c c' : Cell) (hcc : (c'.2 - c.2) % 2 = 1) : (sg c' : A) = -sg c := by
  rcases Int.emod_two_eq_zero_or_one c.2 with e | e
  · rw [sg_of_even c e, sg_of_odd c' (by omega)]
  · rw [sg_of_odd c e, sg_of_even c' (by omega), neg_neg]

theorem sg_sh (h : ℕ) (c : Cell) : (sg (Shift.sh h c) : A) = -sg c :=
  sg_flip _ _ (by simp only [Shift.sh]; omega)

theorem sg_rot (c : Cell) : (sg (rot c) : A) = -sg c :=
  sg_flip _ _ (by simp only [rot]; omega)

theorem sg_up (c : Cell) : (sg ((c.1, c.2 + 1) : Cell) : A) = -sg c :=
  sg_flip _ _ (by simp only; omega)

theorem sg_down (c : Cell) : (sg ((c.1, c.2 - 1) : Cell) : A) = -sg c :=
  sg_flip _ _ (by simp only; omega)

/-- The twist `e_c ↦ (-1)^y e_c`. -/
noncomputable def J : (Cell →₀ A) →ₗ[A] (Cell →₀ A) where
  toFun v := Finsupp.onFinset v.support (fun c => sg c * v c) (by
    intro c hc
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hc (by rw [h0, mul_zero]))
  map_add' := by intro v w; ext c; simp [mul_add]
  map_smul' := by intro x v; ext c; simp [mul_left_comm]

theorem J_apply (v : Cell →₀ A) (c : Cell) : J v c = sg c * v c := rfl

theorem J_single (c : Cell) (x : A) : J (Finsupp.single c x) = Finsupp.single c (sg c * x) := by
  ext c'
  rw [J_apply]
  simp only [Finsupp.single_apply]
  split_ifs with e
  · rw [e]
  · rw [mul_zero]

theorem J_J (v : Cell →₀ A) : J (J v) = v := by
  ext c; rw [J_apply, J_apply, ← mul_assoc, sg_mul_self, one_mul]

theorem J_shS (h : ℕ) (v : Cell →₀ A) : J (shS h v) = -(shS h (J v)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, neg_add]
  | single d x =>
    rw [shS_single, J_single, J_single, shS_single, sg_sh, neg_mul, Finsupp.single_neg]

theorem J_rotS (v : Cell →₀ A) : J (rotS v) = -(rotS (J v)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg, neg_add]
  | single d x =>
    rw [rotS_single, J_single, J_single, rotS_single, sg_rot, neg_mul, Finsupp.single_neg]

theorem J_sgl (h n : ℕ) (c : Cell) : J (sgl h n c : Cell →₀ A) = (sg c : A) • sgl h n c := by
  unfold sgl
  split_ifs
  · rw [J_single, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]
  · rw [map_zero, smul_zero]

theorem J_gen (h n : ℕ) (μ : A) (d : Cell) : J (gen h n μ d) = (sg d : A) • gen h n (-μ) d := by
  have e1 : (sg ((d.1 + 1, d.2) : Cell) : A) = sg d := rfl
  have e2 : (sg ((d.1 - 1, d.2) : Cell) : A) = sg d := rfl
  simp only [gen, map_add, map_smul, J_sgl, e1, e2, sg_up, sg_down]
  module

theorem J_Grel (h n : ℕ) (μ : A) (x : Cell →₀ A) (hx : x ∈ Grel h n μ) :
    J x ∈ Grel h n (-μ) := by
  unfold Grel at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    rw [J_gen]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, hd, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem suppIn_J {P : Cell → Prop} {v : Cell →₀ A} (hv : SuppIn P v) : SuppIn P (J v) :=
  fun c hc => by rw [J_apply, hv c hc, mul_zero]

end XPure

open XPure in
theorem c1_rot (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (a : Cell →₀ A) (ha : IsC1 h n μ (ε : A) a) :
    ∃ y : Cell →₀ A,
      Polynomial.aeval ((ε : A) * μ) (chi h n) • y = 0 ∧
      (∀ c ∈ y.support, IsPS h n c) ∧
      rotS a - ((ε * piS h n : ℤ) : A) • a - y ∈ Grel h n μ := by
  obtain ⟨haP, haG⟩ := ha
  rw [← suppIn_iff] at haP
  rcases hε with rfl | rfl
  · have haG' : shS h a - a ∈ Grel h n μ := by simpa using haG
    obtain ⟨y, h1, h2, h3⟩ := c1_plus h n hh hn μ a haP haG'
    exact ⟨y, by simpa using h1, (suppIn_iff _ _).1 h2, by simpa using h3⟩
  · have haG' : shS h a + a ∈ Grel h n μ := by simpa using haG
    have hG2 : shS h (J a) - J a ∈ Grel h n (-μ) := by
      have := J_Grel h n μ _ haG'
      rw [map_add, J_shS] at this
      have e : shS h (J a) - J a = -(-(shS h (J a)) + J a) := by abel
      rw [e]; exact Submodule.neg_mem _ this
    obtain ⟨y, h1, h2, h3⟩ := c1_plus h n hh hn (-μ) (J a) (suppIn_J haP) hG2
    refine ⟨-(J y), ?_, (suppIn_iff _ _).1 (suppIn_J h2).neg, ?_⟩
    · have : aeval (-μ) (chi h n) • J y = 0 := by rw [← map_smul, h1, map_zero]
      simpa using this
    · have := J_Grel h n (-μ) _ h3
      rw [neg_neg] at this
      simp only [map_sub, map_smul, J_rotS, J_J] at this
      have e : rotS a - (((-1 * piS h n : ℤ)) : A) • a - -(J y) =
          -(-(rotS a) - ((piS h n : ℤ) : A) • a - J y) := by
        push_cast; module
      rw [e]; exact Submodule.neg_mem _ this

end QPillow
