/-
Module S1: forward continuation in the strip (Lemmas 3.1-3.3 of `pillow/q-Kissen-Beweis.md`).
-/
import Mathebeweise.QPillow.Common2

open Polynomial

namespace QPillow

variable {A : Type*} [CommRing A]

/-! ### Coordinates of neighbours -/

theorem mm_right (h : ℕ) (x y : ℤ) : mm h (x + 1, y) = mm h (x, y) + 1 := by
  simp only [mm]; ring

theorem mm_left (h : ℕ) (x y : ℤ) : mm h (x - 1, y) = mm h (x, y) - 1 := by
  simp only [mm]; ring

theorem mm_up (h : ℕ) (x y : ℤ) : mm h (x, y + 1) = mm h (x, y) - (2 * h - 1) := by
  simp only [mm]; ring

theorem mm_down (h : ℕ) (x y : ℤ) : mm h (x, y - 1) = mm h (x, y) + (2 * h - 1) := by
  simp only [mm]; ring

theorem mm_sub_lvl (h : ℕ) (x y : ℤ) : mm h (x, y) - lvl (x, y) = h - 2 * (h * y) := by
  simp only [mm, lvl]; ring

theorem inStrip_iff (h n : ℕ) (c : Cell) :
    inStrip h n c ↔ -((n : ℤ) + h - 1) ≤ mm h c ∧ mm h c ≤ (n : ℤ) + h - 1 := by
  unfold inStrip; exact abs_le

theorem extS_eq_zero (h n : ℕ) (ψ : Cell → A) (c : Cell) (H : inStrip h n c → ψ c = 0) :
    extS h n ψ c = 0 := by
  unfold extS; split_ifs with h1
  · exact H h1
  · rfl

theorem extS_congr (h n : ℕ) (ψ ψ' : Cell → A) (c : Cell) (H : inStrip h n c → ψ c = ψ' c) :
    extS h n ψ c = extS h n ψ' c := by
  unfold extS; split_ifs with h1
  · exact H h1
  · rfl

theorem eqnAt_def (h n : ℕ) (μ : A) (ψ : Cell → A) (x y : ℤ) :
    eqnAt h n μ ψ (x, y) ↔
      extS h n ψ (x + 1, y) + extS h n ψ (x - 1, y)
        + μ * (extS h n ψ (x, y + 1) + extS h n ψ (x, y - 1)) = 0 := Iff.rfl

theorem eqnAt_sub (h n : ℕ) (μ : A) (ψ ψ' : Cell → A) (q : Cell)
    (h1 : eqnAt h n μ ψ q) (h2 : eqnAt h n μ ψ' q) :
    eqnAt h n μ (fun c => ψ c - ψ' c) q := by
  unfold eqnAt extS at *
  split_ifs at h1 h2 ⊢ <;> linear_combination h1 - h2

/-! ### Lemma 3.1, uniqueness -/

/-- One layer forward, using only the equations at the non-top cells. -/
theorem step_zero' (h n : ℕ) (hh : 1 ≤ h) (μ : A) (ψ : Cell → A) (s : ℤ)
    (hs : (s - n) % 2 = 1)
    (heq : ∀ q : Cell, lvl q = s → inStrip h n q → mm h q < (n : ℤ) + h - 1 → eqnAt h n μ ψ q)
    (h0 : ∀ c : Cell, lvl c = s - 1 → inStrip h n c → ψ c = 0) :
    ∀ c : Cell, lvl c = s + 1 → inStrip h n c → ψ c = 0 := by
  suffices H : ∀ t : ℕ, ∀ c : Cell, lvl c = s + 1 → inStrip h n c → mm h c + n + h < t →
      ψ c = 0 by
    intro c hc hst
    exact H (mm h c + n + h + 1).toNat c hc hst (by omega)
  intro t
  induction t with
  | zero =>
    intro c _ hst hlt
    rw [inStrip_iff] at hst
    omega
  | succ t ih =>
    rintro ⟨x, y⟩ hl hst hlt
    have hst' := (inStrip_iff h n _).1 hst
    have hpar := mm_sub_lvl h x y
    have hm2 : mm h (x, y) ≤ (n : ℤ) + h - 2 := by omega
    have hlq : lvl (x - 1, y) = s := by simp only [lvl] at hl ⊢; omega
    have hq := (eqnAt_def h n μ ψ (x - 1) y).1
      (heq (x - 1, y) hlq (by rw [inStrip_iff, mm_left]; omega) (by rw [mm_left]; omega))
    have e1 : extS h n ψ (x - 1 + 1, y) = ψ (x, y) := by
      rw [sub_add_cancel]; unfold extS; rw [ite_eq_left hst]
    have e2 : extS h n ψ (x - 1 - 1, y) = 0 :=
      extS_eq_zero _ _ _ _ (fun hc => h0 _ (by simp only [lvl] at hl ⊢; omega) hc)
    have e3 : extS h n ψ (x - 1, y + 1) = 0 :=
      extS_eq_zero _ _ _ _ (fun hc => ih _ (by simp only [lvl] at hl ⊢; omega) hc
        (by rw [mm_up, mm_left]; omega))
    have e4 : extS h n ψ (x - 1, y - 1) = 0 :=
      extS_eq_zero _ _ _ _ (fun hc => h0 _ (by simp only [lvl] at hl ⊢; omega) hc)
    rw [e1, e2, e3, e4] at hq
    simpa using hq

/-- Uniqueness part of Lemma 3.1: one layer forward. `s` is a Q-level. -/
theorem step_zero (h n : ℕ) (hh : 1 ≤ h) (μ : A) (ψ : Cell → A) (s : ℤ)
    (hs : (s - n) % 2 = 1)
    (heq : ∀ q : Cell, lvl q = s → inStrip h n q → eqnAt h n μ ψ q)
    (h0 : ∀ c : Cell, lvl c = s - 1 → inStrip h n c → ψ c = 0) :
    ∀ c : Cell, lvl c = s + 1 → inStrip h n c → ψ c = 0 :=
  step_zero' h n hh μ ψ s hs (fun q hq hst _ => heq q hq hst) h0

/-- Vanishing on level `-n` propagates up to level `M`. -/
theorem zero_upto (h n : ℕ) (hh : 1 ≤ h) (μ : A) (ψ : Cell → A) (M : ℤ)
    (heq : ∀ q : Cell, (lvl q - n) % 2 = 1 → inStrip h n q → -(n : ℤ) < lvl q → lvl q < M →
      mm h q < (n : ℤ) + h - 1 → eqnAt h n μ ψ q)
    (h0 : ∀ c : Cell, lvl c = -(n : ℤ) → inStrip h n c → ψ c = 0) :
    ∀ (k : ℕ) (c : Cell), lvl c = -(n : ℤ) + 2 * k → lvl c ≤ M → inStrip h n c → ψ c = 0 := by
  intro k
  induction k with
  | zero =>
    intro c hc _ hst
    exact h0 c (by simpa using hc) hst
  | succ k ih =>
    intro c hc hM hst
    refine step_zero' h n hh μ ψ (-(n : ℤ) + 2 * k + 1) (by omega) ?_ ?_ c
      (by rw [hc]; push_cast; ring) hst
    · intro q hq hstq hmq
      exact heq q (by omega) hstq (by omega) (by push_cast at hc; omega) hmq
    · intro c' hc' hst'
      exact ih c' (by omega) (by push_cast at hc; omega) hst'

/-- A forward solution vanishing on the pillow vanishes on the whole forward half strip. -/
theorem fwd_unique (h n : ℕ) (hh : 1 ≤ h) (μ : A) (ψ : Cell → A)
    (hψ : IsFwd h n μ ψ) (h0 : ∀ c ∈ Pcells h n, ψ c = 0) :
    ∀ c : Cell, (lvl c - n) % 2 = 0 → inStrip h n c → -(n : ℤ) ≤ lvl c → ψ c = 0 := by
  intro c hpar hst hlow
  obtain ⟨k, hk⟩ : ∃ k : ℕ, lvl c = -(n : ℤ) + 2 * k := ⟨((lvl c + n) / 2).toNat, by omega⟩
  refine zero_upto h n hh μ ψ (lvl c) ?_ ?_ k c hk le_rfl hst
  · intro q hq hstq hlq _ _
    exact hψ q hq hstq hlq
  · intro c' hc' hst'
    apply h0
    simp only [Pcells, Finset.mem_filter]
    refine ⟨(mem_region_iff h n hh c').2 ⟨?_, hst'⟩, by omega⟩
    rw [hc', abs_neg, Nat.abs_cast]

/-! ### The layer step in the coordinate `m` -/

/-- Recursion in `m` (steps of `2h`) with fuel. -/
def auxF (h n : ℕ) (μ : A) (g : ℤ → A) : ℕ → ℤ → A
  | 0, _ => 0
  | t + 1, m =>
    if -((n : ℤ) + h - 1) ≤ m then
      -g (m - 2) - μ * g (m + 2 * h - 2) - μ * auxF h n μ g t (m - 2 * h)
    else 0

theorem auxF_low (h n : ℕ) (μ : A) (g : ℤ → A) (t : ℕ) (m : ℤ)
    (hm : m < -((n : ℤ) + h - 1)) : auxF h n μ g t m = 0 := by
  cases t with
  | zero => rfl
  | succ t => simp only [auxF]; rw [ite_eq_right (by omega)]

theorem auxF_fuel (h n : ℕ) (hh : 1 ≤ h) (μ : A) (g : ℤ → A) :
    ∀ (t t' : ℕ) (m : ℤ), m + n + h ≤ t → m + n + h ≤ t' →
      auxF h n μ g t m = auxF h n μ g t' m := by
  intro t
  induction t with
  | zero =>
    intro t' m h1 _
    rw [auxF_low h n μ g _ m (by omega), auxF_low h n μ g _ m (by omega)]
  | succ t ih =>
    intro t' m h1 h2
    cases t' with
    | zero => rw [auxF_low h n μ g _ m (by omega), auxF_low h n μ g _ m (by omega)]
    | succ t' =>
      simp only [auxF]
      split_ifs with hm
      · rw [ih t' (m - 2 * h) (by omega) (by omega)]
      · rfl

/-- The next layer (as a function of `m`) from the previous one. -/
def stepP (h n : ℕ) (μ : A) (g : ℤ → A) (m : ℤ) : A :=
  if m ≤ (n : ℤ) + h - 1 then auxF h n μ g (m + n + h).toNat m else 0

theorem stepP_eq (h n : ℕ) (hh : 1 ≤ h) (μ : A) (g : ℤ → A) (m : ℤ)
    (h1 : -((n : ℤ) + h - 1) ≤ m) (h2 : m ≤ (n : ℤ) + h - 1) :
    stepP h n μ g m = -g (m - 2) - μ * g (m + 2 * h - 2) - μ * stepP h n μ g (m - 2 * h) := by
  unfold stepP
  rw [ite_eq_left h2, ite_eq_left (by omega)]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (m + n + h).toNat = t + 1 := ⟨(m + n + h).toNat - 1, by omega⟩
  rw [ht]
  simp only [auxF]
  rw [ite_eq_left h1, auxF_fuel h n hh μ g t (m - 2 * h + n + h).toNat (m - 2 * h) (by omega) (by omega)]

theorem stepP_out (h n : ℕ) (μ : A) (g : ℤ → A) (m : ℤ)
    (hm : ¬(-((n : ℤ) + h - 1) ≤ m ∧ m ≤ (n : ℤ) + h - 1)) : stepP h n μ g m = 0 := by
  unfold stepP; split_ifs with h2
  · exact auxF_low _ _ _ _ _ _ (by omega)
  · rfl

theorem auxF_add (h n : ℕ) (μ : A) (g1 g2 : ℤ → A) : ∀ (t : ℕ) (m : ℤ),
    auxF h n μ (g1 + g2) t m = auxF h n μ g1 t m + auxF h n μ g2 t m := by
  intro t
  induction t with
  | zero => intro m; simp [auxF]
  | succ t ih => intro m; simp only [auxF, ih, Pi.add_apply]; split_ifs <;> ring

theorem auxF_smul (h n : ℕ) (μ : A) (a : A) (g : ℤ → A) : ∀ (t : ℕ) (m : ℤ),
    auxF h n μ (a • g) t m = a * auxF h n μ g t m := by
  intro t
  induction t with
  | zero => intro m; simp [auxF]
  | succ t ih =>
    intro m; simp only [auxF, ih, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- The layer step as a linear map. -/
def stepL (h n : ℕ) (μ : A) : (ℤ → A) →ₗ[A] (ℤ → A) where
  toFun g := stepP h n μ g
  map_add' g1 g2 := by
    funext m; simp only [stepP, auxF_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' a g := by
    funext m
    simp only [stepP, auxF_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem stepL_pow_succ (h n : ℕ) (μ : A) (k : ℕ) (g : ℤ → A) :
    ((stepL h n μ) ^ (k + 1)) g = stepP h n μ (((stepL h n μ) ^ k) g) := by
  rw [pow_succ']; rfl

/-- `g` is supported on the `m` in the strip with `m ≡ r (mod 2h)`. -/
def IsCls (h n : ℕ) (r : ℤ) (g : ℤ → A) : Prop :=
  ∀ m : ℤ, ¬(-((n : ℤ) + h - 1) ≤ m ∧ m ≤ (n : ℤ) + h - 1 ∧ (m - r) % (2 * (h : ℤ)) = 0) →
    g m = 0

theorem auxF_cls (h n : ℕ) (μ : A) (g : ℤ → A) (r : ℤ) (hg : IsCls h n r g) :
    ∀ (t : ℕ) (m : ℤ), (m - (r + 2)) % (2 * (h : ℤ)) ≠ 0 → auxF h n μ g t m = 0 := by
  intro t
  induction t with
  | zero => intro m _; rfl
  | succ t ih =>
    intro m hm
    have a1 : g (m - 2) = 0 := hg _ (by
      rintro ⟨_, _, h3⟩; apply hm
      rwa [show m - (r + 2) = m - 2 - r by ring])
    have a2 : g (m + 2 * h - 2) = 0 := hg _ (by
      rintro ⟨_, _, h3⟩; apply hm
      rw [show m + 2 * (h : ℤ) - 2 - r = (m - (r + 2)) + 2 * h by ring, Int.add_emod_right] at h3
      exact h3)
    have a3 : auxF h n μ g t (m - 2 * h) = 0 := ih _ (by
      rw [show m - 2 * (h : ℤ) - (r + 2) = (m - (r + 2)) - 2 * h by ring, Int.sub_emod_right]
      exact hm)
    simp only [auxF]
    split_ifs
    · rw [a1, a2, a3]; simp
    · rfl

theorem stepP_cls (h n : ℕ) (μ : A) (g : ℤ → A) (r : ℤ) (hg : IsCls h n r g) :
    IsCls h n (r + 2) (stepP h n μ g) := by
  intro m hm
  by_cases hs : -((n : ℤ) + h - 1) ≤ m ∧ m ≤ (n : ℤ) + h - 1
  · unfold stepP
    rw [ite_eq_left hs.2]
    exact auxF_cls h n μ g r hg _ _ (fun h3 => hm ⟨hs.1, hs.2, h3⟩)
  · exact stepP_out h n μ g m hs

theorem pow_cls (h n : ℕ) (μ : A) (g : ℤ → A) (r : ℤ) (hg : IsCls h n r g) :
    ∀ k : ℕ, IsCls h n (r + 2 * k) (((stepL h n μ) ^ k) g) := by
  intro k
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [stepL_pow_succ]
    have := stepP_cls h n μ _ _ ih
    rwa [show r + 2 * ((k + 1 : ℕ) : ℤ) = r + 2 * k + 2 by push_cast; ring]

theorem pow_supp (h n : ℕ) (μ : A) (g : ℤ → A) (r : ℤ) (hg : IsCls h n r g) (k : ℕ) (m : ℤ)
    (hm : ¬(-((n : ℤ) + h - 1) ≤ m ∧ m ≤ (n : ℤ) + h - 1)) :
    ((stepL h n μ) ^ k) g m = 0 :=
  pow_cls h n μ g r hg k m (fun h3 => hm ⟨h3.1, h3.2.1⟩)

theorem cls_shift (h n : ℕ) (r : ℤ) (g : ℤ → A) (hg : IsCls h n (r + 2 * h) g) :
    IsCls h n r g := by
  intro m hm
  apply hg
  rintro ⟨a, b, c⟩
  apply hm
  refine ⟨a, b, ?_⟩
  rw [show m - (r + 2 * (h : ℤ)) = m - r - 2 * h by ring, Int.sub_emod_right] at c
  exact c

/-! ### Initial values on level `-n` -/

/-- Initial values `v` (on the cells of level `-n`) as a layer. -/
def emb (h n K : ℕ) : (Fin K → A) →ₗ[A] (ℤ → A) where
  toFun v m := ∑ j : Fin K, if m = (h : ℤ) - n + 2 * h * (j : ℕ) then v j else 0
  map_add' v w := by
    funext m
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  map_smul' a v := by
    funext m
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

/-- Restriction of a layer to the sites of level `-n`. -/
def res (h n K : ℕ) : (ℤ → A) →ₗ[A] (Fin K → A) where
  toFun g j := g ((h : ℤ) - n + 2 * h * (j : ℕ))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem emb_base (h n K : ℕ) (hh : 1 ≤ h) (v : Fin K → A) (j : Fin K) :
    emb h n K v ((h : ℤ) - n + 2 * h * (j : ℕ)) = v j := by
  show (∑ i : Fin K, if (h : ℤ) - n + 2 * h * (j : ℕ) = (h : ℤ) - n + 2 * h * (i : ℕ)
    then v i else 0) = v j
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [ite_eq_right]
    intro he
    apply hij
    have h1 : (h : ℤ) * ((j : ℕ) : ℤ) = h * ((i : ℕ) : ℤ) := by linarith
    have hpos : (h : ℤ) ≠ 0 := by omega
    have h2 := mul_left_cancel₀ hpos h1
    exact Fin.ext (by exact_mod_cast h2.symm)
  · simp

theorem base_in (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (j : Fin ((n - 1) / h + 1)) :
    -((n : ℤ) + h - 1) ≤ (h : ℤ) - n + 2 * h * (j : ℕ) ∧
      (h : ℤ) - n + 2 * h * (j : ℕ) ≤ (n : ℤ) + h - 1 := by
  have h3 : (j : ℕ) * h ≤ n - 1 :=
    le_trans (Nat.mul_le_mul_right h (Nat.lt_succ_iff.1 j.2)) (Nat.div_mul_le_self (n - 1) h)
  have h4 : (h : ℤ) * ((j : ℕ) : ℤ) ≤ n - 1 := by
    have h5 : (((j : ℕ) * h : ℕ) : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by exact_mod_cast h3
    rw [Nat.cast_sub hn] at h5
    push_cast at h5
    linarith
  have h6 : (0 : ℤ) ≤ (h : ℤ) * ((j : ℕ) : ℤ) := by positivity
  have h7 : (1 : ℤ) ≤ h := by exact_mod_cast hh
  constructor <;> linarith

theorem emb_cls (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (v : Fin ((n - 1) / h + 1) → A) :
    IsCls h n ((h : ℤ) - n) (emb h n ((n - 1) / h + 1) v) := by
  intro m hm
  show (∑ j : Fin ((n - 1) / h + 1), if m = (h : ℤ) - n + 2 * h * (j : ℕ) then v j else 0) = 0
  apply Finset.sum_eq_zero
  intro j _
  rw [ite_eq_right]
  rintro rfl
  apply hm
  refine ⟨(base_in h n hh hn j).1, (base_in h n hh hn j).2, ?_⟩
  rw [show (h : ℤ) - n + 2 * h * (j : ℕ) - ((h : ℤ) - n) = ((j : ℕ) : ℤ) * (2 * h) by ring]
  exact Int.mul_emod_left _ _

theorem cls_exists (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (m : ℤ)
    (h1 : -((n : ℤ) + h - 1) ≤ m) (h2 : m ≤ (n : ℤ) + h - 1)
    (h3 : (m - ((h : ℤ) - n)) % (2 * (h : ℤ)) = 0) :
    ∃ j : Fin ((n - 1) / h + 1), m = (h : ℤ) - n + 2 * h * (j : ℕ) := by
  obtain ⟨d, hd⟩ := Int.dvd_of_emod_eq_zero h3
  have hd' : m - ((h : ℤ) - n) = 2 * ((h : ℤ) * d) := by rw [hd]; ring
  have h7 : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hd0 : 0 ≤ d := by
    by_contra hneg
    push Not at hneg
    have h8 : (h : ℤ) * d ≤ h * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by positivity)
    linarith
  have hd1 : (h : ℤ) * d ≤ n - 1 := by omega
  lift d to ℕ using hd0
  have h9 : d * h ≤ n - 1 := by
    zify [hn]
    linarith
  have h10 : d ≤ (n - 1) / h := (Nat.le_div_iff_mul_le (by omega)).2 h9
  refine ⟨⟨d, by omega⟩, ?_⟩
  show m = (h : ℤ) - n + 2 * h * (d : ℤ)
  linarith

theorem emb_res (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (g : ℤ → A)
    (hg : IsCls h n ((h : ℤ) - n) g) :
    emb h n ((n - 1) / h + 1) (res h n ((n - 1) / h + 1) g) = g := by
  funext m
  by_cases hm : -((n : ℤ) + h - 1) ≤ m ∧ m ≤ (n : ℤ) + h - 1 ∧
      (m - ((h : ℤ) - n)) % (2 * (h : ℤ)) = 0
  · obtain ⟨j, rfl⟩ := cls_exists h n hh hn m hm.1 hm.2.1 hm.2.2
    rw [emb_base h n _ hh]
    rfl
  · rw [hg m hm]
    exact emb_cls h n hh hn _ m hm

/-! ### The forward extension as a function on cells -/

/-- The top boundary functional. -/
def lam (h n : ℕ) (μ : A) : (ℤ → A) →ₗ[A] A :=
  LinearMap.proj ((n : ℤ) + h - 1 - 1) +
    μ • (LinearMap.proj ((n : ℤ) + h - 1 - (2 * h - 1))).comp (stepL h n μ)

theorem lam_apply (h n : ℕ) (μ : A) (g : ℤ → A) :
    lam h n μ g = g ((n : ℤ) + h - 1 - 1) + μ * stepP h n μ g ((n : ℤ) + h - 1 - (2 * h - 1)) :=
  rfl

/-- The function on cells with layers `S^k g0`. -/
def psiOf (h n : ℕ) (μ : A) (g0 : ℤ → A) (c : Cell) : A :=
  ((stepL h n μ) ^ ((lvl c + n) / 2).toNat) g0 (mm h c)

theorem extS_psi (h n : ℕ) (μ : A) (g0 : ℤ → A) (r : ℤ) (hg : IsCls h n r g0) (c : Cell) :
    extS h n (psiOf h n μ g0) c = psiOf h n μ g0 c := by
  unfold extS
  split_ifs with h1
  · rfl
  · symm
    exact pow_supp h n μ g0 r hg _ _ (fun h2 => h1 ((inStrip_iff _ _ _).2 h2))

theorem bridge (h n : ℕ) (μ : A) (g0 : ℤ → A) (r : ℤ) (hg : IsCls h n r g0)
    (x y : ℤ) (k : ℕ) (hl : lvl (x, y) = -(n : ℤ) + 2 * k + 1) :
    eqnAt h n μ (psiOf h n μ g0) (x, y) ↔
      ((stepL h n μ) ^ (k + 1)) g0 (mm h (x, y) + 1) + ((stepL h n μ) ^ k) g0 (mm h (x, y) - 1)
        + μ * (((stepL h n μ) ^ (k + 1)) g0 (mm h (x, y) - (2 * h - 1))
          + ((stepL h n μ) ^ k) g0 (mm h (x, y) + (2 * h - 1))) = 0 := by
  rw [eqnAt_def]
  simp only [extS_psi h n μ g0 r hg]
  unfold psiOf
  rw [mm_right, mm_left, mm_up, mm_down]
  have i1 : ((lvl (x + 1, y) + n) / 2).toNat = k + 1 := by simp only [lvl] at hl ⊢; omega
  have i2 : ((lvl (x - 1, y) + n) / 2).toNat = k := by simp only [lvl] at hl ⊢; omega
  have i3 : ((lvl (x, y + 1) + n) / 2).toNat = k + 1 := by simp only [lvl] at hl ⊢; omega
  have i4 : ((lvl (x, y - 1) + n) / 2).toNat = k := by simp only [lvl] at hl ⊢; omega
  rw [i1, i2, i3, i4]

/-- The equation at a non-top cell holds by construction. -/
theorem psi_eqn (h n : ℕ) (hh : 1 ≤ h) (μ : A) (g0 : ℤ → A) (r : ℤ) (hg : IsCls h n r g0)
    (x y : ℤ) (k : ℕ) (hl : lvl (x, y) = -(n : ℤ) + 2 * k + 1) (hst : inStrip h n (x, y))
    (hm : mm h (x, y) < (n : ℤ) + h - 1) :
    eqnAt h n μ (psiOf h n μ g0) (x, y) := by
  rw [bridge h n μ g0 r hg x y k hl]
  rw [inStrip_iff] at hst
  rw [stepL_pow_succ, stepP_eq h n hh μ _ (mm h (x, y) + 1) (by omega) (by omega)]
  rw [show mm h (x, y) + 1 - 2 = mm h (x, y) - 1 by ring,
    show mm h (x, y) + 1 + 2 * (h : ℤ) - 2 = mm h (x, y) + (2 * h - 1) by ring,
    show mm h (x, y) + 1 - 2 * (h : ℤ) = mm h (x, y) - (2 * h - 1) by ring]
  ring

/-- The equation at a top cell is the top boundary functional. -/
theorem psi_top (h n : ℕ) (hh : 1 ≤ h) (μ : A) (g0 : ℤ → A) (r : ℤ) (hg : IsCls h n r g0)
    (x y : ℤ) (k : ℕ) (hl : lvl (x, y) = -(n : ℤ) + 2 * k + 1)
    (hm : mm h (x, y) = (n : ℤ) + h - 1) :
    eqnAt h n μ (psiOf h n μ g0) (x, y) ↔ lam h n μ (((stepL h n μ) ^ k) g0) = 0 := by
  rw [bridge h n μ g0 r hg x y k hl, hm, lam_apply, ← stepL_pow_succ,
    pow_supp h n μ g0 r hg (k + 1) ((n : ℤ) + h - 1 + 1) (by omega),
    pow_supp h n μ g0 r hg k ((n : ℤ) + h - 1 + (2 * h - 1)) (by omega)]
  simp

/-! ### Agreement with the kernel function on the pillow -/

theorem ker_eqn (h n : ℕ) (hh : 1 ≤ h) (μ : A) (φ : Cell → A) (hφ : φ ∈ kerSub h n μ)
    (q : Cell) (hq : q ∈ Qcells h n) : eqnAt h n μ (ext0 h n φ) q := by
  have e : ∀ c, extS h n (ext0 h n φ) c = ext0 h n φ c := by
    intro c
    unfold extS
    split_ifs with h1
    · rfl
    · unfold ext0
      rw [ite_eq_right]
      intro hc
      exact h1 ((mem_region_iff h n hh c).1 hc).2
  unfold eqnAt
  simp only [e]
  exact hφ.2 q hq

/-- The initial values of `φ` on level `-n`. -/
def initV (h n K : ℕ) (φ : Cell → A) : Fin K → A :=
  fun j => ext0 h n φ (-(n : ℤ) + (j : ℕ), -((j : ℕ) : ℤ))

theorem psi_init (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : Cell → A) (c : Cell)
    (hl : lvl c = -(n : ℤ)) (hst : inStrip h n c) :
    psiOf h n μ (emb h n ((n - 1) / h + 1) (initV h n ((n - 1) / h + 1) φ)) c = ext0 h n φ c := by
  obtain ⟨x, y⟩ := c
  rw [inStrip_iff] at hst
  have hpar := mm_sub_lvl h x y
  have hmod : (mm h (x, y) - ((h : ℤ) - n)) % (2 * (h : ℤ)) = 0 := by
    rw [show mm h (x, y) - ((h : ℤ) - n) = (-y) * (2 * h) by rw [hl] at hpar; linarith]
    exact Int.mul_emod_left _ _
  obtain ⟨j, hj⟩ := cls_exists h n hh hn _ hst.1 hst.2 hmod
  have hy : y = -((j : ℕ) : ℤ) := by
    have h1 : (h : ℤ) * (y + ((j : ℕ) : ℤ)) = 0 := by rw [hl] at hpar; linarith
    have hpos : (h : ℤ) ≠ 0 := by omega
    have := (mul_eq_zero.1 h1).resolve_left hpos
    linarith
  have hx : x = -(n : ℤ) + ((j : ℕ) : ℤ) := by simp only [lvl] at hl; linarith
  have i0 : ((lvl (x, y) + n) / 2).toNat = 0 := by omega
  unfold psiOf
  rw [i0, pow_zero, hj]
  show emb h n _ _ _ = _
  rw [emb_base h n _ hh, hx, hy]
  rfl

theorem psi_agree (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : Cell → A)
    (hφ : φ ∈ kerSub h n μ) (c : Cell) (hpar : (lvl c - n) % 2 = 0) (hlow : -(n : ℤ) ≤ lvl c)
    (hup : lvl c ≤ n) (hst : inStrip h n c) :
    psiOf h n μ (emb h n ((n - 1) / h + 1) (initV h n ((n - 1) / h + 1) φ)) c = ext0 h n φ c := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, lvl c = -(n : ℤ) + 2 * k := ⟨((lvl c + n) / 2).toNat, by omega⟩
  have hcls := emb_cls h n hh hn (initV h n ((n - 1) / h + 1) φ)
  have key := zero_upto h n hh μ
    (fun c => psiOf h n μ (emb h n ((n - 1) / h + 1) (initV h n ((n - 1) / h + 1) φ)) c
      - ext0 h n φ c) n ?_ ?_ k c hk hup hst
  · exact sub_eq_zero.1 key
  · rintro ⟨x, y⟩ hq hstq hlq huq hmq
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, lvl (x, y) = -(n : ℤ) + 2 * k' + 1 :=
      ⟨((lvl (x, y) + n - 1) / 2).toNat, by omega⟩
    refine eqnAt_sub h n μ _ _ _ (psi_eqn h n hh μ _ _ hcls x y k' hk' hstq hmq)
      (ker_eqn h n hh μ φ hφ _ ?_)
    simp only [Qcells, Finset.mem_filter]
    exact ⟨(mem_region_iff h n hh _).2 ⟨abs_le.2 ⟨by omega, by omega⟩, hstq⟩, hq⟩
  · intro c' hc' hst'
    exact sub_eq_zero.2 (psi_init h n hh hn μ φ c' hc' hst')

/-- At a top boundary cell of the pillow the top functional vanishes. -/
theorem top_in (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : Cell → A)
    (hφ : φ ∈ kerSub h n μ) (x y : ℤ) (k : ℕ) (hl : lvl (x, y) = -(n : ℤ) + 2 * k + 1)
    (hle : lvl (x, y) ≤ (n : ℤ) - 1) (hm : mm h (x, y) = (n : ℤ) + h - 1) :
    lam h n μ (((stepL h n μ) ^ k)
      (emb h n ((n - 1) / h + 1) (initV h n ((n - 1) / h + 1) φ))) = 0 := by
  have hcls := emb_cls h n hh hn (initV h n ((n - 1) / h + 1) φ)
  have hst : inStrip h n (x, y) := by rw [inStrip_iff, hm]; constructor <;> omega
  have hQ : (x, y) ∈ Qcells h n := by
    simp only [Qcells, Finset.mem_filter]
    exact ⟨(mem_region_iff h n hh _).2 ⟨abs_le.2 ⟨by omega, by omega⟩, hst⟩, by omega⟩
  have eq1 := (eqnAt_def h n μ _ x y).1 (ker_eqn h n hh μ φ hφ _ hQ)
  have F2 := psi_agree h n hh hn μ φ hφ
  refine (psi_top h n hh μ _ _ hcls x y k hl hm).1 ?_
  rw [eqnAt_def,
    extS_congr h n _ (ext0 h n φ) (x + 1, y) (fun hc => F2 _
      (by simp only [lvl] at hl hle ⊢; omega) (by simp only [lvl] at hl hle ⊢; omega)
      (by simp only [lvl] at hl hle ⊢; omega) hc),
    extS_congr h n _ (ext0 h n φ) (x - 1, y) (fun hc => F2 _
      (by simp only [lvl] at hl hle ⊢; omega) (by simp only [lvl] at hl hle ⊢; omega)
      (by simp only [lvl] at hl hle ⊢; omega) hc),
    extS_congr h n _ (ext0 h n φ) (x, y + 1) (fun hc => F2 _
      (by simp only [lvl] at hl hle ⊢; omega) (by simp only [lvl] at hl hle ⊢; omega)
      (by simp only [lvl] at hl hle ⊢; omega) hc),
    extS_congr h n _ (ext0 h n φ) (x, y - 1) (fun hc => F2 _
      (by simp only [lvl] at hl hle ⊢; omega) (by simp only [lvl] at hl hle ⊢; omega)
      (by simp only [lvl] at hl hle ⊢; omega) hc)]
  exact eq1

/-! ### Cayley-Hamilton -/

theorem ch_vanish {K : ℕ} (P : Module.End A (Fin K → A)) (ℓ : (Fin K → A) →ₗ[A] A)
    (v : Fin K → A) (H : ∀ j < K, ℓ ((P ^ j) v) = 0) : ∀ j, ℓ ((P ^ j) v) = 0 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intro j; exact Subsingleton.elim _ _
  have hmon : P.charpoly.Monic := LinearMap.charpoly_monic P
  have hdeg : P.charpoly.natDegree = K := by
    rw [LinearMap.charpoly_natDegree, Module.finrank_fin_fun]
  have hch := LinearMap.aeval_self_charpoly P
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at hch
  have hlead : P.charpoly.coeff K = 1 := by
    have h5 := hmon.coeff_natDegree
    rwa [hdeg] at h5
  rw [hlead, one_smul] at hch
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hj : j < K
    · exact H j hj
    · obtain ⟨t, rfl⟩ : ∃ t, j = K + t := ⟨j - K, by omega⟩
      have h1 : P ^ (K + t) = -(∑ i ∈ Finset.range K, P.charpoly.coeff i • P ^ (i + t)) := by
        have h2 := congrArg (fun f => f * P ^ t) hch
        simp only [add_mul, Finset.sum_mul, smul_mul_assoc, ← pow_add, zero_mul] at h2
        exact eq_neg_of_add_eq_zero_right h2
      rw [h1]
      simp only [LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_neg,
        map_sum, map_smul]
      rw [Finset.sum_eq_zero, neg_zero]
      intro i hi
      rw [ih (i + t) (by have := Finset.mem_range.1 hi; omega), smul_zero]

/-- Lemma 3.3: every kernel function extends to a forward solution (Cayley-Hamilton). -/
theorem fwd_exists (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : Cell → A)
    (hφ : φ ∈ kerSub h n μ) :
    ∃ ψ : Cell → A, IsFwd h n μ ψ ∧ ∀ c ∈ Pcells h n, ψ c = φ c := by
  have hdm : h * ((n - 1) / h) + (n - 1) % h = n - 1 := Nat.div_add_mod _ _
  have hrlt : (n - 1) % h < h := Nat.mod_lt _ (by omega)
  generalize hd : (n - 1) / h = d at hdm
  generalize hr : (n - 1) % h = r at hdm hrlt
  have hdmZ : (h : ℤ) * d + r = n - 1 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hdm
    rw [Nat.cast_sub hn] at this
    push_cast at this
    exact this
  have h7 : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hcls : ∀ w : Fin ((n - 1) / h + 1) → A,
      IsCls h n ((h : ℤ) - n) (emb h n ((n - 1) / h + 1) w) := emb_cls h n hh hn
  have F2 := psi_agree h n hh hn μ φ hφ
  have Ftop := top_in h n hh hn μ φ hφ
  generalize hv : initV h n ((n - 1) / h + 1) φ = v at F2 Ftop
  -- the shift endomorphism and the functional
  let P : Module.End A (Fin ((n - 1) / h + 1) → A) :=
    (res h n ((n - 1) / h + 1)).comp (((stepL h n μ) ^ h).comp (emb h n ((n - 1) / h + 1)))
  let ℓ : (Fin ((n - 1) / h + 1) → A) →ₗ[A] A :=
    (lam h n μ).comp (((stepL h n μ) ^ r).comp (emb h n ((n - 1) / h + 1)))
  have F1a : ∀ w, emb h n ((n - 1) / h + 1) (P w)
      = ((stepL h n μ) ^ h) (emb h n ((n - 1) / h + 1) w) := by
    intro w
    exact emb_res h n hh hn _ (cls_shift h n _ _ (pow_cls h n μ _ _ (hcls w) h))
  have F1b : ∀ j : ℕ, emb h n ((n - 1) / h + 1) ((P ^ j) v)
      = ((stepL h n μ) ^ (h * j)) (emb h n ((n - 1) / h + 1) v) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, F1a, ih, show h * (j + 1) = h + h * j by ring,
        pow_add, mul_apply_eq_comp]
  have F1 : ∀ j : ℕ, ((stepL h n μ) ^ (r + h * j)) (emb h n ((n - 1) / h + 1) v)
      = ((stepL h n μ) ^ r) (emb h n ((n - 1) / h + 1) ((P ^ j) v)) := by
    intro j
    rw [F1b, pow_add, mul_apply_eq_comp]
  have F3 : ∀ j < (n - 1) / h + 1, ℓ ((P ^ j) v) = 0 := by
    intro j hj
    show lam h n μ (((stepL h n μ) ^ r) (emb h n ((n - 1) / h + 1) ((P ^ j) v))) = 0
    rw [← F1]
    obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (j : ℤ) - d := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x : ℤ, x = (n : ℤ) - 1 + 2 * h * y - y := ⟨_, rfl⟩
    have hy0 : (h : ℤ) * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    refine Ftop x y (r + h * j) ?_ ?_ ?_
    · simp only [lvl]
      push_cast
      rw [hx, hy]
      linear_combination (-2 : ℤ) * hdmZ
    · simp only [lvl]
      rw [hx]
      linarith
    · simp only [mm]
      rw [hx]
      ring
  have F4 := ch_vanish P ℓ v F3
  refine ⟨psiOf h n μ (emb h n ((n - 1) / h + 1) v), ?_, ?_⟩
  · rintro ⟨x, y⟩ hpar hst hlow
    obtain ⟨k, hk⟩ : ∃ k : ℕ, lvl (x, y) = -(n : ℤ) + 2 * k + 1 :=
      ⟨((lvl (x, y) + n - 1) / 2).toNat, by omega⟩
    by_cases hm : mm h (x, y) < (n : ℤ) + h - 1
    · exact psi_eqn h n hh μ _ _ (hcls v) x y k hk hst hm
    · have hst' := (inStrip_iff h n _).1 hst
      have hm' : mm h (x, y) = (n : ℤ) + h - 1 := by omega
      refine (psi_top h n hh μ _ _ (hcls v) x y k hk hm').2 ?_
      have hpar' := mm_sub_lvl h x y
      have hk1 : (k : ℤ) = n - 1 + h * y := by omega
      have hyd : -(d : ℤ) ≤ y := by
        by_contra hneg
        push Not at hneg
        have h8 : (h : ℤ) * y ≤ h * (-(d : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        have h9 : (0 : ℤ) ≤ k := by positivity
        have h10 : (r : ℤ) < h := by exact_mod_cast hrlt
        nlinarith
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = d + y := ⟨(d + y).toNat, by omega⟩
      have hkj : k = r + h * j := by
        zify
        rw [hj]
        linarith
      rw [hkj, F1]
      exact F4 j
  · intro c hc
    simp only [Pcells, Finset.mem_filter] at hc
    have hreg := (mem_region_iff h n hh c).1 hc.1
    rw [abs_le] at hreg
    rw [F2 c hc.2 hreg.1.1 hreg.1.2 hreg.2]
    unfold ext0
    rw [ite_eq_left hc.1]

end QPillow
