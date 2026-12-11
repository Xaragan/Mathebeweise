/-
Module Ka: determinant = permanent of a signed matrix (general, any finite set of cells).
-/
import Mathebeweise.Pillow.Common

open Polynomial

namespace Pillow

def keyQ (c : Cell) : ℤ ×ₗ ℤ := toLex (lvl c, -mm c)
def keyP (c : Cell) : ℤ ×ₗ ℤ := toLex (lvl c, mm c)

/-- Number of row cells in the level of `y` with larger `mm`. -/
def rhoQ {m : ℕ} (q : Fin m → Cell) (y : Cell) : ℕ :=
  (Finset.univ.filter fun i => lvl (q i) = lvl y ∧ mm y < mm (q i)).card
/-- Number of column cells in the level of `y` with smaller `mm`. -/
def rhoP {m : ℕ} (p : Fin m → Cell) (y : Cell) : ℕ :=
  (Finset.univ.filter fun j => lvl (p j) = lvl y ∧ mm (p j) < mm y).card

/-- Signed weight. -/
noncomputable def swt {m : ℕ} (q p : Fin m → Cell) (i j : Fin m) : ℂ[X] :=
  (-1) ^ (if lvl (p j) < lvl (q i) then rhoQ q (q i) else rhoP p (p j)) * wt (q i) (p j)

/-! ### Laplace expansion of the permanent -/

section Laplace

variable {R : Type*} [CommSemiring R]

/-- The permutation with `0 ↦ i` and `j.succ ↦ i.succAbove (τ j)`. -/
def permOf {m : ℕ} (x : Fin (m + 1) × Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquiv' 0).trans ((Equiv.optionCongr x.2).trans (finSuccEquiv' x.1).symm)

theorem permOf_zero {m : ℕ} (x : Fin (m + 1) × Equiv.Perm (Fin m)) : permOf x 0 = x.1 := by
  simp [permOf]

theorem permOf_succ {m : ℕ} (x : Fin (m + 1) × Equiv.Perm (Fin m)) (j : Fin m) :
    permOf x j.succ = x.1.succAbove (x.2 j) := by
  have h : (finSuccEquiv' (0 : Fin (m + 1))) j.succ = some j := by
    have h' : (0 : Fin (m + 1)).succAbove j = j.succ := by simp
    rw [← h']
    exact finSuccEquiv'_succAbove _ _
  simp [permOf, h]

theorem permOf_bijective {m : ℕ} :
    Function.Bijective (permOf : Fin (m + 1) × Equiv.Perm (Fin m) → _) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i, τ⟩ ⟨i', τ'⟩ h
    have h0 : i = i' := by
      have := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ 0) h
      simpa [permOf_zero] using this
    subst h0
    have : τ = τ' := by
      ext j
      have := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ j.succ) h
      simp only [permOf_succ] at this
      exact congrArg Fin.val (Fin.succAbove_right_injective this)
    rw [this]
  · simp [Fintype.card_prod, Fintype.card_perm, Nat.factorial_succ]

theorem permanent_succ_column_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    M.permanent = ∑ i, M i 0 * (M.submatrix i.succAbove Fin.succ).permanent := by
  unfold Matrix.permanent
  rw [← permOf_bijective.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fin.prod_univ_succ]
  simp [permOf_zero, permOf_succ]

theorem permanent_succ_row_zero {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    M.permanent = ∑ j, M 0 j * (M.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.permanent_transpose (M.submatrix _ _)]
  rfl

end Laplace

/-! ### Counting lemmas -/

theorem card_filter_succAbove {m : ℕ} (i : Fin (m + 1)) (P : Fin (m + 1) → Prop)
    [DecidablePred P] (h : ¬ P i) :
    (Finset.univ.filter P).card = (Finset.univ.filter fun a => P (i.succAbove a)).card := by
  symm
  refine Finset.card_bij (fun a _ => i.succAbove a) ?_ ?_ ?_
  · intro a ha
    simpa using ha
  · intro a _ b _ hab
    exact Fin.succAbove_right_injective hab
  · intro x hx
    have hxi : x ≠ i := by
      rintro rfl
      exact h (by simpa using hx)
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxi
    exact ⟨a, by simpa using hx, rfl⟩

theorem card_filter_succ {m : ℕ} (P : Fin (m + 1) → Prop)
    [DecidablePred P] (h : ¬ P 0) :
    (Finset.univ.filter P).card = (Finset.univ.filter fun a => P (Fin.succ a)).card := by
  rw [card_filter_succAbove 0 P h]
  congr 1

theorem card_filter_Iio {m : ℕ} (i : Fin m) (P : Fin m → Prop)
    [DecidablePred P] (h : ∀ i', P i' ↔ i' < i) :
    (Finset.univ.filter P).card = i := by
  have : Finset.univ.filter P = Finset.Iio i := by
    ext x; simp [h]
  rw [this, Fin.card_Iio]

/-! ### Geometry -/

theorem wt_adj {a b : Cell} (h : wt a b ≠ 0) :
    (lvl b = lvl a + 1 ∧ (mm b = mm a + 1 ∨ mm b = mm a - 3)) ∨
    (lvl b = lvl a - 1 ∧ (mm b = mm a - 1 ∨ mm b = mm a + 3)) := by
  unfold wt at h
  split_ifs at h with h1 h2
  · rcases h1 with rfl | rfl <;> simp only [lvl, mm] <;> omega
  · rcases h2 with rfl | rfl <;> simp only [lvl, mm] <;> omega
  · exact absurd rfl h

theorem mm_add_four_le {a b : Cell} (h : lvl a = lvl b) (h' : mm a < mm b) : mm a + 4 ≤ mm b := by
  simp only [lvl, mm] at *
  omega

theorem keyQ_lt {m : ℕ} {q : Fin m → Cell} (hq : StrictMono (keyQ ∘ q)) {i i' : Fin m}
    (h : i < i') : lvl (q i) < lvl (q i') ∨ (lvl (q i) = lvl (q i') ∧ mm (q i') < mm (q i)) := by
  have := hq h
  simp only [Function.comp, keyQ, Prod.Lex.toLex_lt_toLex] at this
  rcases this with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simpa using h2⟩

theorem keyP_lt {m : ℕ} {p : Fin m → Cell} (hp : StrictMono (keyP ∘ p)) {j j' : Fin m}
    (h : j < j') : lvl (p j) < lvl (p j') ∨ (lvl (p j) = lvl (p j') ∧ mm (p j) < mm (p j')) := by
  have := hp h
  simp only [Function.comp, keyP, Prod.Lex.toLex_lt_toLex] at this
  exact this

theorem lvl_q_zero_le {m : ℕ} {q : Fin (m + 1) → Cell} (hq : StrictMono (keyQ ∘ q))
    (i : Fin (m + 1)) : lvl (q 0) ≤ lvl (q i) := by
  rcases (Fin.zero_le i).eq_or_lt with h | h
  · rw [← h]
  · have := keyQ_lt hq h; omega

theorem lvl_p_zero_le {m : ℕ} {p : Fin (m + 1) → Cell} (hp : StrictMono (keyP ∘ p))
    (j : Fin (m + 1)) : lvl (p 0) ≤ lvl (p j) := by
  rcases (Fin.zero_le j).eq_or_lt with h | h
  · rw [← h]
  · have := keyP_lt hp h; omega

theorem swt_eq_zero {m : ℕ} {q p : Fin m → Cell} {i j : Fin m} (h : wt (q i) (p j) = 0) :
    swt q p i j = 0 := by
  simp [swt, h]

/-! ### Case A: the first column cell is lowest -/

theorem caseA_sign {m : ℕ} {q p : Fin (m + 1) → Cell}
    (hq : StrictMono (keyQ ∘ q)) (h : lvl (p 0) < lvl (q 0)) (i : Fin (m + 1))
    (hw : wt (q i) (p 0) ≠ 0) :
    swt q p i 0 = (-1) ^ (i : ℕ) * wt (q i) (p 0) := by
  have hadj := wt_adj hw
  have h0 := lvl_q_zero_le hq i
  have hi : rhoQ q (q i) = i := by
    unfold rhoQ
    apply card_filter_Iio
    intro i'
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy i' i with hlt | heq | hgt
      · exact hlt
      · subst heq; omega
      · have := keyQ_lt hq hgt; omega
    · intro hlt
      have := keyQ_lt hq hlt
      have := lvl_q_zero_le hq i'
      omega
  unfold swt
  split_ifs with hc
  · rw [hi]
  · omega

theorem caseA_entry {m : ℕ} {q p : Fin (m + 1) → Cell}
    (hq : StrictMono (keyQ ∘ q)) (hp : StrictMono (keyP ∘ p))
    (h : lvl (p 0) < lvl (q 0)) (i : Fin (m + 1))
    (hw : wt (q i) (p 0) ≠ 0) (a b : Fin m) :
    swt q p (i.succAbove a) b.succ = swt (q ∘ i.succAbove) (p ∘ Fin.succ) a b := by
  by_cases hw2 : wt (q (i.succAbove a)) (p b.succ) = 0
  · rw [swt_eq_zero hw2, swt_eq_zero (by simpa using hw2)]
  have hadj := wt_adj hw
  have hadj2 := wt_adj hw2
  have h0 := lvl_q_zero_le hq i
  have h0' := lvl_q_zero_le hq (i.succAbove a)
  have hb := keyP_lt hp (Fin.succ_pos b)
  unfold swt
  simp only [Function.comp_apply]
  congr 2
  split_ifs with hc
  · unfold rhoQ
    refine card_filter_succAbove i
      (fun i' => lvl (q i') = lvl (q (i.succAbove a)) ∧ mm (q (i.succAbove a)) < mm (q i')) ?_
    rintro ⟨h1, h2⟩
    have := @mm_add_four_le (p 0) (p b.succ) (by omega) (by omega)
    omega
  · unfold rhoP
    refine card_filter_succ
      (fun j' => lvl (p j') = lvl (p b.succ) ∧ mm (p j') < mm (p b.succ)) ?_
    rintro ⟨h1, h2⟩
    omega

/-! ### Case B: the first row cell is lowest -/

theorem caseB_sign {m : ℕ} {q p : Fin (m + 1) → Cell}
    (hp : StrictMono (keyP ∘ p)) (h : lvl (q 0) < lvl (p 0)) (j : Fin (m + 1))
    (hw : wt (q 0) (p j) ≠ 0) :
    swt q p 0 j = (-1) ^ (j : ℕ) * wt (q 0) (p j) := by
  have hadj := wt_adj hw
  have h0 := lvl_p_zero_le hp j
  have hj : rhoP p (p j) = j := by
    unfold rhoP
    apply card_filter_Iio
    intro j'
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy j' j with hlt | heq | hgt
      · exact hlt
      · subst heq; omega
      · have := keyP_lt hp hgt; omega
    · intro hlt
      have := keyP_lt hp hlt
      have := lvl_p_zero_le hp j'
      omega
  unfold swt
  split_ifs with hc
  · omega
  · rw [hj]

theorem caseB_entry {m : ℕ} {q p : Fin (m + 1) → Cell}
    (hq : StrictMono (keyQ ∘ q)) (hp : StrictMono (keyP ∘ p))
    (h : lvl (q 0) < lvl (p 0)) (j : Fin (m + 1))
    (hw : wt (q 0) (p j) ≠ 0) (a b : Fin m) :
    swt q p a.succ (j.succAbove b) = swt (q ∘ Fin.succ) (p ∘ j.succAbove) a b := by
  by_cases hw2 : wt (q a.succ) (p (j.succAbove b)) = 0
  · rw [swt_eq_zero hw2, swt_eq_zero (by simpa using hw2)]
  have hadj := wt_adj hw
  have hadj2 := wt_adj hw2
  have h0 := lvl_p_zero_le hp j
  have h0' := lvl_p_zero_le hp (j.succAbove b)
  have ha := keyQ_lt hq (Fin.succ_pos a)
  unfold swt
  simp only [Function.comp_apply]
  congr 2
  split_ifs with hc
  · unfold rhoQ
    refine card_filter_succ
      (fun i' => lvl (q i') = lvl (q a.succ) ∧ mm (q a.succ) < mm (q i')) ?_
    rintro ⟨h1, h2⟩
    omega
  · unfold rhoP
    refine card_filter_succAbove j
      (fun j' => lvl (p j') = lvl (p (j.succAbove b)) ∧ mm (p j') < mm (p (j.succAbove b))) ?_
    rintro ⟨h1, h2⟩
    have := @mm_add_four_le (q a.succ) (q 0) (by omega) (by omega)
    omega

theorem det_eq_permanent {m : ℕ} (q p : Fin m → Cell)
    (hq : StrictMono (keyQ ∘ q)) (hp : StrictMono (keyP ∘ p))
    (hpar : ∀ i j, (lvl (q i) - lvl (p j)) % 2 = 1) :
    Matrix.det (Matrix.of fun i j => wt (q i) (p j))
      = Matrix.permanent (Matrix.of fun i j => swt q p i j) := by
  induction m with
  | zero => simp [Matrix.permanent]
  | succ m ih =>
    have hne : lvl (p 0) ≠ lvl (q 0) := by
      have := hpar 0 0; omega
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Matrix.det_succ_column_zero, permanent_succ_column_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (-1) ^ (i : ℕ) * wt (q i) (p 0) *
          Matrix.det (Matrix.of fun a b => wt ((q ∘ i.succAbove) a) ((p ∘ Fin.succ) b)) =
        swt q p i 0 *
          Matrix.permanent (Matrix.of fun a b => swt q p (i.succAbove a) (Fin.succ b))
      by_cases hw : wt (q i) (p 0) = 0
      · rw [swt_eq_zero hw, hw]; simp
      · rw [ih (q ∘ i.succAbove) (p ∘ Fin.succ) (hq.comp (Fin.strictMono_succAbove i))
          (hp.comp (Fin.strictMono_succ)) (fun a b => hpar _ _), caseA_sign hq h i hw]
        congr 3
        funext a b
        exact (caseA_entry hq hp h i hw a b).symm
    · rw [Matrix.det_succ_row_zero, permanent_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (-1) ^ (j : ℕ) * wt (q 0) (p j) *
          Matrix.det (Matrix.of fun a b => wt ((q ∘ Fin.succ) a) ((p ∘ j.succAbove) b)) =
        swt q p 0 j *
          Matrix.permanent (Matrix.of fun a b => swt q p (Fin.succ a) (j.succAbove b))
      by_cases hw : wt (q 0) (p j) = 0
      · rw [swt_eq_zero hw, hw]; simp
      · rw [ih (q ∘ Fin.succ) (p ∘ j.succAbove) (hq.comp (Fin.strictMono_succ))
          (hp.comp (Fin.strictMono_succAbove j)) (fun a b => hpar _ _), caseB_sign hp h j hw]
        congr 3
        funext a b
        exact (caseB_entry hq hp h j hw a b).symm

end Pillow

