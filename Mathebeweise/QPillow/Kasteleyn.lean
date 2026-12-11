/-
Module K: Kasteleyn's theorem for q-pillows.
Port of `Pillow/DetPerm.lean`, `Pillow/TilingPerm.lean`, `Pillow/Kasteleyn.lean` to `q = 2h - 1`.
All helper material lives in the namespace `QPillow.Kast`.
-/
import Mathebeweise.QPillow.Common2

open Polynomial

namespace QPillow

namespace Kast

/-! ## Part 1: determinant = permanent of a signed matrix -/

/-- Kasteleyn weight: `1` for horizontal neighbours, `i·X` for vertical neighbours. -/
noncomputable def wtC (a b : Cell) : ℂ[X] :=
  if b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) then 1
  else if b = (a.1, a.2 + 1) ∨ b = (a.1, a.2 - 1) then C Complex.I * X
  else 0

def keyQ (h : ℕ) (c : Cell) : ℤ ×ₗ ℤ := toLex (lvl c, -mm h c)
def keyP (h : ℕ) (c : Cell) : ℤ ×ₗ ℤ := toLex (lvl c, mm h c)

/-- Number of row cells in the level of `y` with larger `mm`. -/
def rhoQ (h : ℕ) {m : ℕ} (q : Fin m → Cell) (y : Cell) : ℕ :=
  (Finset.univ.filter fun i => lvl (q i) = lvl y ∧ mm h y < mm h (q i)).card
/-- Number of column cells in the level of `y` with smaller `mm`. -/
def rhoP (h : ℕ) {m : ℕ} (p : Fin m → Cell) (y : Cell) : ℕ :=
  (Finset.univ.filter fun j => lvl (p j) = lvl y ∧ mm h (p j) < mm h y).card

/-- Signed weight. -/
noncomputable def swt (h : ℕ) {m : ℕ} (q p : Fin m → Cell) (i j : Fin m) : ℂ[X] :=
  (-1) ^ (if lvl (p j) < lvl (q i) then rhoQ h q (q i) else rhoP h p (p j)) * wtC (q i) (p j)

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

theorem wt_adj (h : ℕ) {a b : Cell} (hw : wtC a b ≠ 0) :
    (lvl b = lvl a + 1 ∧ (mm h b = mm h a + 1 ∨ mm h b = mm h a - (2 * (h : ℤ) - 1))) ∨
    (lvl b = lvl a - 1 ∧ (mm h b = mm h a - 1 ∨ mm h b = mm h a + (2 * (h : ℤ) - 1))) := by
  unfold wtC at hw
  split_ifs at hw with h1 h2
  · rcases h1 with rfl | rfl <;> simp only [lvl, mm]
    · exact Or.inl ⟨by ring, Or.inl (by ring)⟩
    · exact Or.inr ⟨by ring, Or.inl (by ring)⟩
  · rcases h2 with rfl | rfl <;> simp only [lvl, mm]
    · exact Or.inl ⟨by ring, Or.inr (by ring)⟩
    · exact Or.inr ⟨by ring, Or.inr (by ring)⟩
  · exact absurd rfl hw

theorem mm_sub (h : ℕ) {a b : Cell} (hl : lvl a = lvl b) :
    mm h b - mm h a = 2 * (h : ℤ) * (a.2 - b.2) := by
  simp only [lvl, mm] at *
  linear_combination (-1 : ℤ) * hl

theorem mm_add_le (h : ℕ) {a b : Cell} (hl : lvl a = lvl b) (h' : mm h a < mm h b) :
    mm h a + 2 * (h : ℤ) ≤ mm h b := by
  have e := mm_sub h hl
  have hd : 1 ≤ a.2 - b.2 := by
    by_contra hc
    have h1 : a.2 - b.2 ≤ 0 := by omega
    have h2 : 2 * (h : ℤ) * (a.2 - b.2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
    linarith
  have h3 : 2 * (h : ℤ) * 1 ≤ 2 * (h : ℤ) * (a.2 - b.2) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  linarith

theorem lvl_mm_inj (h : ℕ) (hh : 1 ≤ h) {a b : Cell} (hl : lvl a = lvl b)
    (hm : mm h a = mm h b) : a = b := by
  have e := mm_sub h hl
  rw [hm, sub_self] at e
  have h0 : (2 * (h : ℤ)) ≠ 0 := by
    have : (1 : ℤ) ≤ h := by exact_mod_cast hh
    omega
  have h1 : a.2 - b.2 = 0 := by
    rcases mul_eq_zero.1 e.symm with h2 | h2
    · exact absurd h2 h0
    · exact h2
  simp only [lvl] at hl
  ext <;> omega

theorem keyQ_lt {h m : ℕ} {q : Fin m → Cell} (hq : StrictMono (keyQ h ∘ q)) {i i' : Fin m}
    (hlt : i < i') :
    lvl (q i) < lvl (q i') ∨ (lvl (q i) = lvl (q i') ∧ mm h (q i') < mm h (q i)) := by
  have := hq hlt
  simp only [Function.comp, keyQ, Prod.Lex.toLex_lt_toLex] at this
  rcases this with h1 | ⟨h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simpa using h2⟩

theorem keyP_lt {h m : ℕ} {p : Fin m → Cell} (hp : StrictMono (keyP h ∘ p)) {j j' : Fin m}
    (hlt : j < j') :
    lvl (p j) < lvl (p j') ∨ (lvl (p j) = lvl (p j') ∧ mm h (p j) < mm h (p j')) := by
  have := hp hlt
  simp only [Function.comp, keyP, Prod.Lex.toLex_lt_toLex] at this
  exact this

theorem lvl_q_zero_le {h m : ℕ} {q : Fin (m + 1) → Cell} (hq : StrictMono (keyQ h ∘ q))
    (i : Fin (m + 1)) : lvl (q 0) ≤ lvl (q i) := by
  rcases (Fin.zero_le i).eq_or_lt with h' | h'
  · rw [← h']
  · have := keyQ_lt hq h'; omega

theorem lvl_p_zero_le {h m : ℕ} {p : Fin (m + 1) → Cell} (hp : StrictMono (keyP h ∘ p))
    (j : Fin (m + 1)) : lvl (p 0) ≤ lvl (p j) := by
  rcases (Fin.zero_le j).eq_or_lt with h' | h'
  · rw [← h']
  · have := keyP_lt hp h'; omega

theorem swt_eq_zero {h m : ℕ} {q p : Fin m → Cell} {i j : Fin m} (hw : wtC (q i) (p j) = 0) :
    swt h q p i j = 0 := by
  simp [swt, hw]

/-! ### Case A: the first column cell is lowest -/

theorem caseA_sign {h m : ℕ} {q p : Fin (m + 1) → Cell}
    (hq : StrictMono (keyQ h ∘ q)) (hlt : lvl (p 0) < lvl (q 0)) (i : Fin (m + 1))
    (hw : wtC (q i) (p 0) ≠ 0) :
    swt h q p i 0 = (-1) ^ (i : ℕ) * wtC (q i) (p 0) := by
  have hadj := wt_adj h hw
  have h0 := lvl_q_zero_le hq i
  have hi : rhoQ h q (q i) = i := by
    unfold rhoQ
    apply card_filter_Iio
    intro i'
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy i' i with hlt' | heq | hgt
      · exact hlt'
      · subst heq; omega
      · have := keyQ_lt hq hgt; omega
    · intro hlt'
      have := keyQ_lt hq hlt'
      have := lvl_q_zero_le hq i'
      omega
  unfold swt
  split_ifs with hc
  · rw [hi]
  · omega

theorem caseA_entry {h m : ℕ} {q p : Fin (m + 1) → Cell}
    (hq : StrictMono (keyQ h ∘ q)) (hp : StrictMono (keyP h ∘ p))
    (hlt : lvl (p 0) < lvl (q 0)) (i : Fin (m + 1))
    (hw : wtC (q i) (p 0) ≠ 0) (a b : Fin m) :
    swt h q p (i.succAbove a) b.succ = swt h (q ∘ i.succAbove) (p ∘ Fin.succ) a b := by
  by_cases hw2 : wtC (q (i.succAbove a)) (p b.succ) = 0
  · rw [swt_eq_zero hw2, swt_eq_zero (by simpa using hw2)]
  have hadj := wt_adj h hw
  have hadj2 := wt_adj h hw2
  have h0 := lvl_q_zero_le hq i
  have h0' := lvl_q_zero_le hq (i.succAbove a)
  have hb := keyP_lt hp (Fin.succ_pos b)
  unfold swt
  simp only [Function.comp_apply]
  congr 2
  split_ifs with hc
  · unfold rhoQ
    refine card_filter_succAbove i
      (fun i' => lvl (q i') = lvl (q (i.succAbove a)) ∧
        mm h (q (i.succAbove a)) < mm h (q i')) ?_
    rintro ⟨h1, h2⟩
    have := @mm_add_le h (p 0) (p b.succ) (by omega) (by omega)
    omega
  · unfold rhoP
    refine card_filter_succ
      (fun j' => lvl (p j') = lvl (p b.succ) ∧ mm h (p j') < mm h (p b.succ)) ?_
    rintro ⟨h1, h2⟩
    omega

/-! ### Case B: the first row cell is lowest -/

theorem caseB_sign {h m : ℕ} {q p : Fin (m + 1) → Cell}
    (hp : StrictMono (keyP h ∘ p)) (hlt : lvl (q 0) < lvl (p 0)) (j : Fin (m + 1))
    (hw : wtC (q 0) (p j) ≠ 0) :
    swt h q p 0 j = (-1) ^ (j : ℕ) * wtC (q 0) (p j) := by
  have hadj := wt_adj h hw
  have h0 := lvl_p_zero_le hp j
  have hj : rhoP h p (p j) = j := by
    unfold rhoP
    apply card_filter_Iio
    intro j'
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy j' j with hlt' | heq | hgt
      · exact hlt'
      · subst heq; omega
      · have := keyP_lt hp hgt; omega
    · intro hlt'
      have := keyP_lt hp hlt'
      have := lvl_p_zero_le hp j'
      omega
  unfold swt
  split_ifs with hc
  · omega
  · rw [hj]

theorem caseB_entry {h m : ℕ} {q p : Fin (m + 1) → Cell}
    (hq : StrictMono (keyQ h ∘ q)) (hp : StrictMono (keyP h ∘ p))
    (hlt : lvl (q 0) < lvl (p 0)) (j : Fin (m + 1))
    (hw : wtC (q 0) (p j) ≠ 0) (a b : Fin m) :
    swt h q p a.succ (j.succAbove b) = swt h (q ∘ Fin.succ) (p ∘ j.succAbove) a b := by
  by_cases hw2 : wtC (q a.succ) (p (j.succAbove b)) = 0
  · rw [swt_eq_zero hw2, swt_eq_zero (by simpa using hw2)]
  have hadj := wt_adj h hw
  have hadj2 := wt_adj h hw2
  have h0 := lvl_p_zero_le hp j
  have h0' := lvl_p_zero_le hp (j.succAbove b)
  have ha := keyQ_lt hq (Fin.succ_pos a)
  unfold swt
  simp only [Function.comp_apply]
  congr 2
  split_ifs with hc
  · unfold rhoQ
    refine card_filter_succ
      (fun i' => lvl (q i') = lvl (q a.succ) ∧ mm h (q a.succ) < mm h (q i')) ?_
    rintro ⟨h1, h2⟩
    omega
  · unfold rhoP
    refine card_filter_succAbove j
      (fun j' => lvl (p j') = lvl (p (j.succAbove b)) ∧
        mm h (p j') < mm h (p (j.succAbove b))) ?_
    rintro ⟨h1, h2⟩
    have := @mm_add_le h (q a.succ) (q 0) (by omega) (by omega)
    omega

theorem det_eq_permanent (h : ℕ) {m : ℕ} (q p : Fin m → Cell)
    (hq : StrictMono (keyQ h ∘ q)) (hp : StrictMono (keyP h ∘ p))
    (hpar : ∀ i j, (lvl (q i) - lvl (p j)) % 2 = 1) :
    Matrix.det (Matrix.of fun i j => wtC (q i) (p j))
      = Matrix.permanent (Matrix.of fun i j => swt h q p i j) := by
  induction m with
  | zero => simp [Matrix.permanent]
  | succ m ih =>
    have hne : lvl (p 0) ≠ lvl (q 0) := by
      have := hpar 0 0; omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [Matrix.det_succ_column_zero, permanent_succ_column_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (-1) ^ (i : ℕ) * wtC (q i) (p 0) *
          Matrix.det (Matrix.of fun a b => wtC ((q ∘ i.succAbove) a) ((p ∘ Fin.succ) b)) =
        swt h q p i 0 *
          Matrix.permanent (Matrix.of fun a b => swt h q p (i.succAbove a) (Fin.succ b))
      by_cases hw : wtC (q i) (p 0) = 0
      · rw [swt_eq_zero hw, hw]; simp
      · rw [ih (q ∘ i.succAbove) (p ∘ Fin.succ) (hq.comp (Fin.strictMono_succAbove i))
          (hp.comp (Fin.strictMono_succ)) (fun a b => hpar _ _), caseA_sign hq hlt i hw]
        congr 3
        funext a b
        exact (caseA_entry hq hp hlt i hw a b).symm
    · rw [Matrix.det_succ_row_zero, permanent_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (-1) ^ (j : ℕ) * wtC (q 0) (p j) *
          Matrix.det (Matrix.of fun a b => wtC ((q ∘ Fin.succ) a) ((p ∘ j.succAbove) b)) =
        swt h q p 0 j *
          Matrix.permanent (Matrix.of fun a b => swt h q p (Fin.succ a) (j.succAbove b))
      by_cases hw : wtC (q 0) (p j) = 0
      · rw [swt_eq_zero hw, hw]; simp
      · rw [ih (q ∘ Fin.succ) (p ∘ j.succAbove) (hq.comp (Fin.strictMono_succ))
          (hp.comp (Fin.strictMono_succAbove j)) (fun a b => hpar _ _), caseB_sign hp hlt j hw]
        congr 3
        funext a b
        exact (caseB_entry hq hp hlt j hw a b).symm

/-! ## Part 2: tilings correspond to permutations all of whose pairs are adjacent -/

/-- Edge adjacency of two cells. -/
def Adj (a b : Cell) : Prop :=
  b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) ∨ b = (a.1, a.2 + 1) ∨ b = (a.1, a.2 - 1)

/-- The domino formed by two adjacent cells. -/
def dom (a b : Cell) : Domino :=
  if b = (a.1 + 1, a.2) then (a, false)
  else if b = (a.1 - 1, a.2) then (b, false)
  else if b = (a.1, a.2 + 1) then (a, true)
  else (b, true)

lemma wt0_eq_zero {a b : Cell} (h : ¬ Adj a b) : wt0 a b = 0 := by
  unfold Adj at h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [wt0, h1, h2, h3, h4]

lemma wt0_of_adj {a b : Cell} (h : Adj a b) :
    wt0 a b = if (dom a b).2 = true then X else 1 := by
  obtain ⟨x, y⟩ := a
  have e1 : ¬ x - 1 = x + 1 := by omega
  have e2 : ¬ y - 1 = y + 1 := by omega
  rcases h with h | h | h | h <;> subst h <;> simp [wt0, dom, e1, e2]

lemma dom_cells {a b : Cell} (h : Adj a b) : (dom a b).cells = {a, b} := by
  obtain ⟨x, y⟩ := a
  have e1 : ¬ x - 1 = x + 1 := by omega
  have e2 : ¬ y - 1 = y + 1 := by omega
  rcases h with h | h | h | h <;> subst h <;> simp [dom, Domino.cells, e1, e2]
  · exact Finset.pair_comm _ _
  · exact Finset.pair_comm _ _

lemma fst_mem_cells (d : Domino) : d.1 ∈ d.cells := by simp [Domino.cells]

lemma exists_other (d : Domino) {c : Cell} (hc : c ∈ d.cells) :
    ∃ c', Adj c c' ∧ d.cells = {c, c'} ∧ dom c c' = d := by
  obtain ⟨⟨x, y⟩, v⟩ := d
  have e3 : ¬ x = x + 1 + 1 := by omega
  have e4 : ¬ y = y + 1 + 1 := by omega
  cases v <;> simp [Domino.cells] at hc <;> rcases hc with rfl | rfl
  · exact ⟨(x + 1, y), Or.inl rfl, by simp [Domino.cells], by simp [dom]⟩
  · exact ⟨(x, y), Or.inr (Or.inl (by simp)), by simp [Domino.cells, Finset.pair_comm],
      by simp [dom, e3]⟩
  · exact ⟨(x, y + 1), Or.inr (Or.inr (Or.inl rfl)), by simp [Domino.cells], by simp [dom]⟩
  · exact ⟨(x, y), Or.inr (Or.inr (Or.inr (by simp))), by simp [Domino.cells, Finset.pair_comm],
      by simp [dom, e4]⟩

lemma mem_Q_or_P {h n : ℕ} {c : Cell} (hc : c ∈ region h n) :
    c ∈ Qcells h n ∨ c ∈ Pcells h n := by
  simp only [Qcells, Pcells, Finset.mem_filter]
  have := Int.emod_two_eq_zero_or_one (lvl c - n)
  tauto

lemma not_PQ {h n : ℕ} {c : Cell} (hc : c ∈ Qcells h n) (h' : c ∈ Pcells h n) : False := by
  simp only [Qcells, Pcells, Finset.mem_filter] at hc h'
  omega

lemma Q_region {h n : ℕ} {c : Cell} (hc : c ∈ Qcells h n) : c ∈ region h n :=
  (Finset.mem_filter.mp hc).1

lemma P_region {h n : ℕ} {c : Cell} (hc : c ∈ Pcells h n) : c ∈ region h n :=
  (Finset.mem_filter.mp hc).1

lemma adj_QP {h n : ℕ} {a b : Cell} (hab : Adj a b) (ha : a ∈ Qcells h n)
    (hb : b ∈ region h n) : b ∈ Pcells h n := by
  have ha' := (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨hb, ?_⟩
  obtain ⟨x, y⟩ := a
  rcases hab with h' | h' | h' | h' <;> subst h' <;> simp only [lvl] at ha' ⊢ <;> omega

lemma adj_PQ {h n : ℕ} {a b : Cell} (hab : Adj a b) (ha : a ∈ Pcells h n)
    (hb : b ∈ region h n) : b ∈ Qcells h n := by
  have ha' := (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨hb, ?_⟩
  obtain ⟨x, y⟩ := a
  rcases hab with h' | h' | h' | h' <;> subst h' <;> simp only [lvl] at ha' ⊢ <;> omega

lemma pair_eq {a b a' b' : Cell} (h : ({a, b} : Finset Cell) = {a', b'})
    (h1 : a ≠ b') (h2 : b ≠ a') : a = a' ∧ b = b' := by
  have ha : a ∈ ({a', b'} : Finset Cell) := h ▸ (by simp)
  have hb : b ∈ ({a', b'} : Finset Cell) := h ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  tauto

theorem sum_perm_eq_Zpoly (h n m : ℕ) (q p : Fin m → Cell)
    (hq : Function.Injective q) (hp : Function.Injective p)
    (hqr : ∀ x, x ∈ Qcells h n ↔ ∃ i, q i = x) (hpr : ∀ x, x ∈ Pcells h n ↔ ∃ j, p j = x) :
    ∑ σ : Equiv.Perm (Fin m), ∏ i, wt0 (q i) (p (σ i)) = Zpoly h n := by
  classical
  have hqQ : ∀ i, q i ∈ Qcells h n := fun i => (hqr _).2 ⟨i, rfl⟩
  have hpP : ∀ j, p j ∈ Pcells h n := fun j => (hpr _).2 ⟨j, rfl⟩
  have hne : ∀ i j, q i ≠ p j := fun i j he => not_PQ (hqQ i) (he ▸ hpP j)
  let good : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun σ => ∀ i, Adj (q i) (p (σ i))
  have hgood : ∀ σ, σ ∈ good ↔ ∀ i, Adj (q i) (p (σ i)) := fun σ => by simp [good]
  let D : Equiv.Perm (Fin m) → Fin m → Domino := fun σ i => dom (q i) (p (σ i))
  let TT : Equiv.Perm (Fin m) → Finset Domino := fun σ => Finset.univ.image (D σ)
  have hDcells : ∀ σ ∈ good, ∀ i, (D σ i).cells = {q i, p (σ i)} :=
    fun σ hσ i => dom_cells ((hgood σ).1 hσ i)
  -- equality of dominoes forces equality of indices and partners
  have hDeq : ∀ σ ∈ good, ∀ τ ∈ good, ∀ i j, D σ i = D τ j → i = j ∧ σ i = τ j := by
    intro σ hσ τ hτ i j he
    have h' : ({q i, p (σ i)} : Finset Cell) = {q j, p (τ j)} := by
      rw [← hDcells σ hσ i, ← hDcells τ hτ j, he]
    obtain ⟨h1, h2⟩ := pair_eq h' (hne _ _) (fun e => hne _ _ e.symm)
    exact ⟨hq h1, hp h2⟩
  have hDinj : ∀ σ ∈ good, Function.Injective (D σ) :=
    fun σ hσ i j he => (hDeq σ hσ σ hσ i j he).1
  have hTinj : ∀ σ ∈ good, ∀ τ ∈ good, TT σ = TT τ → σ = τ := by
    intro σ hσ τ hτ he
    ext i
    have hi : D σ i ∈ TT τ := he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
    obtain ⟨h1, h2⟩ := hDeq σ hσ τ hτ i j hj.symm
    rw [h2, h1]
  have hTmem : ∀ σ ∈ good, TT σ ∈ tilings h n := by
    intro σ hσ
    have hsub : ∀ i, (D σ i).cells ⊆ region h n := by
      intro i c hc
      rw [hDcells σ hσ i] at hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Q_region (hqQ i)
      · exact P_region (hpP _)
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · refine Finset.mem_powerset.mpr fun d hd => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
      exact Finset.mem_product.mpr ⟨hsub i (fst_mem_cells _), Finset.mem_univ _⟩
    · intro d hd
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
      exact hsub i
    · intro c hc
      have key : ∃ i0, c = q i0 ∨ c = p (σ i0) := by
        rcases mem_Q_or_P hc with h' | h'
        · obtain ⟨i, rfl⟩ := (hqr c).1 h'
          exact ⟨i, Or.inl rfl⟩
        · obtain ⟨j, rfl⟩ := (hpr c).1 h'
          exact ⟨σ.symm j, Or.inr (by simp)⟩
      obtain ⟨i0, hi0⟩ := key
      have : (TT σ).filter (fun d => c ∈ d.cells) = {D σ i0} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hd, hcd⟩
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hd
          rw [hDcells σ hσ j] at hcd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcd
          have : j = i0 := by
            rcases hi0 with rfl | rfl <;> rcases hcd with h' | h'
            · exact (hq h').symm
            · exact absurd h' (hne _ _)
            · exact absurd h'.symm (hne _ _)
            · exact (σ.injective (hp h')).symm
          rw [this]
        · rintro rfl
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          rw [hDcells σ hσ i0]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hi0
      rw [this, Finset.card_singleton]
  have hTsurj : ∀ T ∈ tilings h n, ∃ σ ∈ good, TT σ = T := by
    intro T hT
    obtain ⟨hTsub, hTcov⟩ := (Finset.mem_filter.mp hT).2
    have hex : ∀ c ∈ region h n, ∃ d ∈ T, c ∈ d.cells := by
      intro c hc
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hTcov c hc)
      have : d ∈ T.filter (fun d => c ∈ d.cells) := hd ▸ Finset.mem_singleton_self d
      exact ⟨d, (Finset.mem_filter.mp this).1, (Finset.mem_filter.mp this).2⟩
    have huniq : ∀ c ∈ region h n, ∀ d ∈ T, ∀ d' ∈ T, c ∈ d.cells → c ∈ d'.cells → d = d' := by
      intro c hc d hd d' hd' h1' h2'
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hTcov c hc)
      have h1 : d ∈ T.filter (fun d => c ∈ d.cells) := Finset.mem_filter.mpr ⟨hd, h1'⟩
      have h2 : d' ∈ T.filter (fun d => c ∈ d.cells) := Finset.mem_filter.mpr ⟨hd', h2'⟩
      rw [he, Finset.mem_singleton] at h1 h2
      rw [h1, h2]
    have hpartner : ∀ i, ∃ j, Adj (q i) (p j) ∧ dom (q i) (p j) ∈ T := by
      intro i
      obtain ⟨d, hd, hcd⟩ := hex (q i) (Q_region (hqQ i))
      obtain ⟨c', hadj, hcells, hdom⟩ := exists_other d hcd
      have hc' : c' ∈ region h n := hTsub d hd (by rw [hcells]; simp)
      obtain ⟨j, rfl⟩ := (hpr c').1 (adj_QP hadj (hqQ i) hc')
      exact ⟨j, hadj, hdom ▸ hd⟩
    choose f hfadj hfT using hpartner
    have hfinj : Function.Injective f := by
      intro i i' he
      have h1 : p (f i) ∈ (dom (q i) (p (f i))).cells := by
        rw [dom_cells (hfadj i)]; simp
      have h2 : p (f i) ∈ (dom (q i') (p (f i'))).cells := by
        rw [dom_cells (hfadj i'), he]; simp
      have h3 := huniq _ (P_region (hpP _)) _ (hfT i) _ (hfT i') h1 h2
      have h4 : ({q i, p (f i)} : Finset Cell) = {q i', p (f i')} := by
        rw [← dom_cells (hfadj i), ← dom_cells (hfadj i'), h3]
      exact hq (pair_eq h4 (hne _ _) (fun e => hne _ _ e.symm)).1
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f hfinj.bijective_of_finite
    have hσf : ∀ i, σ i = f i := fun i => rfl
    refine ⟨σ, (hgood σ).2 fun i => by rw [hσf]; exact hfadj i, ?_⟩
    ext d
    constructor
    · intro hd
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
      exact hfT i
    · intro hd
      have hQ : ∃ i, q i ∈ d.cells := by
        have h1 : d.1 ∈ region h n := hTsub d hd (fst_mem_cells d)
        rcases mem_Q_or_P h1 with h' | h'
        · obtain ⟨i, hi⟩ := (hqr _).1 h'
          exact ⟨i, hi ▸ fst_mem_cells d⟩
        · obtain ⟨c', hadj, hcells, -⟩ := exists_other d (fst_mem_cells d)
          have hc' : c' ∈ region h n := hTsub d hd (by rw [hcells]; simp)
          obtain ⟨i, rfl⟩ := (hqr c').1 (adj_PQ hadj h' hc')
          exact ⟨i, by rw [hcells]; simp⟩
      obtain ⟨i, hi⟩ := hQ
      have h2 : q i ∈ (dom (q i) (p (f i))).cells := by
        rw [dom_cells (hfadj i)]; simp
      have h3 := huniq _ (Q_region (hqQ i)) _ hd _ (hfT i) hi h2
      rw [h3]
      exact Finset.mem_image_of_mem (D σ) (Finset.mem_univ i)
  have himg : tilings h n = good.image TT := by
    ext T
    constructor
    · intro hT
      obtain ⟨σ, hσ, rfl⟩ := hTsurj T hT
      exact Finset.mem_image_of_mem _ hσ
    · intro hT
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hT
      exact hTmem σ hσ
  have hprod : ∀ σ ∈ good, ∏ i, wt0 (q i) (p (σ i)) = X ^ vcount (TT σ) := by
    intro σ hσ
    have h1 : ∀ i, wt0 (q i) (p (σ i)) = if (D σ i).2 = true then X else 1 :=
      fun i => wt0_of_adj ((hgood σ).1 hσ i)
    simp only [h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    unfold vcount
    rw [Finset.filter_image, Finset.card_image_of_injective _ (hDinj σ hσ)]
  calc ∑ σ : Equiv.Perm (Fin m), ∏ i, wt0 (q i) (p (σ i))
      = ∑ σ ∈ good, ∏ i, wt0 (q i) (p (σ i)) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro σ _ hσ
        rw [hgood] at hσ
        push Not at hσ
        obtain ⟨i, hi⟩ := hσ
        exact Finset.prod_eq_zero (Finset.mem_univ i) (wt0_eq_zero hi)
    _ = ∑ σ ∈ good, X ^ vcount (TT σ) := Finset.sum_congr rfl hprod
    _ = Zpoly h n := by rw [Zpoly, himg, Finset.sum_image hTinj]

/-! ## Part 3: Kasteleyn's theorem -/

/-! ### Membership -/

theorem mm_eq (h : ℕ) (c : Cell) : mm h c = lvl c + h - 2 * ((h : ℤ) * c.2) := by
  simp only [mm, lvl]; ring

theorem mem_P (h n : ℕ) (hh : 1 ≤ h) (c : Cell) :
    c ∈ Pcells h n ↔ ((-(n : ℤ) ≤ lvl c ∧ lvl c ≤ n) ∧
      (-((n : ℤ) + h - 1) ≤ mm h c ∧ mm h c ≤ (n : ℤ) + h - 1)) ∧ (lvl c - n) % 2 = 0 := by
  rw [Pcells, Finset.mem_filter, mem_region_iff h n hh, abs_le, abs_le]

theorem mem_Q (h n : ℕ) (hh : 1 ≤ h) (c : Cell) :
    c ∈ Qcells h n ↔ ((-(n : ℤ) ≤ lvl c ∧ lvl c ≤ n) ∧
      (-((n : ℤ) + h - 1) ≤ mm h c ∧ mm h c ≤ (n : ℤ) + h - 1)) ∧ (lvl c - n) % 2 = 1 := by
  rw [Qcells, Finset.mem_filter, mem_region_iff h n hh, abs_le, abs_le]

theorem hmul_lt (h : ℕ) (hh : 1 ≤ h) {y1 y2 : ℤ} : (h : ℤ) * y1 < h * y2 ↔ y1 < y2 := by
  have h0 : (0 : ℤ) < h := by exact_mod_cast hh
  constructor
  · intro H
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc h0.le
    linarith
  · intro H
    exact mul_lt_mul_of_pos_left H h0

/-! ### Sorted enumerations -/

theorem keyQ_inj (h : ℕ) (hh : 1 ≤ h) : Function.Injective (keyQ h) := by
  intro a b hab
  have h0 := toLex.injective hab
  rw [Prod.mk.injEq] at h0
  exact lvl_mm_inj h hh h0.1 (neg_injective h0.2)

theorem keyP_inj (h : ℕ) (hh : 1 ≤ h) : Function.Injective (keyP h) := by
  intro a b hab
  have h0 := toLex.injective hab
  rw [Prod.mk.injEq] at h0
  exact lvl_mm_inj h hh h0.1 h0.2

theorem exists_sorted (S : Finset Cell) (key : Cell → ℤ ×ₗ ℤ)
    (hinj : Function.Injective key) (m : ℕ) (hm : S.card = m) :
    ∃ f : Fin m → Cell, StrictMono (key ∘ f) ∧ ∀ x, x ∈ S ↔ ∃ i, f i = x := by
  have hinv : ∀ c, Function.invFun key (key c) = c := Function.leftInverse_invFun hinj
  generalize Function.invFun key = inv at hinv
  have hc : (S.image key).card = m := by rw [Finset.card_image_of_injective _ hinj, hm]
  obtain ⟨e, hmem, hrange⟩ : ∃ e : Fin m ↪o ℤ ×ₗ ℤ,
      (∀ i, e i ∈ S.image key) ∧ Set.range e = ↑(S.image key) :=
    ⟨_, Finset.orderEmbOfFin_mem _ hc, Finset.range_orderEmbOfFin _ hc⟩
  have hkey : ∀ i, key (inv (e i)) = e i := by
    intro i
    obtain ⟨c, _, hc'⟩ := Finset.mem_image.1 (hmem i)
    rw [← hc', hinv]
  refine ⟨fun i => inv (e i), ?_, ?_⟩
  · intro i j hij
    simp only [Function.comp, hkey]
    exact e.strictMono hij
  · intro x
    constructor
    · intro hx
      have : key x ∈ Set.range e := by
        rw [hrange]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by simp only [hi, hinv]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨c, hcS, hc'⟩ := Finset.mem_image.1 (hmem i)
      show inv (e i) ∈ S
      rw [← hc', hinv]; exact hcS

/-! ### The local sign lemma -/

/-- Largest `y` in level `s`. -/
def ymax (h n : ℕ) (s : ℤ) : ℤ := (s + n + 2 * h - 1) / (2 * h)
/-- Smallest `y` in level `s`. -/
def ymin (h n : ℕ) (s : ℤ) : ℤ := (s - n + 2 * h) / (2 * h)

theorem le_ymax (h n : ℕ) (hh : 1 ≤ h) (s y : ℤ) :
    y ≤ ymax h n s ↔ 2 * ((h : ℤ) * y) ≤ s + n + 2 * h - 1 := by
  have h0 : (0 : ℤ) < 2 * h := by
    have : (1 : ℤ) ≤ h := by exact_mod_cast hh
    omega
  unfold ymax
  rw [Int.le_ediv_iff_mul_le h0, show y * (2 * (h : ℤ)) = 2 * ((h : ℤ) * y) by ring]

theorem ymin_le (h n : ℕ) (hh : 1 ≤ h) (s y : ℤ) :
    ymin h n s ≤ y ↔ s - n + 1 ≤ 2 * ((h : ℤ) * y) := by
  have h0 : (0 : ℤ) < 2 * h := by
    have : (1 : ℤ) ≤ h := by exact_mod_cast hh
    omega
  unfold ymin
  rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul h0,
    show (y + 1) * (2 * (h : ℤ)) = 2 * ((h : ℤ) * y) + 2 * h by ring]
  constructor <;> intro H <;> omega

def yext (h n : ℕ) (s : ℤ) : ℤ := if (s - n) % 2 = 0 then ymax h n s else ymin h n s

/-- Exponent of the level sign `g`. -/
def Eg (h n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => Eg h n k + yext h n (k + 1 - n)

noncomputable def gam (h n : ℕ) (c : Cell) : ℂ :=
  (-1) ^ (Eg h n (lvl c + n).toNat) * (-Complex.I) ^ c.2

theorem gam_norm (h n : ℕ) (c : Cell) : ‖gam h n c‖ = 1 := by
  unfold gam
  rw [norm_mul, norm_zpow, norm_zpow]
  simp

theorem rhoP_eq (h n m : ℕ) (hh : 1 ≤ h) (p : Fin m → Cell) (hp : Function.Injective p)
    (hpr : ∀ x, x ∈ Pcells h n ↔ ∃ j, p j = x) (c : Cell) (hc : c ∈ Pcells h n) :
    (rhoP h p c : ℤ) = ymax h n (lvl c) - c.2 := by
  have hc' := (mem_P h n hh c).1 hc
  have hmc := mm_eq h c
  have hle : c.2 ≤ ymax h n (lvl c) := by rw [le_ymax h n hh]; omega
  have key : rhoP h p c = (Finset.Ioc c.2 (ymax h n (lvl c))).card := by
    unfold rhoP
    refine Finset.card_bij (fun j _ => (p j).2) ?_ ?_ ?_
    · intro j hj
      have hj' := (mem_P h n hh _).1 ((hpr (p j)).2 ⟨j, rfl⟩)
      rw [Finset.mem_filter] at hj
      obtain ⟨-, hj1, hj2⟩ := hj
      have hmj := mm_eq h (p j)
      show (p j).2 ∈ Finset.Ioc c.2 (ymax h n (lvl c))
      rw [Finset.mem_Ioc, le_ymax h n hh]
      exact ⟨(hmul_lt h hh).1 (by omega), by omega⟩
    · intro j1 h1 j2 h2 he
      rw [Finset.mem_filter] at h1 h2
      apply hp
      have e1 := h1.2.1
      have e2 := h2.2.1
      have he' : (p j1).2 = (p j2).2 := he
      simp only [lvl] at e1 e2
      ext
      · omega
      · exact he'
    · intro y' hy
      rw [Finset.mem_Ioc, le_ymax h n hh] at hy
      have hlt := (hmul_lt h hh).2 hy.1
      have hm' : mm h (lvl c - y', y') = lvl c + h - 2 * ((h : ℤ) * y') := by
        simp only [mm, lvl]; ring
      have hl' : lvl (lvl c - y', y') = lvl c := by simp [lvl]
      obtain ⟨j, hj⟩ := (hpr (lvl c - y', y')).1 (by
        rw [mem_P h n hh, hl']; omega)
      refine ⟨j, ?_, by rw [hj]⟩
      rw [Finset.mem_filter, hj]
      exact ⟨Finset.mem_univ _, hl', by omega⟩
  rw [key, Int.card_Ioc]
  omega

theorem rhoQ_eq (h n m : ℕ) (hh : 1 ≤ h) (q : Fin m → Cell) (hq : Function.Injective q)
    (hqr : ∀ x, x ∈ Qcells h n ↔ ∃ i, q i = x) (c : Cell) (hc : c ∈ Qcells h n) :
    (rhoQ h q c : ℤ) = c.2 - ymin h n (lvl c) := by
  have hc' := (mem_Q h n hh c).1 hc
  have hmc := mm_eq h c
  have hle : ymin h n (lvl c) ≤ c.2 := by rw [ymin_le h n hh]; omega
  have key : rhoQ h q c = (Finset.Ico (ymin h n (lvl c)) c.2).card := by
    unfold rhoQ
    refine Finset.card_bij (fun j _ => (q j).2) ?_ ?_ ?_
    · intro j hj
      have hj' := (mem_Q h n hh _).1 ((hqr (q j)).2 ⟨j, rfl⟩)
      rw [Finset.mem_filter] at hj
      obtain ⟨-, hj1, hj2⟩ := hj
      have hmj := mm_eq h (q j)
      show (q j).2 ∈ Finset.Ico (ymin h n (lvl c)) c.2
      rw [Finset.mem_Ico, ymin_le h n hh]
      exact ⟨by omega, (hmul_lt h hh).1 (by omega)⟩
    · intro j1 h1 j2 h2 he
      rw [Finset.mem_filter] at h1 h2
      apply hq
      have e1 := h1.2.1
      have e2 := h2.2.1
      have he' : (q j1).2 = (q j2).2 := he
      simp only [lvl] at e1 e2
      ext
      · omega
      · exact he'
    · intro y' hy
      rw [Finset.mem_Ico, ymin_le h n hh] at hy
      have hlt := (hmul_lt h hh).2 hy.2
      have hm' : mm h (lvl c - y', y') = lvl c + h - 2 * ((h : ℤ) * y') := by
        simp only [mm, lvl]; ring
      have hl' : lvl (lvl c - y', y') = lvl c := by simp [lvl]
      obtain ⟨j, hj⟩ := (hqr (lvl c - y', y')).1 (by
        rw [mem_Q h n hh, hl']; omega)
      refine ⟨j, ?_, by rw [hj]⟩
      rw [Finset.mem_filter, hj]
      exact ⟨Finset.mem_univ _, hl', by omega⟩
  rw [key, Int.card_Ico]
  omega

theorem negone_zpow_congr (a b : ℤ) (h : (a - b) % 2 = 0) : (-1 : ℂ) ^ a = (-1) ^ b := by
  obtain ⟨k, hk⟩ : ∃ k, a = b + 2 * k := ⟨(a - b) / 2, by omega⟩
  rw [hk, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

theorem negI_zpow_double (y : ℤ) : (-Complex.I) ^ (y + y) = (-1 : ℂ) ^ y := by
  rw [zpow_add₀ (by simp [Complex.I_ne_zero]), ← mul_zpow]
  congr 1
  simp

/-- Product of `gam` over two cells in consecutive levels `s - 1`, `s`. -/
theorem gam_mul (h n : ℕ) (a b : Cell) (s : ℤ) (hs : -(n : ℤ) < s)
    (ha : lvl a = s) (hb : lvl b = s - 1) :
    gam h n a * gam h n b = (-1) ^ (yext h n s) * (-Complex.I) ^ (a.2 + b.2) := by
  unfold gam
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = s - 1 + n := ⟨(s - 1 + n).toNat, by omega⟩
  have h1 : (lvl a + n).toNat = k + 1 := by omega
  have h2 : (lvl b + n).toNat = k := by omega
  have h3 : ((k : ℤ) + 1 - n) = s := by omega
  rw [h1, h2, Eg, h3, zpow_add₀ (by norm_num), zpow_add₀ (by simp [Complex.I_ne_zero])]
  have h4 : ((-1 : ℂ) ^ Eg h n k) * ((-1 : ℂ) ^ Eg h n k) = 1 := by
    rw [← mul_zpow]; norm_num
  linear_combination ((-1 : ℂ) ^ yext h n s * (-Complex.I) ^ a.2 * (-Complex.I) ^ b.2) * h4

theorem Q_lvl (h n : ℕ) (hh : 1 ≤ h) {c : Cell} (hc : c ∈ Qcells h n) :
    (-(n : ℤ) ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ n) ∧ (c.1 + c.2 - n) % 2 = 1 := by
  have := (mem_Q h n hh c).1 hc
  simp only [lvl] at this
  exact ⟨this.1.1, this.2⟩

theorem P_lvl (h n : ℕ) (hh : 1 ≤ h) {c : Cell} (hc : c ∈ Pcells h n) :
    (-(n : ℤ) ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ n) ∧ (c.1 + c.2 - n) % 2 = 0 := by
  have := (mem_P h n hh c).1 hc
  simp only [lvl] at this
  exact ⟨this.1.1, this.2⟩

theorem local_sign (h n : ℕ) (hh : 1 ≤ h) (a b : Cell) (ha : a ∈ Qcells h n)
    (hb : b ∈ Pcells h n) (rQ rP : ℕ)
    (hQ : (rQ : ℤ) = a.2 - ymin h n (lvl a)) (hP : (rP : ℤ) = ymax h n (lvl b) - b.2) :
    (-1 : ℂ[X]) ^ (if lvl b < lvl a then rQ else rP) * wtC a b
      = C (gam h n a * gam h n b) * (wt0 a b).map (Int.castRingHom ℂ) := by
  rcases a with ⟨x, y⟩
  have ha' := Q_lvl h n hh ha
  simp only [] at ha' hQ
  have hI : (-Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
  unfold wtC wt0
  simp only []
  by_cases h1 : b = (x + 1, y)
  · subst h1
    have hb' := P_lvl h n hh hb
    simp only [] at hb' hP
    have hl : ¬ (lvl (x + 1, y) < lvl (x, y)) := by simp only [lvl]; omega
    have hg := gam_mul h n (x + 1, y) (x, y) (x + 1 + y) (by omega) rfl
      (by simp only [lvl]; omega)
    simp only [] at hg
    have hy : yext h n (x + 1 + y) = ymax h n (x + 1 + y) := by
      unfold yext; rw [ite_eq_left (by omega)]
    rw [ite_eq_right hl, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inl rfl), mul_comm (gam h n (x, y)), hg, hy,
      negI_zpow_double, ← zpow_add₀ (by norm_num),
      negone_zpow_congr _ (rP : ℤ) (by simp only [lvl] at hP; omega), zpow_natCast]
    simp
  by_cases h2 : b = (x - 1, y)
  · subst h2
    have hb' := P_lvl h n hh hb
    simp only [] at hb' hP
    have hl : lvl (x - 1, y) < lvl (x, y) := by simp only [lvl]; omega
    have hg := gam_mul h n (x, y) (x - 1, y) (x + y) (by omega) rfl (by simp only [lvl]; omega)
    simp only [] at hg
    have hy : yext h n (x + y) = ymin h n (x + y) := by unfold yext; rw [ite_eq_right (by omega)]
    rw [ite_eq_left hl, ite_eq_left (Or.inr rfl), ite_eq_left (Or.inr rfl), hg, hy,
      negI_zpow_double, ← zpow_add₀ (by norm_num),
      negone_zpow_congr _ (rQ : ℤ) (by simp only [lvl] at hQ; omega), zpow_natCast]
    simp
  rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right (not_or.2 ⟨h1, h2⟩)]
  by_cases h3 : b = (x, y + 1)
  · subst h3
    have hb' := P_lvl h n hh hb
    simp only [] at hb' hP
    have hl : ¬ (lvl (x, y + 1) < lvl (x, y)) := by simp only [lvl]; omega
    have hg := gam_mul h n (x, y + 1) (x, y) (x + (y + 1)) (by omega) rfl
      (by simp only [lvl]; omega)
    simp only [] at hg
    have hy : yext h n (x + (y + 1)) = ymax h n (x + (y + 1)) := by
      unfold yext; rw [ite_eq_left (by omega)]
    have e1 : (-Complex.I) ^ (y + 1 + y) = (-1 : ℂ) ^ y * (-Complex.I) := by
      rw [show y + 1 + y = y + y + 1 by ring, zpow_add_one₀ hI, negI_zpow_double]
    have e2 : gam h n (x, y) * gam h n (x, y + 1) = (-1 : ℂ) ^ (rP : ℤ) * Complex.I := by
      rw [mul_comm, hg, hy, e1,
        negone_zpow_congr (rP : ℤ) (ymax h n (x + (y + 1)) + y + 1)
          (by simp only [lvl] at hP; omega),
        zpow_add_one₀ (by norm_num), zpow_add₀ (by norm_num)]
      ring
    rw [ite_eq_right hl, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inl rfl), e2, zpow_natCast]
    simp
    ring
  by_cases h4 : b = (x, y - 1)
  · subst h4
    have hb' := P_lvl h n hh hb
    simp only [] at hb' hP
    have hl : lvl (x, y - 1) < lvl (x, y) := by simp only [lvl]; omega
    have hg := gam_mul h n (x, y) (x, y - 1) (x + y) (by omega) rfl (by simp only [lvl]; omega)
    simp only [] at hg
    have hy : yext h n (x + y) = ymin h n (x + y) := by unfold yext; rw [ite_eq_right (by omega)]
    have e1 : (-Complex.I) ^ (y + (y - 1)) = (-1 : ℂ) ^ y * Complex.I := by
      rw [show y + (y - 1) = y + y - 1 by ring, zpow_sub_one₀ hI, negI_zpow_double]
      simp [Complex.inv_I]
    have e2 : gam h n (x, y) * gam h n (x, y - 1) = (-1 : ℂ) ^ (rQ : ℤ) * Complex.I := by
      rw [hg, hy, e1,
        negone_zpow_congr (rQ : ℤ) (ymin h n (x + y) + y) (by simp only [lvl] at hQ; omega),
        zpow_add₀ (by norm_num)]
      ring
    rw [ite_eq_left hl, ite_eq_left (Or.inr rfl), ite_eq_left (Or.inr rfl), e2, zpow_natCast]
    simp
    ring
  rw [ite_eq_right (not_or.2 ⟨h3, h4⟩), ite_eq_right (not_or.2 ⟨h3, h4⟩)]
  simp

/-! ### The theorem for sorted enumerations -/

theorem kasteleyn_sorted (h n : ℕ) (hh : 1 ≤ h) {m : ℕ} (q p : Fin m → Cell)
    (hqs : StrictMono (keyQ h ∘ q)) (hps : StrictMono (keyP h ∘ p))
    (hqr : ∀ x, x ∈ Qcells h n ↔ ∃ i, q i = x) (hpr : ∀ x, x ∈ Pcells h n ↔ ∃ j, p j = x) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      Matrix.det (Matrix.of fun i j => wtC (q i) (p j))
        = C c * (Zpoly h n).map (Int.castRingHom ℂ) := by
  have hqi : Function.Injective q := fun a b he =>
    hqs.injective (by simp only [Function.comp, he])
  have hpi : Function.Injective p := fun a b he =>
    hps.injective (by simp only [Function.comp, he])
  have hqm : ∀ i, q i ∈ Qcells h n := fun i => (hqr _).2 ⟨i, rfl⟩
  have hpm : ∀ j, p j ∈ Pcells h n := fun j => (hpr _).2 ⟨j, rfl⟩
  have hpar : ∀ i j, (lvl (q i) - lvl (p j)) % 2 = 1 := by
    intro i j
    have h1 := (Finset.mem_filter.1 (hqm i)).2
    have h2 := (Finset.mem_filter.1 (hpm j)).2
    omega
  have hsw : ∀ i j, swt h q p i j
      = C (gam h n (q i)) * C (gam h n (p j)) * (wt0 (q i) (p j)).map (Int.castRingHom ℂ) := by
    intro i j
    rw [← C_mul]
    exact local_sign h n hh (q i) (p j) (hqm i) (hpm j) _ _
      (rhoQ_eq h n _ hh q hqi hqr _ (hqm i)) (rhoP_eq h n _ hh p hpi hpr _ (hpm j))
  refine ⟨(∏ i, gam h n (q i)) * ∏ j, gam h n (p j), ?_, ?_⟩
  · rw [norm_mul, norm_prod, norm_prod]
    simp [gam_norm]
  · rw [det_eq_permanent h q p hqs hps hpar, ← Matrix.permanent_transpose,
      ← sum_perm_eq_Zpoly h n _ q p hqi hpi hqr hpr]
    unfold Matrix.permanent
    rw [Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, hsw]
    rw [Polynomial.map_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, C_mul,
      map_prod C, map_prod C, Equiv.prod_comp σ (fun j => C (gam h n (p j)))]

/-! ### Reindexing -/

theorem wtC_eq (a b : Cell) :
    wtC a b = ((wt0 a b).map (Int.castRingHom ℂ)).comp (C Complex.I * X) := by
  unfold wtC wt0
  split_ifs <;> simp

theorem exists_equiv {ι : Type} [Fintype ι] {S : Finset Cell} {m : ℕ} (q : ι → Cell)
    (hq : Enum S q) (q' : Fin m → Cell) (hq'r : ∀ x, x ∈ S ↔ ∃ i, q' i = x)
    (hm : Fintype.card ι = m) : ∃ e : ι ≃ Fin m, ∀ i, q' (e i) = q i := by
  have hex : ∀ i, ∃ k, q' k = q i := fun i => (hq'r _).1 ((hq.2 _).2 ⟨i, rfl⟩)
  choose f hf using hex
  have hfi : Function.Injective f := fun i j hij => hq.1 (by rw [← hf i, ← hf j, hij])
  have hfb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, by simp [hm]⟩
  exact ⟨Equiv.ofBijective f hfb, hf⟩

theorem card_enum {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset Cell} (q : ι → Cell)
    (hq : Enum S q) : S.card = Fintype.card ι := by
  have : S = Finset.univ.image q := by
    ext x; simp [hq.2 x]
  rw [this, Finset.card_image_of_injective _ hq.1, Finset.card_univ]

end Kast

open Kast in
theorem kasteleyn_poly (h n : ℕ) (hh : 1 ≤ h) {ι : Type} [Fintype ι] [DecidableEq ι]
    (q p : ι → Cell) (hq : Enum (Qcells h n) q) (hp : Enum (Pcells h n) p) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ((Matrix.det (Matrix.of fun i j => wt0 (q i) (p j))).map (Int.castRingHom ℂ)).comp
          (C Complex.I * X)
        = C c * (Zpoly h n).map (Int.castRingHom ℂ) := by
  obtain ⟨q', hqs, hqr⟩ :=
    exists_sorted (Qcells h n) (keyQ h) (keyQ_inj h hh) _ (card_enum q hq)
  obtain ⟨p', hps, hpr⟩ :=
    exists_sorted (Pcells h n) (keyP h) (keyP_inj h hh) _ (card_enum p hp)
  obtain ⟨eq, heq⟩ := exists_equiv q hq q' hqr rfl
  obtain ⟨ep, hep⟩ := exists_equiv p hp p' hpr rfl
  obtain ⟨c, hc, hdet⟩ := kasteleyn_sorted h n hh q' p' hqs hps hqr hpr
  set M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℤ[X] :=
    Matrix.of fun a b => wt0 (q' a) (p' b) with hM'
  have hM : (Matrix.of fun i j => wt0 (q i) (p j))
      = ((M'.submatrix id (eq.symm.trans ep)).submatrix eq eq) := by
    ext i j
    simp [M', heq, hep]
  have hD : Matrix.det (Matrix.of fun i j => wt0 (q i) (p j))
      = ((Equiv.Perm.sign (eq.symm.trans ep) : ℤ) : ℤ[X]) * M'.det := by
    rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  have hD' : (M'.det.map (Int.castRingHom ℂ)).comp (C Complex.I * X)
      = Matrix.det (Matrix.of fun i j => wtC (q' i) (p' j)) := by
    have := RingHom.map_det ((Polynomial.compRingHom (C Complex.I * X)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℂ))) M'
    simp only [RingHom.comp_apply, coe_mapRingHom, coe_compRingHom_apply] at this
    rw [this]
    congr 1
    ext i j
    simp [M', wtC_eq]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (eq.symm.trans ep)) with hs | hs
  · refine ⟨c, hc, ?_⟩
    rw [hD, hs]
    simp only [Units.val_one, Int.cast_one, one_mul]
    rw [hD', hdet]
  · refine ⟨-c, by simpa using hc, ?_⟩
    rw [hD, hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Polynomial.map_neg, neg_comp, C_neg]
    rw [hD', hdet]

theorem kasteleyn_abs (h n : ℕ) (hh : 1 ≤ h) {ι : Type} [Fintype ι] [DecidableEq ι]
    (q p : ι → Cell) (hq : Enum (Qcells h n) q) (hp : Enum (Pcells h n) p) :
    ‖Polynomial.aeval Complex.I (Matrix.det (Matrix.of fun i j => wt0 (q i) (p j)))‖
      = (numTilings h n : ℝ) := by
  obtain ⟨c, hc, hE⟩ := kasteleyn_poly h n hh q p hq hp
  have h1 := congrArg (Polynomial.eval 1) hE
  rw [eval_comp] at h1
  have hZ : ((Zpoly h n).map (Int.castRingHom ℂ)).eval 1 = (numTilings h n : ℂ) := by
    simp [Zpoly, numTilings, Polynomial.eval_finsetSum]
  have h2 : Polynomial.aeval Complex.I (Matrix.det (Matrix.of fun i j => wt0 (q i) (p j)))
      = c * (numTilings h n : ℂ) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    simpa [hZ] using h1
  rw [h2, norm_mul, hc, one_mul]
  simp


end QPillow
