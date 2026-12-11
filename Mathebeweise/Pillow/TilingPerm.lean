/-
Module Kb1: tilings correspond to permutations all of whose pairs are adjacent.
-/
import Mathebeweise.Pillow.Common

open Polynomial

namespace Pillow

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

lemma mem_Q_or_P {n : ℕ} {c : Cell} (h : c ∈ region n) : c ∈ Qcells n ∨ c ∈ Pcells n := by
  simp only [Qcells, Pcells, Finset.mem_filter]
  have := Int.emod_two_eq_zero_or_one (lvl c - n)
  tauto

lemma not_PQ {n : ℕ} {c : Cell} (h : c ∈ Qcells n) (h' : c ∈ Pcells n) : False := by
  simp only [Qcells, Pcells, Finset.mem_filter] at h h'
  omega

lemma Q_region {n : ℕ} {c : Cell} (h : c ∈ Qcells n) : c ∈ region n :=
  (Finset.mem_filter.mp h).1

lemma P_region {n : ℕ} {c : Cell} (h : c ∈ Pcells n) : c ∈ region n :=
  (Finset.mem_filter.mp h).1

lemma adj_QP {n : ℕ} {a b : Cell} (h : Adj a b) (ha : a ∈ Qcells n) (hb : b ∈ region n) :
    b ∈ Pcells n := by
  have ha' := (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨hb, ?_⟩
  obtain ⟨x, y⟩ := a
  rcases h with h | h | h | h <;> subst h <;> simp only [lvl] at ha' ⊢ <;> omega

lemma adj_PQ {n : ℕ} {a b : Cell} (h : Adj a b) (ha : a ∈ Pcells n) (hb : b ∈ region n) :
    b ∈ Qcells n := by
  have ha' := (Finset.mem_filter.mp ha).2
  refine Finset.mem_filter.mpr ⟨hb, ?_⟩
  obtain ⟨x, y⟩ := a
  rcases h with h | h | h | h <;> subst h <;> simp only [lvl] at ha' ⊢ <;> omega

lemma pair_eq {a b a' b' : Cell} (h : ({a, b} : Finset Cell) = {a', b'})
    (h1 : a ≠ b') (h2 : b ≠ a') : a = a' ∧ b = b' := by
  have ha : a ∈ ({a', b'} : Finset Cell) := h ▸ (by simp)
  have hb : b ∈ ({a', b'} : Finset Cell) := h ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  tauto

theorem sum_perm_eq_Zpoly (n m : ℕ) (q p : Fin m → Cell)
    (hq : Function.Injective q) (hp : Function.Injective p)
    (hqr : ∀ x, x ∈ Qcells n ↔ ∃ i, q i = x) (hpr : ∀ x, x ∈ Pcells n ↔ ∃ j, p j = x) :
    ∑ σ : Equiv.Perm (Fin m), ∏ i, wt0 (q i) (p (σ i)) = Zpoly n := by
  classical
  have hqQ : ∀ i, q i ∈ Qcells n := fun i => (hqr _).2 ⟨i, rfl⟩
  have hpP : ∀ j, p j ∈ Pcells n := fun j => (hpr _).2 ⟨j, rfl⟩
  have hne : ∀ i j, q i ≠ p j := fun i j h => not_PQ (hqQ i) (h ▸ hpP j)
  let good : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter fun σ => ∀ i, Adj (q i) (p (σ i))
  have hgood : ∀ σ, σ ∈ good ↔ ∀ i, Adj (q i) (p (σ i)) := fun σ => by simp [good]
  let D : Equiv.Perm (Fin m) → Fin m → Domino := fun σ i => dom (q i) (p (σ i))
  let TT : Equiv.Perm (Fin m) → Finset Domino := fun σ => Finset.univ.image (D σ)
  have hDcells : ∀ σ ∈ good, ∀ i, (D σ i).cells = {q i, p (σ i)} :=
    fun σ hσ i => dom_cells ((hgood σ).1 hσ i)
  -- equality of dominoes forces equality of indices and partners
  have hDeq : ∀ σ ∈ good, ∀ τ ∈ good, ∀ i j, D σ i = D τ j → i = j ∧ σ i = τ j := by
    intro σ hσ τ hτ i j h
    have h' : ({q i, p (σ i)} : Finset Cell) = {q j, p (τ j)} := by
      rw [← hDcells σ hσ i, ← hDcells τ hτ j, h]
    obtain ⟨h1, h2⟩ := pair_eq h' (hne _ _) (fun e => hne _ _ e.symm)
    exact ⟨hq h1, hp h2⟩
  have hDinj : ∀ σ ∈ good, Function.Injective (D σ) :=
    fun σ hσ i j h => (hDeq σ hσ σ hσ i j h).1
  have hTinj : ∀ σ ∈ good, ∀ τ ∈ good, TT σ = TT τ → σ = τ := by
    intro σ hσ τ hτ h
    ext i
    have hi : D σ i ∈ TT τ := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
    obtain ⟨h1, h2⟩ := hDeq σ hσ τ hτ i j hj.symm
    rw [h2, h1]
  have hTmem : ∀ σ ∈ good, TT σ ∈ tilings n := by
    intro σ hσ
    have hsub : ∀ i, (D σ i).cells ⊆ region n := by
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
        rcases mem_Q_or_P hc with h | h
        · obtain ⟨i, rfl⟩ := (hqr c).1 h
          exact ⟨i, Or.inl rfl⟩
        · obtain ⟨j, rfl⟩ := (hpr c).1 h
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
            rcases hi0 with rfl | rfl <;> rcases hcd with h | h
            · exact (hq h).symm
            · exact absurd h (hne _ _)
            · exact absurd h.symm (hne _ _)
            · exact (σ.injective (hp h)).symm
          rw [this]
        · rintro rfl
          refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
          rw [hDcells σ hσ i0]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hi0
      rw [this, Finset.card_singleton]
  have hTsurj : ∀ T ∈ tilings n, ∃ σ ∈ good, TT σ = T := by
    intro T hT
    obtain ⟨hTsub, hTcov⟩ := (Finset.mem_filter.mp hT).2
    have hex : ∀ c ∈ region n, ∃ d ∈ T, c ∈ d.cells := by
      intro c hc
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hTcov c hc)
      have : d ∈ T.filter (fun d => c ∈ d.cells) := hd ▸ Finset.mem_singleton_self d
      exact ⟨d, (Finset.mem_filter.mp this).1, (Finset.mem_filter.mp this).2⟩
    have huniq : ∀ c ∈ region n, ∀ d ∈ T, ∀ d' ∈ T, c ∈ d.cells → c ∈ d'.cells → d = d' := by
      intro c hc d hd d' hd' h h'
      obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hTcov c hc)
      have h1 : d ∈ T.filter (fun d => c ∈ d.cells) := Finset.mem_filter.mpr ⟨hd, h⟩
      have h2 : d' ∈ T.filter (fun d => c ∈ d.cells) := Finset.mem_filter.mpr ⟨hd', h'⟩
      rw [he, Finset.mem_singleton] at h1 h2
      rw [h1, h2]
    have hpartner : ∀ i, ∃ j, Adj (q i) (p j) ∧ dom (q i) (p j) ∈ T := by
      intro i
      obtain ⟨d, hd, hcd⟩ := hex (q i) (Q_region (hqQ i))
      obtain ⟨c', hadj, hcells, hdom⟩ := exists_other d hcd
      have hc' : c' ∈ region n := hTsub d hd (by rw [hcells]; simp)
      obtain ⟨j, rfl⟩ := (hpr c').1 (adj_QP hadj (hqQ i) hc')
      exact ⟨j, hadj, hdom ▸ hd⟩
    choose f hfadj hfT using hpartner
    have hfinj : Function.Injective f := by
      intro i i' h
      have h1 : p (f i) ∈ (dom (q i) (p (f i))).cells := by
        rw [dom_cells (hfadj i)]; simp
      have h2 : p (f i) ∈ (dom (q i') (p (f i'))).cells := by
        rw [dom_cells (hfadj i'), h]; simp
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
        have h1 : d.1 ∈ region n := hTsub d hd (fst_mem_cells d)
        rcases mem_Q_or_P h1 with h | h
        · obtain ⟨i, hi⟩ := (hqr _).1 h
          exact ⟨i, hi ▸ fst_mem_cells d⟩
        · obtain ⟨c', hadj, hcells, -⟩ := exists_other d (fst_mem_cells d)
          have hc' : c' ∈ region n := hTsub d hd (by rw [hcells]; simp)
          obtain ⟨i, rfl⟩ := (hqr c').1 (adj_PQ hadj h hc')
          exact ⟨i, by rw [hcells]; simp⟩
      obtain ⟨i, hi⟩ := hQ
      have h2 : q i ∈ (dom (q i) (p (f i))).cells := by
        rw [dom_cells (hfadj i)]; simp
      have h3 := huniq _ (Q_region (hqQ i)) _ hd _ (hfT i) hi h2
      rw [h3]
      exact Finset.mem_image_of_mem (D σ) (Finset.mem_univ i)
  have himg : tilings n = good.image TT := by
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
    _ = Zpoly n := by rw [Zpoly, himg, Finset.sum_image hTinj]

end Pillow

