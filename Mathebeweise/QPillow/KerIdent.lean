/-
Module M1: the symmetric / antisymmetric kernel over `Ak` is the kernel of `MpC` / `MmC`.
-/
import Mathebeweise.QPillow.Common2

open Polynomial

namespace QPillow

/-- The weight `wt0 a b`, read in `Ak`. -/
noncomputable def wA (μ₀ : ℂ) (k : ℕ) (a b : Cell) : Ak μ₀ k :=
  Ideal.Quotient.mk _ ((wt0 a b).map (Int.castRingHom ℂ))

theorem wA_eq (μ₀ : ℂ) (k : ℕ) (a b : Cell) : wA μ₀ k a b =
    if b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) then 1
    else if b = (a.1, a.2 + 1) ∨ b = (a.1, a.2 - 1) then Xbar μ₀ k else 0 := by
  unfold wA wt0 Xbar
  split_ifs <;> simp

/-- The left-hand side of (★) at `a`, without any extension by zero. -/
def Lop {A : Type*} [CommRing A] (μ : A) (φ : Cell → A) (a : Cell) : A :=
  φ (a.1 + 1, a.2) + φ (a.1 - 1, a.2) + μ * (φ (a.1, a.2 + 1) + φ (a.1, a.2 - 1))

theorem sum_wA (μ₀ : ℂ) (k : ℕ) (S : Finset Cell) (g : Cell → Ak μ₀ k)
    (hg : ∀ c, c ∉ S → g c = 0) (a : Cell) :
    ∑ b ∈ S, wA μ₀ k a b * g b = Lop (Xbar μ₀ k) g a := by
  have pt : ∀ b, wA μ₀ k a b * g b =
      (if b = (a.1 + 1, a.2) then g b else 0) + (if b = (a.1 - 1, a.2) then g b else 0)
        + Xbar μ₀ k * ((if b = (a.1, a.2 + 1) then g b else 0)
          + (if b = (a.1, a.2 - 1) then g b else 0)) := by
    intro b
    rw [wA_eq]
    split_ifs <;> first | ring1 | (exfalso; simp only [Prod.ext_iff] at *; omega)
  have ev : ∀ c, (if c ∈ S then g c else 0) = g c := fun c => by
    split_ifs with h
    · rfl
    · exact (hg c h).symm
  simp only [pt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', ev, Lop]

theorem ext0_eq {A : Type*} [CommRing A] (h n : ℕ) (φ : Cell → A)
    (hφ : ∀ c, c ∉ Pcells h n → φ c = 0) (c : Cell) : ext0 h n φ c = φ c := by
  unfold ext0
  split_ifs with hc
  · rfl
  · exact (hφ c (fun h' => hc (Finset.mem_filter.1 h').1)).symm

theorem isKer_iff {A : Type*} [CommRing A] (h n : ℕ) (μ : A) (φ : Cell → A)
    (hφ : ∀ c, c ∉ Pcells h n → φ c = 0) :
    IsKer h n μ φ ↔ ∀ a ∈ Qcells h n, Lop μ φ a = 0 := by
  simp only [IsKer, ext0_eq h n φ hφ, Lop]

theorem coverP (h n : ℕ) (hh : 1 ≤ h) {m : ℕ} (p : Fin m → Cell) (hp : Enum (Pup h n) p)
    (c : Cell) (hc : c ∈ Pcells h n) : (∃ j, p j = c) ∨ (∃ j, p j = rot c) := by
  by_cases h1 : 1 ≤ c.2
  · exact Or.inl ((hp.2 c).1 (Finset.mem_filter.2 ⟨hc, h1⟩))
  · refine Or.inr ((hp.2 (rot c)).1
      (Finset.mem_filter.2 ⟨(rot_mem_P h n hh c).2 hc, ?_⟩))
    show 1 ≤ 1 - c.2
    omega

theorem coverQ (h n : ℕ) (hh : 1 ≤ h) {m : ℕ} (q : Fin m → Cell) (hq : Enum (Qup h n) q)
    (c : Cell) (hc : c ∈ Qcells h n) : (∃ j, q j = c) ∨ (∃ j, q j = rot c) := by
  by_cases h1 : 1 ≤ c.2
  · exact Or.inl ((hq.2 c).1 (Finset.mem_filter.2 ⟨hc, h1⟩))
  · refine Or.inr ((hq.2 (rot c)).1
      (Finset.mem_filter.2 ⟨(rot_mem_Q h n hh c).2 hc, ?_⟩))
    show 1 ≤ 1 - c.2
    omega

theorem sum_Pcells (h n : ℕ) (hh : 1 ≤ h) {m : ℕ} (p : Fin m → Cell) (hp : Enum (Pup h n) p)
    {N : Type*} [AddCommMonoid N] (F : Cell → N) :
    ∑ b ∈ Pcells h n, F b = ∑ j, (F (p j) + F (rot (p j))) := by
  classical
  have e1 : Pup h n = Finset.univ.image p := by
    ext x
    simp [hp.2 x]
  have e2 : ∀ G : Cell → N, ∑ b ∈ Pup h n, G b = ∑ j, G (p j) := by
    intro G
    rw [e1, Finset.sum_image (fun i _ j _ hij => hp.1 hij)]
  rw [Finset.sum_add_distrib, ← e2 F, ← e2 (fun b => F (rot b)),
    ← Finset.sum_filter_add_sum_filter_not (Pcells h n) (fun c => 1 ≤ c.2)]
  congr 1
  refine Finset.sum_nbij' rot rot ?_ ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    refine Finset.mem_filter.2 ⟨(rot_mem_P h n hh c).2 hc1, ?_⟩
    show 1 ≤ 1 - c.2
    omega
  · intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    refine Finset.mem_filter.2 ⟨(rot_mem_P h n hh c).2 hc1, ?_⟩
    show ¬ 1 ≤ 1 - c.2
    omega
  · intro c _
    exact rot_rot c
  · intro c _
    exact rot_rot c
  · intro c _
    rw [rot_rot]

theorem rowsum (h n : ℕ) (hh : 1 ≤ h) {m : ℕ} (p : Fin m → Cell) (hp : Enum (Pup h n) p)
    (μ₀ : ℂ) (k : ℕ) (ε : ℂ) (φ : Cell → Ak μ₀ k) (hs : ∀ c, c ∉ Pcells h n → φ c = 0)
    (hr : rotF φ = ε • φ) (a : Cell) :
    Lop (Xbar μ₀ k) φ a
      = ∑ j, (wA μ₀ k a (p j) + ε • wA μ₀ k a (rot (p j))) * φ (p j) := by
  have hr' : ∀ c, φ (rot c) = ε • φ c := fun c => congrFun hr c
  rw [← sum_wA μ₀ k (Pcells h n) φ hs a, sum_Pcells h n hh p hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr', add_mul, smul_mul_assoc, mul_smul_comm]

theorem Lop_rot {A : Type*} [CommRing A] [Algebra ℂ A] (μ : A) (ε : ℂ) (φ : Cell → A)
    (hr : ∀ c, φ (rot c) = ε • φ c) (a : Cell) : Lop μ φ (rot a) = ε • Lop μ φ a := by
  have r1 : ((rot a).1 + 1, (rot a).2) = rot (a.1 - 1, a.2) := by
    ext <;> simp only [rot] <;> ring
  have r2 : ((rot a).1 - 1, (rot a).2) = rot (a.1 + 1, a.2) := by
    ext <;> simp only [rot] <;> ring
  have r3 : ((rot a).1, (rot a).2 + 1) = rot (a.1, a.2 - 1) := by
    ext <;> simp only [rot] <;> ring
  have r4 : ((rot a).1, (rot a).2 - 1) = rot (a.1, a.2 + 1) := by
    ext <;> simp only [rot] <;> ring
  unfold Lop
  rw [r1, r2, r3, r4, hr, hr, hr, hr]
  simp only [Algebra.smul_def]
  ring

theorem mem_kerA_iff {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ[X]) (μ₀ : ℂ) (k : ℕ)
    (v : Fin m → Ak μ₀ k) :
    v ∈ kerA M μ₀ k ↔
      ∀ i, ∑ j, Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) (M i j) * v j = 0 := by
  simp [kerA, funext_iff, Matrix.mulVec, dotProduct]

theorem finrank_gen (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (μ₀ : ℂ) (k : ℕ) (ε : ℂ) (hε : ε * ε = 1)
    (E : Submodule ℂ (Cell → Ak μ₀ k))
    (hE : ∀ φ, φ ∈ E ↔ φ ∈ kerSub h n (Xbar μ₀ k) ∧ rotF φ = ε • φ)
    (M : Matrix (Fin m) (Fin m) ℂ[X])
    (hM : ∀ i j, Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) (M i j)
      = wA μ₀ k (q i) (p j) + ε • wA μ₀ k (q i) (rot (p j))) :
    Module.finrank ℂ E = Module.finrank ℂ (kerA M μ₀ k) := by
  classical
  have hpU : ∀ j, p j ∈ Pcells h n ∧ 1 ≤ (p j).2 := fun j =>
    Finset.mem_filter.1 ((hp.2 (p j)).2 ⟨j, rfl⟩)
  have hqU : ∀ i, q i ∈ Qcells h n := fun i =>
    (Finset.mem_filter.1 ((hq.2 (q i)).2 ⟨i, rfl⟩)).1
  let F : E →ₗ[ℂ] (Fin m → Ak μ₀ k) := (LinearMap.funLeft ℂ (Ak μ₀ k) p).domRestrict E
  have hF : ∀ (φ : E) j, F φ j = (φ : Cell → Ak μ₀ k) (p j) := fun _ _ => rfl
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ h0
    obtain ⟨⟨hs, -⟩, hr⟩ := (hE φ.1).1 φ.2
    have hr' : ∀ c, φ.1 (rot c) = ε • φ.1 c := fun c => congrFun hr c
    apply Subtype.ext
    funext c
    show φ.1 c = 0
    by_cases hc : c ∈ Pcells h n
    · rcases coverP h n hh p hp c hc with ⟨j, rfl⟩ | ⟨j, hj⟩
      · exact congrFun h0 j
      · have e0 : φ.1 (rot c) = 0 := by
          rw [← hj]
          exact congrFun h0 j
        have : φ.1 c = ε • ε • φ.1 c := by rw [smul_smul, hε, one_smul]
        rw [this, ← hr', e0, smul_zero]
    · exact hs c hc
  have hrange : LinearMap.range F = kerA M μ₀ k := by
    ext v
    rw [mem_kerA_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨φ, rfl⟩ i
      obtain ⟨⟨hs, hk⟩, hr⟩ := (hE φ.1).1 φ.2
      simp only [hM, hF]
      rw [← rowsum h n hh p hp μ₀ k ε φ.1 hs hr (q i)]
      exact (isKer_iff h n _ φ.1 hs).1 hk (q i) (hqU i)
    · intro hv
      let g : Cell → Ak μ₀ k := fun c =>
        if hc : ∃ j, p j = c then v hc.choose
        else if hc' : ∃ j, p j = rot c then ε • v hc'.choose else 0
      have g1 : ∀ j, g (p j) = v j := by
        intro j
        have hc : ∃ j', p j' = p j := ⟨j, rfl⟩
        have e : g (p j) = v hc.choose := dif_pos hc
        rw [e, hp.1 hc.choose_spec]
      have g2 : ∀ j, g (rot (p j)) = ε • v j := by
        intro j
        have hn : ¬ ∃ j', p j' = rot (p j) := by
          rintro ⟨j', hj'⟩
          have h1 := (hpU j').2
          have h2 := (hpU j).2
          rw [hj'] at h1
          have : (rot (p j)).2 = 1 - (p j).2 := rfl
          omega
        have hc : ∃ j', p j' = rot (rot (p j)) := ⟨j, (rot_rot _).symm⟩
        have e : g (rot (p j)) = ε • v hc.choose := (dif_neg hn).trans (dif_pos hc)
        rw [e, hp.1 (hc.choose_spec.trans (rot_rot _))]
      have g3 : ∀ c, c ∉ Pcells h n → g c = 0 := by
        intro c hc
        have hn1 : ¬ ∃ j, p j = c := by
          rintro ⟨j, rfl⟩
          exact hc (hpU j).1
        have hn2 : ¬ ∃ j, p j = rot c := by
          rintro ⟨j, hj⟩
          exact hc ((rot_mem_P h n hh c).1 (hj ▸ (hpU j).1))
        exact (dif_neg hn1).trans (dif_neg hn2)
      have gr : ∀ c, g (rot c) = ε • g c := by
        intro c
        by_cases hc : c ∈ Pcells h n
        · rcases coverP h n hh p hp c hc with ⟨j, rfl⟩ | ⟨j, hj⟩
          · rw [g2, g1]
          · have : c = rot (p j) := by rw [hj, rot_rot]
            rw [this, rot_rot, g1, g2, smul_smul, hε, one_smul]
        · rw [g3 c hc, g3 (rot c) (fun h' => hc ((rot_mem_P h n hh c).1 h')),
            smul_zero]
      have gk : IsKer h n (Xbar μ₀ k) g := by
        rw [isKer_iff h n _ g g3]
        have base : ∀ i, Lop (Xbar μ₀ k) g (q i) = 0 := by
          intro i
          rw [rowsum h n hh p hp μ₀ k ε g g3 (funext gr) (q i)]
          simpa only [hM, g1] using hv i
        intro a ha
        rcases coverQ h n hh q hq a ha with ⟨i, rfl⟩ | ⟨i, hi⟩
        · exact base i
        · have : a = rot (q i) := by rw [hi, rot_rot]
          rw [this, Lop_rot _ ε g gr, base, smul_zero]
      have gE : g ∈ E := (hE g).2 ⟨⟨g3, gk⟩, funext gr⟩
      exact ⟨⟨g, gE⟩, funext fun j => g1 j⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

theorem finrank_Eplus (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (μ₀ : ℂ) (k : ℕ) :
    Module.finrank ℂ (Eplus h n μ₀ k) = Module.finrank ℂ (kerA (MpC q p) μ₀ k) := by
  refine finrank_gen h n hh m q p hq hp μ₀ k 1 (by norm_num) _ (fun φ => ?_) _ (fun i j => ?_)
  · rw [one_smul]
    exact Iff.rfl
  · simp [MpC, wtP, wA, Polynomial.map_add]

theorem finrank_Eminus (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (μ₀ : ℂ) (k : ℕ) :
    Module.finrank ℂ (Eminus h n μ₀ k) = Module.finrank ℂ (kerA (MmC q p) μ₀ k) := by
  refine finrank_gen h n hh m q p hq hp μ₀ k (-1) (by norm_num) _ (fun φ => ?_) _
    (fun i j => ?_)
  · rw [neg_smul, one_smul]
    exact Iff.rfl
  · simp [MmC, wtM, wA, Polynomial.map_sub, sub_eq_add_neg]


end QPillow
