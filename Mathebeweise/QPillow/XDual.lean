/-
Module XD: solutions on the whole strip and the duality argument
(`pillow/q-Kissen-Hanusa-exakt.md`, Lemma 3.1' and Lemma 4.2, at finite level).
-/
import Mathebeweise.QPillow.XDefs

open Polynomial

namespace QPillow

variable {A : Type*} [CommRing A]

namespace XDual

open Shift

/-- (★) at `q` only reads the values on strip cells of the two neighbouring levels. -/
theorem eqnAt_congr (h n : ℕ) (μ : A) (ψ1 ψ2 : Cell → A) (q : Cell)
    (he : ∀ c, inStrip h n c → (lvl c = lvl q + 1 ∨ lvl c = lvl q - 1) → ψ1 c = ψ2 c)
    (e : eqnAt h n μ ψ2 q) : eqnAt h n μ ψ1 q := by
  have k : ∀ c, (lvl c = lvl q + 1 ∨ lvl c = lvl q - 1) → extS h n ψ1 c = extS h n ψ2 c := by
    intro c hc
    simp only [extS]
    split_ifs with hi
    · exact he c hi hc
    · rfl
  unfold eqnAt at *
  rw [k _ (Or.inl (by simp only [lvl]; ring)), k _ (Or.inr (by simp only [lvl]; ring)),
    k _ (Or.inl (by simp only [lvl]; ring)), k _ (Or.inr (by simp only [lvl]; ring))]
  exact e

theorem fullExt_high (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) {c : Cell}
    (hl : -(n : ℤ) ≤ lvl c) : fullExt h n hh hn μ φ c = fwdExt h n hh hn μ φ c := by
  simp only [fullExt, hl, ↓reduceIte]

theorem fullExt_low (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) {c : Cell}
    (hc : IsPS h n c) (hle : lvl c ≤ n) :
    fullExt h n hh hn μ φ c = fwdExt h n hh hn μ (rotK h n hh μ φ) (rot c) := by
  unfold fullExt
  split_ifs with hl
  · have hP := P_of_FH h n hh ⟨hc.1, hc.2, hl⟩ hle
    rw [fwdExt_P h n hh hn μ φ c hP,
      fwdExt_P h n hh hn μ _ _ ((rot_mem_P h n hh c).2 hP), rotK_apply, rot_rot]
  · rfl

theorem IsQS_of_Q (h n : ℕ) (hh : 1 ≤ h) {q : Cell} (hq : q ∈ Qcells h n) : IsQS h n q := by
  simp only [Qcells, Finset.mem_filter, mem_region_iff h n hh] at hq
  exact And.intro hq.2 hq.1.2

/-! ### The pairing -/

theorem pair_eq (a : Cell →₀ A) (ψ : Cell → A) :
    pair a ψ = Finsupp.linearCombination A ψ a := by
  rw [Finsupp.linearCombination_apply]; rfl

theorem pair_add (a b : Cell →₀ A) (ψ : Cell → A) : pair (a + b) ψ = pair a ψ + pair b ψ := by
  simp only [pair_eq, map_add]

theorem pair_smul (x : A) (a : Cell →₀ A) (ψ : Cell → A) : pair (x • a) ψ = x * pair a ψ := by
  simp only [pair_eq, map_smul, smul_eq_mul]

theorem pair_zero (ψ : Cell → A) : pair (0 : Cell →₀ A) ψ = 0 := by
  simp only [pair_eq, map_zero]

theorem pair_single (c : Cell) (x : A) (ψ : Cell → A) : pair (Finsupp.single c x) ψ = x * ψ c := by
  rw [pair_eq, Finsupp.linearCombination_single, smul_eq_mul]

theorem pair_sgl (h n : ℕ) (ψ : Cell → A) (c : Cell) :
    pair (sgl h n c : Cell →₀ A) ψ = extS h n ψ c := by
  unfold sgl extS
  split_ifs
  · rw [pair_single, one_mul]
  · exact pair_zero ψ

theorem pair_gen (h n : ℕ) (μ : A) (ψ : Cell → A) (d : Cell) :
    pair (gen h n μ d) ψ = extS h n ψ (d.1 + 1, d.2) + extS h n ψ (d.1 - 1, d.2)
      + μ * (extS h n ψ (d.1, d.2 + 1) + extS h n ψ (d.1, d.2 - 1)) := by
  simp only [gen, pair_add, pair_smul, pair_sgl]

/-- Factorisation through the range, followed by extension. -/
theorem exists_factor {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) (p : M →ₗ[A] A) (hker : LinearMap.ker f ≤ LinearMap.ker p)
    (hExt : ∀ (S : Submodule A N) (g : S →ₗ[A] A), ∃ g' : N →ₗ[A] A, ∀ x : S, g' x = g x) :
    ∃ ξ' : N →ₗ[A] A, ∀ x, ξ' (f x) = p x := by
  obtain ⟨ξ', hξ'⟩ := hExt (LinearMap.range f)
    (((LinearMap.ker f).liftQ p hker).comp f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨ξ', fun x => ?_⟩
  refine (hξ' ⟨f x, LinearMap.mem_range_self f x⟩).trans ?_
  show ((LinearMap.ker f).liftQ p hker)
    (f.quotKerEquivRange.symm ⟨f x, LinearMap.mem_range_self f x⟩) = p x
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

end XDual

open Shift XDual

theorem fullExt_sol (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    IsSol h n μ (fullExt h n hh hn μ φ) := by
  intro q hq
  obtain ⟨hp, hi⟩ := hq
  by_cases hl : -(n : ℤ) < lvl q
  · refine eqnAt_congr h n μ _ (fwdExt h n hh hn μ φ) q ?_ (fwdExt_fwd h n hh hn μ φ q hp hi hl)
    intro c _ hc
    exact fullExt_high h n hh hn μ φ (by omega)
  · refine eqnAt_congr h n μ _ (rotF (fwdExt h n hh hn μ (rotK h n hh μ φ))) q ?_
      ((eqnAt_rotF h n μ _ q).2 (fwdExt_fwd h n hh hn μ _ (rot q) (by rw [lvl_rot]; omega)
        ((inStrip_rot h n q).2 hi) (by rw [lvl_rot]; omega)))
    intro c hci hc
    exact fullExt_low h n hh hn μ φ (And.intro (by omega) hci) (by omega)

theorem fullExt_P (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    ∀ c ∈ Pcells h n, fullExt h n hh hn μ φ c = φ.1 c := by
  intro c hc
  rw [fullExt_high h n hh hn μ φ (FH_of_P h n hh hc).2.2]
  exact fwdExt_P h n hh hn μ φ c hc

theorem fullExt_unique (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ)
    (ψ : Cell → A) (hψ : IsSol h n μ ψ) (he : ∀ c ∈ Pcells h n, ψ c = φ.1 c) :
    ∀ c, IsPS h n c → ψ c = fullExt h n hh hn μ φ c := by
  intro c hc
  obtain ⟨hc1, hc2⟩ := hc
  by_cases hl : -(n : ℤ) ≤ lvl c
  · rw [fullExt_high h n hh hn μ φ hl]
    exact (fwdExt_unique h n hh hn μ φ ψ (fun q a b _ => hψ q (And.intro a b)) he c
      ⟨hc1, hc2, hl⟩).symm
  · have key := fwdExt_unique h n hh hn μ (rotK h n hh μ φ) (rotF ψ)
      (fun q a b _ => (eqnAt_rotF h n μ ψ q).2
        (hψ (rot q) (And.intro (by rw [lvl_rot]; omega) ((inStrip_rot h n q).2 b))))
      (fun c hc => he _ ((rot_mem_P h n hh c).2 hc))
      (rot c) ⟨by rw [lvl_rot]; omega, (inStrip_rot h n c).2 hc2, by rw [lvl_rot]; omega⟩
    simp only [fullExt, hl, ↓reduceIte]
    rw [key]
    show ψ c = ψ (rot (rot c))
    rw [rot_rot]

theorem fullExt_T0 (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    ∀ c, IsPS h n c →
      fullExt h n hh hn μ (Shift.T0 h n hh hn μ φ) c = fullExt h n hh hn μ φ (Shift.sh h c) := by
  intro c hc
  refine (fullExt_unique h n hh hn μ (T0 h n hh hn μ φ)
    (fun c => fullExt h n hh hn μ φ (sh h c)) ?_ ?_ c hc).symm
  · intro q hq
    obtain ⟨hq1, hq2⟩ := hq
    exact (eqnAt_sh h n μ _ q).2 (fullExt_sol h n hh hn μ φ (sh h q)
      (And.intro (by rw [lvl_sh]; omega) ((inStrip_sh h n q).2 hq2)))
  · intro c hc
    have hl : -(n : ℤ) ≤ lvl (sh h c) := by
      have := (FH_of_P h n hh hc).2.2
      rw [lvl_sh]; omega
    show fullExt h n hh hn μ φ (sh h c) = _
    rw [T0_apply_P h n hh hn μ φ hc, fullExt_high h n hh hn μ φ hl]

theorem fullExt_rot (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ) :
    ∀ c, IsPS h n c →
      fullExt h n hh hn μ (rotK h n hh μ φ) c = fullExt h n hh hn μ φ (rot c) := by
  intro c hc
  refine (fullExt_unique h n hh hn μ (rotK h n hh μ φ)
    (rotF (fullExt h n hh hn μ φ)) ?_ ?_ c hc).symm
  · intro q hq
    obtain ⟨hq1, hq2⟩ := hq
    exact (eqnAt_rotF h n μ _ q).2 (fullExt_sol h n hh hn μ φ (rot q)
      (And.intro (by rw [lvl_rot]; omega) ((inStrip_rot h n q).2 hq2)))
  · intro c hc
    exact fullExt_P h n hh hn μ φ (rot c) ((rot_mem_P h n hh c).2 hc)

theorem fullExt_add (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ ψ : kerSub h n μ) :
    ∀ c, IsPS h n c →
      fullExt h n hh hn μ (φ + ψ) c = fullExt h n hh hn μ φ c + fullExt h n hh hn μ ψ c := by
  intro c hc
  refine (fullExt_unique h n hh hn μ (φ + ψ)
    (fullExt h n hh hn μ φ + fullExt h n hh hn μ ψ) ?_ ?_ c hc).symm
  · intro q hq
    exact eqnAt_add h n μ _ _ q (fullExt_sol h n hh hn μ φ q hq) (fullExt_sol h n hh hn μ ψ q hq)
  · intro c hc
    simp only [Pi.add_apply, fullExt_P h n hh hn μ _ c hc, Submodule.coe_add]

theorem fullExt_smul (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (a : A) (φ : kerSub h n μ) :
    ∀ c, IsPS h n c → fullExt h n hh hn μ (a • φ) c = a * fullExt h n hh hn μ φ c := by
  intro c hc
  refine (fullExt_unique h n hh hn μ (a • φ) (a • fullExt h n hh hn μ φ) ?_ ?_ c hc).symm
  · intro q hq
    exact eqnAt_smul h n μ a _ q (fullExt_sol h n hh hn μ φ q hq)
  · intro c hc
    simp only [Pi.smul_apply, fullExt_P h n hh hn μ _ c hc, Submodule.coe_smul]

/-- A solution on the strip pairs to zero with the relations. -/
theorem pair_Grel (h n : ℕ) (μ : A) (ψ : Cell → A) (hψ : IsSol h n μ ψ)
    (g : Cell →₀ A) (hg : g ∈ Grel h n μ) : pair g ψ = 0 := by
  unfold Grel at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    rw [pair_gen]
    exact hψ d hd
  | zero => exact pair_zero ψ
  | add x y _ _ hx hy => rw [pair_add, hx, hy, add_zero]
  | smul a x _ hx => rw [pair_smul, hx, mul_zero]

/-- Duality: if `η` pairs to zero with all of `ker (Θ - ε)` (modulo relations), then `η` lies in the
image of `T - ε`.  `hExt` is the injectivity of `A` as a module over itself. -/
theorem duality (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A)
    (hExt : ∀ (S : Submodule A (Cell →₀ A)) (g : S →ₗ[A] A),
      ∃ g' : (Cell →₀ A) →ₗ[A] A, ∀ x : S, g' x = g x)
    (η : kerSub h n μ)
    (H : ∀ a : Cell →₀ A, IsC1 h n μ ε a → pair a (fullExt h n hh hn μ η) = 0) :
    ∃ ψ : kerSub h n μ, η = Shift.T0 h n hh hn μ ψ - ε • ψ := by
  classical
  let Ps : Submodule A (Cell →₀ A) := Finsupp.supported A A {c | IsPS h n c}
  let D : (Cell →₀ A) →ₗ[A] (Cell →₀ A) := shS h - ε • LinearMap.id
  let f : (Ps × Grel h n μ) →ₗ[A] (Cell →₀ A) :=
    (D.comp Ps.subtype).coprod (Grel h n μ).subtype
  let p : (Ps × Grel h n μ) →ₗ[A] A :=
    ((Finsupp.linearCombination A (fullExt h n hh hn μ η)).comp Ps.subtype).comp
      (LinearMap.fst A _ _)
  have hker : LinearMap.ker f ≤ LinearMap.ker p := by
    rintro ⟨a, g⟩ hx
    rw [LinearMap.mem_ker] at hx ⊢
    have hx' : shS h (a : Cell →₀ A) - ε • (a : Cell →₀ A) + (g : Cell →₀ A) = 0 := hx
    show Finsupp.linearCombination A (fullExt h n hh hn μ η) (a : Cell →₀ A) = 0
    rw [← pair_eq]
    apply H
    refine ⟨fun c hc => ?_, ?_⟩
    · exact (Finsupp.mem_supported A _).1 a.2 hc
    · rw [eq_neg_of_add_eq_zero_left hx']
      exact neg_mem g.2
  obtain ⟨ξ', key⟩ := exists_factor (M := Ps × Grel h n μ) (N := Cell →₀ A) f p hker hExt
  let ψ₁ : Cell → A := fun c => ξ' (Finsupp.single c 1)
  have hξ : ∀ a, ξ' a = pair a ψ₁ := by
    have e : ξ' = Finsupp.linearCombination A ψ₁ := by
      apply Finsupp.lhom_ext
      intro c b
      rw [Finsupp.linearCombination_single]
      show ξ' (Finsupp.single c b) = b • ξ' (Finsupp.single c 1)
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    intro a
    rw [pair_eq, e]
  have hsol : IsSol h n μ ψ₁ := by
    intro d hd
    have hg : gen h n μ d ∈ Grel h n μ := Submodule.subset_span ⟨d, hd, rfl⟩
    have e := key (0, ⟨gen h n μ d, hg⟩)
    have e1 : f (0, ⟨gen h n μ d, hg⟩) = gen h n μ d := by simp [f]
    have e2 : p (0, ⟨gen h n μ d, hg⟩) = 0 := by simp [p]
    rw [e1, e2, hξ, pair_gen] at e
    exact e
  let ψ : kerSub h n μ :=
    ⟨Shift.res h n ψ₁, Shift.res_mem h n hh μ ψ₁ (fun q hq => hsol q (IsQS_of_Q h n hh hq))⟩
  have hψP : ∀ c ∈ Pcells h n, ψ₁ c = ψ.1 c := by
    intro c hc
    show ψ₁ c = Shift.res h n ψ₁ c
    simp only [Shift.res, hc, ↓reduceIte]
  have hfull : ∀ c, IsPS h n c → ψ₁ c = fullExt h n hh hn μ ψ c :=
    fullExt_unique h n hh hn μ ψ ψ₁ hsol hψP
  refine ⟨ψ, ?_⟩
  apply Subtype.ext
  funext c
  simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hc : c ∈ Pcells h n
  · have hF := FH_of_P h n hh hc
    have hPS : IsPS h n c := And.intro hF.1 hF.2.1
    have hPS' : IsPS h n (sh h c) :=
      And.intro (by rw [lvl_sh]; have := hF.1; omega) ((inStrip_sh h n c).2 hF.2.1)
    have hl : -(n : ℤ) ≤ lvl (sh h c) := by
      have := hF.2.2
      rw [lvl_sh]; omega
    have hsup : (Finsupp.single c (1 : A)) ∈ Ps := Finsupp.single_mem_supported A 1 hPS
    have e := key (⟨Finsupp.single c 1, hsup⟩, 0)
    have e1 : f (⟨Finsupp.single c 1, hsup⟩, 0)
        = Finsupp.single (sh h c) 1 - ε • Finsupp.single c 1 := by
      simp [f, D, shS]
    have e2 : p (⟨Finsupp.single c 1, hsup⟩, 0) = fullExt h n hh hn μ η c := by
      simp [p]
    rw [e1, e2, map_sub, map_smul, smul_eq_mul] at e
    rw [T0_apply_P h n hh hn μ ψ hc, ← fullExt_high h n hh hn μ ψ hl, ← hfull _ hPS',
      ← hψP c hc, ← fullExt_P h n hh hn μ η c hc]
    exact e.symm
  · rw [η.2.1 c hc, T0_apply_not_P h n hh hn μ ψ hc, ψ.2.1 c hc]
    simp

end QPillow
