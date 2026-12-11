/-
Module G: the product over non-symmetric triples containing 0 is the square of an integer.
-/
import Mathebeweise.Pillow.Common

namespace Pillow

namespace GaloisAux

open Finset

/-- Product over a set with a fixed-point-free involution: square of the product over
representatives. -/
lemma prod_invol {α M : Type*} [CommMonoid M] (s : Finset α) (ν : α → α) (rk : α → ℕ)
    (hrk : Function.Injective rk) (hs : ∀ T ∈ s, ν T ∈ s) (hinv : ∀ T ∈ s, ν (ν T) = T)
    (hfix : ∀ T ∈ s, ν T ≠ T) (f : α → M) (hf : ∀ T ∈ s, f (ν T) = f T) :
    ∏ T ∈ s, f T = (∏ T ∈ s.filter (fun T => rk T < rk (ν T)), f T) ^ 2 := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun T => rk T < rk (ν T)), sq]
  congr 1
  refine Finset.prod_nbij' ν ν ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_filter] at hT ⊢
    refine ⟨hs T hT.1, ?_⟩
    rw [hinv T hT.1]
    have h1 := hfix T hT.1
    have h2 : rk (ν T) ≠ rk T := fun h => h1 (hrk h)
    omega
  · intro T hT
    rw [mem_filter] at hT ⊢
    refine ⟨hs _ hT.1, ?_⟩
    rw [hinv _ hT.1]
    omega
  · intro T hT
    exact hinv T (mem_filter.1 hT).1
  · intro T hT
    exact hinv T (mem_filter.1 hT).1
  · intro T hT
    exact (hf T (mem_filter.1 hT).1).symm

variable {N : ℕ} [NeZero N]

/-- The factor `1 + S_T * S_{-T}` over any commutative ring. -/
def E {L : Type*} [CommRing L] (z : L) (T : Finset (ZMod N)) : L :=
  1 + (∑ a ∈ T, z ^ a.val) * (∑ a ∈ T, z ^ (-a).val)

/-- The real factor. -/
noncomputable def Rf (z : ℂ) (T : Finset (ZMod N)) : ℝ :=
  1 + Complex.normSq (∑ a ∈ T, z ^ a.val)

lemma chi_add {L : Type*} [CommRing L] {z : L} (hz : z ^ N = 1) (a b : ZMod N) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hz]

lemma chi_mul {L : Type*} [CommRing L] {z : L} (hz : z ^ N = 1) (a b : ZMod N) :
    z ^ (a * b).val = (z ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, ← pow_mul, ← pow_eq_pow_mod _ hz]

lemma chi_neg {L : Type*} [CommRing L] {z : L} (hz : z ^ N = 1) (a : ZMod N) :
    z ^ a.val * z ^ (-a).val = 1 := by
  rw [← chi_add hz, add_neg_cancel, ZMod.val_zero, pow_zero]

omit [NeZero N] in
lemma umul_inj (u : (ZMod N)ˣ) : Function.Injective (fun a : ZMod N => (u : ZMod N) * a) :=
  u.isUnit.mul_right_injective

lemma E_neg {L : Type*} [CommRing L] (z : L) (T : Finset (ZMod N)) :
    E z (T.image Neg.neg) = E z T := by
  unfold E
  rw [sum_image (fun x _ y _ h => neg_injective h), sum_image (fun x _ y _ h => neg_injective h)]
  simp only [neg_neg]
  rw [mul_comm]

lemma E_mul {L : Type*} [CommRing L] {z : L} (hz : z ^ N = 1) (u : (ZMod N)ˣ)
    (T : Finset (ZMod N)) :
    E (z ^ (u : ZMod N).val) T = E z (T.image (fun a => (u : ZMod N) * a)) := by
  unfold E
  rw [sum_image (fun x _ y _ h => umul_inj u h),
    sum_image (fun x _ y _ h => umul_inj u h)]
  congr 2
  · exact sum_congr rfl fun a _ => (chi_mul hz _ _).symm
  · refine sum_congr rfl fun a _ => ?_
    rw [← mul_neg, chi_mul hz]

lemma E_eq_Rf {z : ℂ} (hz : z ^ N = 1) (T : Finset (ZMod N)) :
    E z T = ((Rf z T : ℝ) : ℂ) := by
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (NeZero.ne N)
  have hc : ∀ a : ZMod N, (starRingEnd ℂ) (z ^ a.val) = z ^ (-a).val := by
    intro a
    rw [map_pow, ← Complex.inv_eq_conj hn, inv_pow]
    exact inv_eq_of_mul_eq_one_right (chi_neg hz a)
  unfold E Rf
  rw [Complex.ofReal_add, Complex.ofReal_one, ← Complex.mul_conj, map_sum]
  simp only [hc]

lemma Rf_pos (z : ℂ) (T : Finset (ZMod N)) : 0 < Rf z T := by
  unfold Rf
  have := Complex.normSq_nonneg (∑ a ∈ T, z ^ a.val)
  linarith

/-- Symmetric: some reflection `a ↦ r - a` fixes `T`. -/
def Sym (T : Finset (ZMod N)) : Prop := ∃ r : ZMod N, T.image (fun a => r - a) = T

lemma image_mul_inv (u : (ZMod N)ˣ) (T : Finset (ZMod N)) :
    (T.image (fun a => (u : ZMod N) * a)).image (fun a => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * a) = T := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := T)]
  refine image_congr fun a _ => ?_
  simp

lemma sym_of_sym_mul (u : (ZMod N)ˣ) (T : Finset (ZMod N))
    (h : Sym (T.image (fun a => (u : ZMod N) * a))) : Sym T := by
  obtain ⟨r, hr⟩ := h
  refine ⟨((u⁻¹ : (ZMod N)ˣ) : ZMod N) * r, ?_⟩
  have h1 : T.image (fun a => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * r - a)
      = ((T.image (fun a => (u : ZMod N) * a)).image (fun a => r - a)).image
        (fun a => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * a) := by
    rw [image_image, image_image]
    refine image_congr fun a _ => ?_
    simp [mul_sub]
  rw [h1, hr, image_mul_inv]

lemma sym_of_sym_neg (T : Finset (ZMod N)) (h : Sym (T.image Neg.neg)) : Sym T := by
  obtain ⟨r, hr⟩ := h
  refine ⟨-r, ?_⟩
  have h1 : T.image (fun a => -r - a)
      = ((T.image Neg.neg).image (fun a => r - a)).image Neg.neg := by
    rw [image_image, image_image]
    refine image_congr fun a _ => ?_
    simp
    ring
  rw [h1, hr, image_image]
  conv_rhs => rw [← image_id (s := T)]
  refine image_congr fun a _ => ?_
  simp

lemma sym_of_neg_eq (T : Finset (ZMod N)) (h : T.image Neg.neg = T) : Sym T := by
  refine ⟨0, ?_⟩
  conv_rhs => rw [← h]
  refine image_congr fun a _ => ?_
  simp

open Classical in
/-- Non-symmetric triples containing 0, in `ZMod N`. -/
noncomputable def NS (N : ℕ) [NeZero N] : Finset (Finset (ZMod N)) :=
  Finset.univ.filter (fun T => T.card = 3 ∧ 0 ∈ T ∧ ¬ Sym T)

lemma mem_NS {T : Finset (ZMod N)} : T ∈ NS N ↔ T.card = 3 ∧ 0 ∈ T ∧ ¬ Sym T := by
  simp [NS]

lemma mul_mem_NS (u : (ZMod N)ˣ) {T : Finset (ZMod N)} (hT : T ∈ NS N) :
    T.image (fun a => (u : ZMod N) * a) ∈ NS N := by
  rw [mem_NS] at hT ⊢
  refine ⟨?_, ?_, fun h => hT.2.2 (sym_of_sym_mul u T h)⟩
  · rw [card_image_of_injective _ (umul_inj u)]; exact hT.1
  · exact mem_image.2 ⟨0, hT.2.1, mul_zero _⟩

lemma neg_mem_NS {T : Finset (ZMod N)} (hT : T ∈ NS N) : T.image Neg.neg ∈ NS N := by
  rw [mem_NS] at hT ⊢
  refine ⟨?_, ?_, fun h => hT.2.2 (sym_of_sym_neg T h)⟩
  · rw [card_image_of_injective _ neg_injective]; exact hT.1
  · exact mem_image.2 ⟨0, hT.2.1, neg_zero⟩

lemma prod_mul {M : Type*} [CommMonoid M] (u : (ZMod N)ˣ) (f : Finset (ZMod N) → M) :
    ∏ T ∈ NS N, f (T.image (fun a => (u : ZMod N) * a)) = ∏ T ∈ NS N, f T := by
  refine Finset.prod_nbij' (fun T => T.image (fun a => (u : ZMod N) * a))
    (fun T => T.image (fun a => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * a)) ?_ ?_ ?_ ?_ ?_
  · intro T hT; exact mul_mem_NS u hT
  · intro T hT; exact mul_mem_NS u⁻¹ hT
  · intro T _; exact image_mul_inv u T
  · intro T _
    have := image_mul_inv u⁻¹ T
    rwa [inv_inv] at this
  · intro T _; rfl

/-- An injective rank on finsets, to choose representatives. -/
noncomputable def rk (T : Finset (ZMod N)) : ℕ := (Fintype.equivFin (Finset (ZMod N)) T : ℕ)

lemma rk_inj : Function.Injective (rk (N := N)) :=
  Fin.val_injective.comp (Equiv.injective _)

/-- Representatives. -/
noncomputable def Reps (N : ℕ) [NeZero N] : Finset (Finset (ZMod N)) :=
  (NS N).filter (fun T => rk T < rk (T.image Neg.neg))

lemma prod_NS_sq {M : Type*} [CommMonoid M] (f : Finset (ZMod N) → M)
    (hf : ∀ T, f (T.image Neg.neg) = f T) :
    ∏ T ∈ NS N, f T = (∏ T ∈ Reps N, f T) ^ 2 := by
  refine prod_invol (NS N) (fun T => T.image Neg.neg) rk rk_inj (fun T hT => neg_mem_NS hT)
    ?_ ?_ f (fun T _ => hf T)
  · intro T _
    rw [image_image]
    conv_rhs => rw [← image_id (s := T)]
    refine image_congr fun a _ => ?_
    simp
  · intro T hT h
    exact (mem_NS.1 hT).2.2 (sym_of_neg_eq T h)

/-- The real number `λ(z)`. -/
noncomputable def lam (z : ℂ) : ℝ := ∏ T ∈ Reps N, Rf z T

lemma lam_pos (z : ℂ) : 0 < lam (N := N) z := prod_pos fun T _ => Rf_pos z T

lemma Rf_neg {z : ℂ} (hz : z ^ N = 1) (T : Finset (ZMod N)) :
    Rf z (T.image Neg.neg) = Rf z T := by
  apply Complex.ofReal_injective
  rw [← E_eq_Rf hz, ← E_eq_Rf hz, E_neg]

lemma lam_sq {z : ℂ} (hz : z ^ N = 1) : ∏ T ∈ NS N, Rf z T = lam (N := N) z ^ 2 :=
  prod_NS_sq (Rf z) (Rf_neg hz)

lemma lam_eq {z w : ℂ} (hz : IsPrimitiveRoot z N) (hw : IsPrimitiveRoot w N) :
    lam (N := N) w = lam (N := N) z := by
  obtain ⟨k, hk, rfl⟩ := hz.eq_pow_of_pow_eq_one hw.pow_eq_one
  have hcop : k.Coprime N := (hz.pow_iff_coprime (NeZero.pos N) k).1 hw
  set u : (ZMod N)ˣ := ZMod.unitOfCoprime k hcop with hu
  have hval : (u : ZMod N).val = k := by
    rw [hu, ZMod.coe_unitOfCoprime, ZMod.val_cast_of_lt hk]
  have h1 : ∀ T : Finset (ZMod N), Rf (z ^ k) T = Rf z (T.image (fun a => (u : ZMod N) * a)) := by
    intro T
    apply Complex.ofReal_injective
    rw [← E_eq_Rf hw.pow_eq_one, ← E_eq_Rf hz.pow_eq_one, ← E_mul hz.pow_eq_one, hval]
  have h2 : lam (N := N) (z ^ k) ^ 2 = lam (N := N) z ^ 2 := by
    rw [← lam_sq hw.pow_eq_one, ← lam_sq hz.pow_eq_one]
    simp only [h1]
    exact prod_mul u (Rf z)
  exact (sq_eq_sq₀ (lam_pos _).le (lam_pos _).le).1 h2

lemma rot_neg_val (r : ℕ) (T : Finset (ZMod N)) :
    rot N r (neg N (T.image ZMod.val)) = (T.image (fun a => (r : ZMod N) - a)).image ZMod.val := by
  unfold rot neg
  rw [image_image, image_image, image_image]
  refine image_congr fun a _ => ?_
  simp only [Function.comp_apply]
  rw [sub_eq_neg_add, ZMod.val_add, ZMod.neg_val', ZMod.val_natCast, Nat.add_mod_mod]

lemma isSym_iff (T : Finset (ZMod N)) : IsSym N (T.image ZMod.val) ↔ Sym T := by
  constructor
  · rintro ⟨r, -, hr⟩
    rw [rot_neg_val] at hr
    exact ⟨r, image_injective (ZMod.val_injective N) hr⟩
  · rintro ⟨r, hr⟩
    refine ⟨r.val, ZMod.val_lt r, ?_⟩
    rw [rot_neg_val, ZMod.natCast_zmod_val, hr]

open Classical in
lemma filter_eq : (triples N).filter (fun T => 0 ∈ T ∧ ¬ IsSym N T)
    = (NS N).image (fun T => T.image ZMod.val) := by
  ext T
  simp only [mem_filter, mem_image, triples, mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, h0, hsym⟩
    have hT : (T.image (Nat.cast : ℕ → ZMod N)).image ZMod.val = T := by
      rw [image_image]
      conv_rhs => rw [← image_id (s := T)]
      refine image_congr fun a ha => ?_
      simp only [Function.comp_apply, id]
      exact ZMod.val_cast_of_lt (mem_range.1 (hsub ha))
    refine ⟨T.image (Nat.cast : ℕ → ZMod N), ?_, hT⟩
    rw [mem_NS]
    refine ⟨?_, ?_, ?_⟩
    · rw [← card_image_of_injective _ (ZMod.val_injective N), hT, hcard]
    · exact mem_image.2 ⟨0, h0, Nat.cast_zero⟩
    · intro h
      apply hsym
      rw [← hT]
      exact (isSym_iff _).2 h
  · rintro ⟨T', hT', rfl⟩
    rw [mem_NS] at hT'
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (ZMod.val_lt a)
    · rw [card_image_of_injective _ (ZMod.val_injective N)]; exact hT'.1
    · exact mem_image.2 ⟨0, hT'.2.1, ZMod.val_zero⟩
    · exact fun h => hT'.2.2 ((isSym_iff _).1 h)

/-- The element of the cyclotomic field. -/
lemma map_lamK {K : Type*} [Field K] (ψ : K →+* ℂ) {y : K} (hy : IsPrimitiveRoot y N) :
    ψ (∏ T ∈ Reps N, E y T) = ((lam (N := N) (zeta N) : ℝ) : ℂ) := by
  have hp : IsPrimitiveRoot (ψ y) N := hy.map_of_injective ψ.injective
  have hζ : IsPrimitiveRoot (zeta N) N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  rw [lam_eq hp hζ, lam, Complex.ofReal_prod, map_prod]
  refine prod_congr rfl fun T _ => ?_
  rw [← E_eq_Rf hp.pow_eq_one]
  simp only [E, map_add, map_one, map_mul, map_sum, map_pow]

lemma lam_int : ∃ m : ℤ, lam (N := N) (zeta N) = (m : ℝ) := by
  have : NeZero ((N : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.2 (NeZero.ne N)⟩
  have hcyc : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    CyclotomicField.isCyclotomicExtension N ℚ
  have hy : IsPrimitiveRoot (IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ)) N :=
    IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)
  set y : (CyclotomicField N ℚ) := IsCyclotomicExtension.zeta N ℚ (CyclotomicField N ℚ) with hydef
  set x : (CyclotomicField N ℚ) := ∏ T ∈ Reps N, E y T with hx
  have : IsGalois ℚ (CyclotomicField N ℚ) := IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  have : FiniteDimensional ℚ (CyclotomicField N ℚ) := IsCyclotomicExtension.finiteDimensional {N} ℚ (CyclotomicField N ℚ)
  let φ : (CyclotomicField N ℚ) →+* ℂ := (IsAlgClosed.lift : (CyclotomicField N ℚ) →ₐ[ℚ] ℂ).toRingHom
  have hfix : ∀ σ : (CyclotomicField N ℚ) ≃ₐ[ℚ] (CyclotomicField N ℚ), σ x = x := by
    intro σ
    apply φ.injective
    have h1 := map_lamK (φ.comp (σ : (CyclotomicField N ℚ) →+* (CyclotomicField N ℚ))) hy
    have h2 := map_lamK φ hy
    rw [RingHom.comp_apply] at h1
    exact h1.trans h2.symm
  have hbot : x ∈ (⊥ : IntermediateField ℚ (CyclotomicField N ℚ)) := (IsGalois.mem_bot_iff_fixed x).2 hfix
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 hbot
  have hyint : IsIntegral ℤ y := hy.isIntegral (NeZero.pos N)
  have hxint : IsIntegral ℤ x := by
    refine IsIntegral.prod _ fun T _ => ?_
    exact isIntegral_one.add
      ((IsIntegral.sum _ fun a _ => hyint.pow _).mul (IsIntegral.sum _ fun a _ => hyint.pow _))
  rw [← hq, isIntegral_algebraMap_iff] at hxint
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxint
  refine ⟨m, ?_⟩
  have h2 := map_lamK φ hy
  rw [← hx, ← hq, ← hm] at h2
  have h3 : φ (algebraMap ℚ (CyclotomicField N ℚ) (algebraMap ℤ ℚ m)) = (m : ℂ) := by simp
  rw [h3] at h2
  exact_mod_cast h2.symm

end GaloisAux

open Classical in
theorem nonsym_prod_sq (N : ℕ) (hN : 3 ≤ N) :
    ∃ l : ℕ, ∏ T ∈ (triples N).filter (fun T => 0 ∈ T ∧ ¬ IsSym N T),
        (1 + Complex.normSq (Ssum N T)) = (l : ℝ) ^ 2 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨m, hm⟩ := GaloisAux.lam_int (N := N)
  have hpos : (0 : ℝ) < m := hm ▸ GaloisAux.lam_pos _
  have hm0 : 0 ≤ m := by exact_mod_cast hpos.le
  refine ⟨m.natAbs, ?_⟩
  have hζ : IsPrimitiveRoot (zeta N) N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  rw [GaloisAux.filter_eq,
    Finset.prod_image (fun x _ y _ h => Finset.image_injective (ZMod.val_injective N) h)]
  have h1 : ∀ T : Finset (ZMod N),
      1 + Complex.normSq (Ssum N (T.image ZMod.val)) = GaloisAux.Rf (zeta N) T := by
    intro T
    unfold Ssum GaloisAux.Rf
    rw [Finset.sum_image (fun x _ y _ h => ZMod.val_injective N h)]
  simp only [h1]
  rw [GaloisAux.lam_sq hζ.pow_eq_one, hm]
  have : ((m.natAbs : ℕ) : ℝ) = (m : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hm0]
  rw [this]

end Pillow
