/-
Module M2: the core divisibility (Section 6 of `pillow/q-Kissen-Beweis.md`).
-/
import Mathebeweise.QPillow.Shift
import Mathebeweise.QPillow.LinAlg
import Mathebeweise.QPillow.KerIdent
import Mathebeweise.QPillow.DetZero

open Polynomial

namespace QPillow

/-! ### Divisibility from root multiplicities -/

theorem dvd_of_rootMultiplicity_le (P Q : ℂ[X]) (hP : P ≠ 0)
    (hle : ∀ μ₀ : ℂ, P.rootMultiplicity μ₀ ≤ Q.rootMultiplicity μ₀) : P ∣ Q := by
  classical
  refine (IsAlgClosed.splits P).dvd_of_roots_le_roots hP ?_
  rw [Multiset.le_iff_count]
  intro μ₀
  rw [count_roots, count_roots]
  exact hle μ₀

theorem map_cast_injective : Function.Injective (Polynomial.map (Int.castRingHom ℂ)) :=
  Polynomial.map_injective _ (RingHom.injective_int _)

/-- Descent from `ℂ[X]` to `ℤ[X]` for a divisor whose constant term is a unit. -/
theorem int_dvd_of_map_dvd (P Q : ℤ[X]) (hP : IsUnit (P.eval 0))
    (hdvd : P.map (Int.castRingHom ℂ) ∣ Q.map (Int.castRingHom ℂ)) : P ∣ Q := by
  have hprim : P.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    rintro r ⟨g, hg⟩
    have h1 : P.eval 0 = r * g.eval 0 := by rw [hg]; simp
    rw [h1] at hP
    exact isUnit_of_mul_isUnit_left hP
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast P Q hprim]
  have e : ∀ p : ℤ[X], p.map (Int.castRingHom ℂ) =
      (p.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by
    intro p
    rw [Polynomial.map_map]
    congr 1
  rw [e P, e Q] at hdvd
  exact (Polynomial.map_dvd_map' _).mp hdvd

/-! ### The kernel as a finite dimensional complex vector space -/

section Fin

variable (h n : ℕ) (μ₀ : ℂ) (k : ℕ)

/-- Restriction to the P-cells. -/
noncomputable def resP : kerSub h n (Xbar μ₀ k) →ₗ[ℂ] (Pcells h n → Ak μ₀ k) where
  toFun φ := fun c => (φ : Cell → Ak μ₀ k) c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem resP_inj : Function.Injective (resP h n μ₀ k) := by
  intro φ ψ hφψ
  apply Subtype.ext
  funext c
  by_cases hc : c ∈ Pcells h n
  · exact congrFun hφψ ⟨c, hc⟩
  · rw [φ.2.1 c hc, ψ.2.1 c hc]

instance instFiniteKerSub : Module.Finite ℂ (kerSub h n (Xbar μ₀ k)) :=
  Module.Finite.of_injective (resP h n μ₀ k) (resP_inj h n μ₀ k)

/-- The inclusion of the kernel into all functions, `ℂ`-linear. -/
noncomputable def incl : kerSub h n (Xbar μ₀ k) →ₗ[ℂ] (Cell → Ak μ₀ k) where
  toFun φ := (φ : Cell → Ak μ₀ k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem incl_inj : Function.Injective (incl h n μ₀ k) := fun _ _ h => Subtype.ext h

/-- The rotation as a `ℂ`-linear map. -/
noncomputable def rotC (hh : 1 ≤ h) : kerSub h n (Xbar μ₀ k) →ₗ[ℂ] kerSub h n (Xbar μ₀ k) where
  toFun φ := rotK h n hh (Xbar μ₀ k) φ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rotC_rotC (hh : 1 ≤ h) : rotC h n μ₀ k hh ∘ₗ rotC h n μ₀ k hh = LinearMap.id := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext c
  change (φ : Cell → Ak μ₀ k) (rot (rot c)) = _
  rw [rot_rot]
  rfl

theorem map_ker_rot_sub (hh : 1 ≤ h) :
    (LinearMap.ker (rotC h n μ₀ k hh - LinearMap.id)).map (incl h n μ₀ k) = Eplus h n μ₀ k := by
  ext φ
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      sub_eq_zero] at hx
    exact ⟨x.2, congrArg Subtype.val hx⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨φ, h1⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    exact Subtype.ext h2

theorem map_ker_rot_add (hh : 1 ≤ h) :
    (LinearMap.ker (rotC h n μ₀ k hh + LinearMap.id)).map (incl h n μ₀ k) = Eminus h n μ₀ k := by
  ext φ
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
      add_eq_zero_iff_eq_neg] at hx
    exact ⟨x.2, congrArg Subtype.val hx⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨φ, h1⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
      add_eq_zero_iff_eq_neg]
    exact Subtype.ext h2

theorem finrank_ker_rot_sub (hh : 1 ≤ h) :
    Module.finrank ℂ (LinearMap.ker (rotC h n μ₀ k hh - LinearMap.id)) =
      Module.finrank ℂ (Eplus h n μ₀ k) := by
  rw [← map_ker_rot_sub h n μ₀ k hh]
  exact (Submodule.equivMapOfInjective _ (incl_inj h n μ₀ k) _).finrank_eq

theorem finrank_ker_rot_add (hh : 1 ≤ h) :
    Module.finrank ℂ (LinearMap.ker (rotC h n μ₀ k hh + LinearMap.id)) =
      Module.finrank ℂ (Eminus h n μ₀ k) := by
  rw [← map_ker_rot_add h n μ₀ k hh]
  exact (Submodule.equivMapOfInjective _ (incl_inj h n μ₀ k) _).finrank_eq

/-! ### The two square matrices -/

/-- `B(X)` without row `a`, over `ℂ[X]`. -/
noncomputable def Na (a : Fin (n + h - 1 + 1)) : Matrix (Fin (n + h - 1)) (Fin (n + h - 1)) ℂ[X] :=
  ((Bcyl h n).submatrix a.succAbove id).map (mapRingHom (Int.castRingHom ℂ))

/-- `B(-X)` without row `b`, over `ℂ[X]`. -/
noncomputable def Nb (b : Fin (n + h - 1 + 1)) : Matrix (Fin (n + h - 1)) (Fin (n + h - 1)) ℂ[X] :=
  ((Bcyl h n).submatrix b.succAbove id).map
    ((mapRingHom (Int.castRingHom ℂ)).comp (compRingHom (-X)))

theorem det_Na (a : Fin (n + h - 1 + 1)) :
    (Na h n a).det = (cylMinor h n a).map (Int.castRingHom ℂ) := by
  unfold Na cylMinor
  exact (RingHom.map_det _ _).symm

theorem det_Nb (b : Fin (n + h - 1 + 1)) :
    (Nb h n b).det = ((cylMinor h n b).comp (-X)).map (Int.castRingHom ℂ) := by
  unfold Nb cylMinor
  exact (RingHom.map_det _ _).symm

theorem red_map (p : ℤ[X]) :
    red μ₀ k (p.map (Int.castRingHom ℂ)) = aeval (1 * Xbar μ₀ k) p := by
  have : (red μ₀ k).comp (mapRingHom (Int.castRingHom ℂ)) =
      (aeval (1 * Xbar μ₀ k) : ℤ[X] →ₐ[ℤ] Ak μ₀ k).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp [Xbar]
  exact RingHom.congr_fun this p

theorem red_map_comp (p : ℤ[X]) :
    red μ₀ k ((p.comp (-X)).map (Int.castRingHom ℂ)) = aeval (-1 * Xbar μ₀ k) p := by
  have : ((red μ₀ k).comp (mapRingHom (Int.castRingHom ℂ))).comp (compRingHom (-X)) =
      (aeval (-1 * Xbar μ₀ k) : ℤ[X] →ₐ[ℤ] Ak μ₀ k).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp [Xbar]
      try ring
  exact RingHom.congr_fun this p

/-- Lemma 4.2 on the level of dimensions. -/
theorem finrank_le_kerA (T : kerSub h n (Xbar μ₀ k) →ₗ[ℂ] kerSub h n (Xbar μ₀ k))
    (ε : Ak μ₀ k) (f : kerSub h n (Xbar μ₀ k) →ₗ[Ak μ₀ k] (Fin (n + h - 1) → Ak μ₀ k))
    (hf : ∀ φ, T φ = ε • φ →
      ((Bcyl h n).map (Polynomial.aeval (ε * Xbar μ₀ k))).mulVec (f φ) = 0 ∧ (f φ = 0 → φ = 0))
    (K : Submodule ℂ (kerSub h n (Xbar μ₀ k))) (hK : ∀ φ ∈ K, T φ = ε • φ)
    (a : Fin (n + h - 1 + 1)) (N : Matrix (Fin (n + h - 1)) (Fin (n + h - 1)) ℂ[X])
    (hN : ∀ i j, red μ₀ k (N i j) = aeval (ε * Xbar μ₀ k) (Bcyl h n (a.succAbove i) j)) :
    Module.finrank ℂ K ≤ Module.finrank ℂ (kerA N μ₀ k) := by
  let g : K →ₗ[ℂ] kerA N μ₀ k :=
    LinearMap.codRestrict _ ((f.restrictScalars ℂ) ∘ₗ K.subtype) (by
      intro x
      rw [mem_kerA]
      have h1 := (hf x.1 (hK x.1 x.2)).1
      funext i
      have h2 := congrFun h1 (a.succAbove i)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h2 ⊢
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hN i j]
      rfl)
  apply LinearMap.finrank_le_finrank_of_injective (f := g)
  intro x y hxy
  have h1 : f x.1 = f y.1 := congrArg Subtype.val hxy
  have h2 : f (x.1 - y.1) = 0 := by rw [map_sub, h1, sub_self]
  have h3 : T (x.1 - y.1) = ε • (x.1 - y.1) := hK _ (K.sub_mem x.2 y.2)
  have h4 := (hf _ h3).2 h2
  exact Subtype.ext (sub_eq_zero.mp h4)

/-- The chain of dimensions of Section 6. -/
theorem dim_chain (hh : 1 ≤ h) (hn : 1 ≤ n) (a b : Fin (n + h - 1 + 1)) :
    Module.finrank ℂ (Eplus h n μ₀ k) ≤
      Module.finrank ℂ (Eminus h n μ₀ k) + Module.finrank ℂ (kerA (Na h n a) μ₀ k)
        + Module.finrank ℂ (kerA (Nb h n b) μ₀ k) := by
  obtain ⟨T, hT, hf⟩ := exists_shift h n hh hn (Xbar μ₀ k)
  obtain ⟨f1, hf1⟩ := hf 1 (by ring)
  obtain ⟨f2, hf2⟩ := hf (-1) (by ring)
  let R := rotC h n μ₀ k hh
  let Tc : kerSub h n (Xbar μ₀ k) →ₗ[ℂ] kerSub h n (Xbar μ₀ k) :=
    T.toLinearMap.restrictScalars ℂ
  have hRTRT : ∀ φ, R (Tc (R (Tc φ))) = φ := hT
  have hTRTR : ∀ φ, Tc (R (Tc (R φ))) = φ := by
    intro φ
    obtain ⟨ψ, rfl⟩ := T.surjective φ
    change Tc (R (Tc (R (Tc ψ)))) = Tc ψ
    rw [hRTRT]
  have key := symm_dim_le R Tc (R ∘ₗ Tc ∘ₗ R) (rotC_rotC h n μ₀ k hh)
    (LinearMap.ext hRTRT) (LinearMap.ext hTRTR) rfl
  rw [finrank_ker_rot_sub, finrank_ker_rot_add] at key
  have k1 : Module.finrank ℂ (LinearMap.ker (Tc - LinearMap.id)) ≤
      Module.finrank ℂ (kerA (Na h n a) μ₀ k) := by
    refine finrank_le_kerA h n μ₀ k Tc 1 f1 hf1 _ (fun φ hφ => ?_) a _ (fun i j => ?_)
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hφ
      rw [one_smul]; exact hφ
    · exact red_map μ₀ k _
  have k2 : Module.finrank ℂ (LinearMap.ker (Tc + LinearMap.id)) ≤
      Module.finrank ℂ (kerA (Nb h n b) μ₀ k) := by
    refine finrank_le_kerA h n μ₀ k Tc (-1) f2 hf2 _ (fun φ hφ => ?_) b _ (fun i j => ?_)
    · rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
        add_eq_zero_iff_eq_neg] at hφ
      exact hφ.trans (neg_one_smul (Ak μ₀ k) φ).symm
    · exact red_map_comp μ₀ k _
  omega

end Fin

/-- `D₊` divides `D₋ · m_a(X) · m_b(-X)` for all maximal minors `m_a`, `m_b` of the cylinder matrix. -/
theorem core (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (a b : Fin (n + h - 1 + 1)) :
    Matrix.det (Matrix.of fun i j => wtP (q i) (p j)) ∣
      Matrix.det (Matrix.of fun i j => wtM (q i) (p j))
        * cylMinor h n a * (cylMinor h n b).comp (-X) := by
  set Dp := Matrix.det (Matrix.of fun i j => wtP (q i) (p j)) with hDp
  set Dm := Matrix.det (Matrix.of fun i j => wtM (q i) (p j)) with hDm
  have uP : IsUnit (Dp.eval 0) := detP_eval_zero h n hh m q p hq hp
  have uM : IsUnit (Dm.eval 0) := detM_eval_zero h n hh m q p hq hp
  by_cases ha : cylMinor h n a = 0
  · rw [ha]; simp
  by_cases hb : (cylMinor h n b).comp (-X) = 0
  · rw [hb]; simp
  have nz : ∀ P : ℤ[X], IsUnit (P.eval 0) → P ≠ 0 := by
    rintro P hP rfl
    simp at hP
  have eP : (MpC q p).det = Dp.map (Int.castRingHom ℂ) := by
    rw [hDp]
    exact (RingHom.map_det (mapRingHom (Int.castRingHom ℂ)) _).symm
  have eM : (MmC q p).det = Dm.map (Int.castRingHom ℂ) := by
    rw [hDm]
    exact (RingHom.map_det (mapRingHom (Int.castRingHom ℂ)) _).symm
  have inj := map_cast_injective
  have ne0 : ∀ P : ℤ[X], P ≠ 0 → P.map (Int.castRingHom ℂ) ≠ 0 := fun P hP h0 =>
    hP (inj (by rw [h0, Polynomial.map_zero]))
  have nP : (MpC q p).det ≠ 0 := by rw [eP]; exact ne0 _ (nz _ uP)
  have nM : (MmC q p).det ≠ 0 := by rw [eM]; exact ne0 _ (nz _ uM)
  have nA : (Na h n a).det ≠ 0 := by rw [det_Na]; exact ne0 _ ha
  have nB : (Nb h n b).det ≠ 0 := by rw [det_Nb]; exact ne0 _ hb
  apply int_dvd_of_map_dvd _ _ uP
  rw [Polynomial.map_mul, Polynomial.map_mul, ← eP, ← eM, ← det_Na, ← det_Nb]
  refine dvd_of_rootMultiplicity_le _ _ nP fun μ₀ => ?_
  rw [rootMultiplicity_mul (mul_ne_zero (mul_ne_zero nM nA) nB),
    rootMultiplicity_mul (mul_ne_zero nM nA)]
  set k := (MpC q p).det.rootMultiplicity μ₀ with hk
  have c1 := finrank_kerA_eq (MpC q p) nP μ₀ k le_rfl
  have c2 := finrank_Eplus h n hh m q p hq hp μ₀ k
  have c3 := dim_chain h n μ₀ k hh hn a b
  have c4 := finrank_Eminus h n hh m q p hq hp μ₀ k
  have c5 := finrank_kerA_le (MmC q p) nM μ₀ k
  have c6 := finrank_kerA_le (Na h n a) nA μ₀ k
  have c7 := finrank_kerA_le (Nb h n b) nB μ₀ k
  omega

end QPillow
