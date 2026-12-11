/-
Module XM: the exact theorem `D_π = L · χ_r` with `L` even, and its consequence for tilings.
Paper: `pillow/q-Kissen-Hanusa-exakt.md`, Section 6.  Lean plan: `pillow/LEAN-PLAN-X.md`.
-/
import Mathebeweise.QPillow.XTrace
import Mathebeweise.QPillow.XBaer
import Mathebeweise.QPillow.XCyl
import Mathebeweise.QPillow.XDual
import Mathebeweise.QPillow.XPure

open Polynomial

namespace QPillow

namespace XMain

/-- Kernel functions with a parity are killed by the determinant of the matching block. -/
theorem kill_gen (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (μ₀ : ℂ) (k : ℕ) (ε : ℂ) (hε : ε * ε = 1)
    (M : Matrix (Fin m) (Fin m) ℂ[X])
    (hM : ∀ i j, Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) (M i j)
      = wA μ₀ k (q i) (p j) + ε • wA μ₀ k (q i) (rot (p j)))
    (φ : Cell → Ak μ₀ k) (hφ : φ ∈ kerSub h n (Xbar μ₀ k)) (hr : rotF φ = ε • φ) (c : Cell) :
    Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) M.det * φ c = 0 := by
  classical
  obtain ⟨hs, hk⟩ := hφ
  have hqU : ∀ i, q i ∈ Qcells h n := fun i =>
    (Finset.mem_filter.1 ((hq.2 (q i)).2 ⟨i, rfl⟩)).1
  have hr' : ∀ c, φ (rot c) = ε • φ c := fun c => congrFun hr c
  have hv : (M.map (red μ₀ k)).mulVec (fun j => φ (p j)) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    simp only [hM]
    rw [← rowsum h n hh p hp μ₀ k ε φ hs hr (q i)]
    exact (isKer_iff h n _ φ hs).1 hk (q i) (hqU i)
  have hdet : (M.map (red μ₀ k)).det = red μ₀ k M.det :=
    (RingHom.map_det (red μ₀ k) M).symm
  have h4 : (M.map (red μ₀ k)).det • (fun j => φ (p j)) = 0 := by
    have := congrArg (fun w => (Matrix.adjugate (M.map (red μ₀ k))).mulVec w) hv
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec] at this
    exact this
  have h5 : ∀ j, red μ₀ k M.det * φ (p j) = 0 := by
    intro j
    have := congrFun h4 j
    rw [hdet] at this
    simpa using this
  by_cases hc : c ∈ Pcells h n
  · rcases coverP h n hh p hp c hc with ⟨j, rfl⟩ | ⟨j, hj⟩
    · exact h5 j
    · have e0 := h5 j
      rw [hj, hr'] at e0
      have : φ c = ε • ε • φ c := by rw [smul_smul, hε, one_smul]
      rw [this, mul_smul_comm, e0, smul_zero]
  · rw [hs c hc, mul_zero]

/-! ### Helpers for purity -/

theorem pair_eq {A : Type*} [CommRing A] (a : Cell →₀ A) (ψ : Cell → A) :
    pair a ψ = Finsupp.linearCombination A ψ a := by
  rw [Finsupp.linearCombination_apply]
  rfl

theorem pair_rotS {A : Type*} [CommRing A] (a : Cell →₀ A) (ψ : Cell → A) :
    pair (rotS a) ψ = pair a (fun c => ψ (rot c)) := by
  unfold pair rotS
  rw [Finsupp.lmapDomain_apply, Finsupp.sum_mapDomain_index]
  · intro b; simp
  · intro b m₁ m₂; simp [add_mul]

theorem pair_congr {A : Type*} [CommRing A] (a : Cell →₀ A) (ψ ψ' : Cell → A)
    (h : ∀ c ∈ a.support, ψ c = ψ' c) : pair a ψ = pair a ψ' :=
  Finset.sum_congr rfl fun c hc => by
    show a c * ψ c = a c * ψ' c
    rw [h c hc]

theorem pair_sub_smul {A : Type*} [CommRing A] (a : Cell →₀ A) (f g : Cell → A) (s : A) :
    pair a (fun c => f c - s * g c) = pair a f - s * pair a g := by
  simp only [pair, Finsupp.sum, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun c _ => by ring

theorem red_chiC (h n : ℕ) (μ₀ : ℂ) (k : ℕ) (ε : ℤ) :
    red μ₀ k (chiC h n ε) = aeval ((ε : Ak μ₀ k) * Xbar μ₀ k) (chi h n) := by
  have : ((red μ₀ k).comp (compRingHom (C (ε : ℂ) * X))).comp (mapRingHom (Int.castRingHom ℂ)) =
      (aeval ((ε : Ak μ₀ k) * Xbar μ₀ k) : ℤ[X] →ₐ[ℤ] Ak μ₀ k).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp [Xbar]
  exact RingHom.congr_fun this (chi h n)

theorem chiC_eval_zero (h n : ℕ) (ε : ℤ) :
    (chiC h n ε).eval 0 = (((chi h n).eval 0 : ℤ) : ℂ) := by
  simp [chiC, eval_comp, eval_zero_map]

theorem chiC_ne_zero (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (ε : ℤ) : chiC h n ε ≠ 0 := by
  intro h0
  have h1 := chiC_eval_zero h n ε
  rw [h0, eval_zero] at h1
  have h2 : (chi h n).eval 0 = 0 := by exact_mod_cast h1.symm
  exact (chi_eval_zero h n hh hn).ne_zero h2

theorem red_pow_dvd (P : ℂ[X]) (hP : P ≠ 0) (μ₀ : ℂ) (k e : ℕ)
    (he : P.rootMultiplicity μ₀ ≤ e) :
    ∃ w : Ak μ₀ k, red μ₀ k ((X - C μ₀) ^ e) = w * red μ₀ k P := by
  obtain ⟨u, hu, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP μ₀
  have hcop : IsCoprime u ((X - C μ₀) ^ k) := by
    apply IsCoprime.pow_right
    apply IsCoprime.symm
    rw [(irreducible_X_sub_C μ₀).coprime_iff_not_dvd]
    exact hnd
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : red μ₀ k a * red μ₀ k u = 1 := by
    have h2 : red μ₀ k (b * (X - C μ₀) ^ k) = 0 := red_eq_zero.mpr (dvd_mul_left _ _)
    have h3 := congrArg (red μ₀ k) hab
    rw [map_add, h2, add_zero, map_one, map_mul] at h3
    exact h3
  refine ⟨red μ₀ k ((X - C μ₀) ^ (e - P.rootMultiplicity μ₀)) * red μ₀ k a, ?_⟩
  have h4 : red μ₀ k P = red μ₀ k ((X - C μ₀) ^ P.rootMultiplicity μ₀) * red μ₀ k u := by
    have := congrArg (red μ₀ k) hu
    rwa [map_mul] at this
  have h5 : red μ₀ k ((X - C μ₀) ^ e) = red μ₀ k ((X - C μ₀) ^ (e - P.rootMultiplicity μ₀))
      * red μ₀ k ((X - C μ₀) ^ P.rootMultiplicity μ₀) := by
    rw [← map_mul, ← pow_add]
    congr 2
    omega
  rw [h4, h5]
  linear_combination (-(red μ₀ k ((X - C μ₀) ^ (e - P.rootMultiplicity μ₀))
      * red μ₀ k ((X - C μ₀) ^ P.rootMultiplicity μ₀))) * h1

/-- `D₊`, `D₋` over `ℂ` are the images of the integer determinants and are nonzero. -/
theorem dets (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) :
    (MpC q p).det = (Matrix.det (Matrix.of fun i j => wtP (q i) (p j))).map (Int.castRingHom ℂ) ∧
    (MmC q p).det = (Matrix.det (Matrix.of fun i j => wtM (q i) (p j))).map (Int.castRingHom ℂ) ∧
    (MpC q p).det ≠ 0 ∧ (MmC q p).det ≠ 0 := by
  have uP := detP_eval_zero h n hh m q p hq hp
  have uM := detM_eval_zero h n hh m q p hq hp
  have nz : ∀ P : ℤ[X], IsUnit (P.eval 0) → P ≠ 0 := by
    rintro P hP rfl
    simp at hP
  have eP : (MpC q p).det
      = (Matrix.det (Matrix.of fun i j => wtP (q i) (p j))).map (Int.castRingHom ℂ) :=
    (RingHom.map_det (mapRingHom (Int.castRingHom ℂ)) _).symm
  have eM : (MmC q p).det
      = (Matrix.det (Matrix.of fun i j => wtM (q i) (p j))).map (Int.castRingHom ℂ) :=
    (RingHom.map_det (mapRingHom (Int.castRingHom ℂ)) _).symm
  have ne0 : ∀ P : ℤ[X], P ≠ 0 → P.map (Int.castRingHom ℂ) ≠ 0 := fun P hP h0 =>
    hP (map_cast_injective (by rw [h0, Polynomial.map_zero]))
  exact ⟨eP, eM, by rw [eP]; exact ne0 _ (nz _ uP), by rw [eM]; exact ne0 _ (nz _ uM)⟩

/-! ### Helpers for the exact theorem -/

theorem ord_chi_le_P (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (hπ : piS h n = 1) (μ₀ : ℂ) :
    (chiC h n 1).rootMultiplicity μ₀ ≤ (MpC q p).det.rootMultiplicity μ₀ := by
  obtain ⟨-, -, nP, -⟩ := dets h n hh m q p hq hp
  obtain ⟨k, hk⟩ : ∃ k, k = (MpC q p).det.rootMultiplicity μ₀ + (chiC h n 1).rootMultiplicity μ₀ :=
    ⟨_, rfl⟩
  have f1 := finrank_eig h n hh hn μ₀ k 1 (Or.inl rfl) (by omega)
  rw [hπ] at f1
  have e : rotC h n μ₀ k hh - (((1 * 1 : ℤ)) : ℂ) • LinearMap.id
      = rotC h n μ₀ k hh - LinearMap.id := by simp
  rw [e] at f1
  have h1 := Submodule.finrank_mono (inf_le_right :
    LinearMap.ker (TC h n μ₀ k hh hn - ((1 : ℤ) : ℂ) • LinearMap.id) ⊓
      LinearMap.ker (rotC h n μ₀ k hh - LinearMap.id) ≤ _)
  rw [f1, finrank_ker_rot_sub, finrank_Eplus h n hh m q p hq hp,
    finrank_kerA_eq (MpC q p) nP μ₀ k (by omega)] at h1
  exact h1

theorem ord_chi_le_M (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (hπ : piS h n = -1) (μ₀ : ℂ) :
    (chiC h n 1).rootMultiplicity μ₀ ≤ (MmC q p).det.rootMultiplicity μ₀ := by
  obtain ⟨-, -, -, nM⟩ := dets h n hh m q p hq hp
  obtain ⟨k, hk⟩ : ∃ k, k = (MmC q p).det.rootMultiplicity μ₀ + (chiC h n 1).rootMultiplicity μ₀ :=
    ⟨_, rfl⟩
  have f1 := finrank_eig h n hh hn μ₀ k 1 (Or.inl rfl) (by omega)
  rw [hπ] at f1
  have e : rotC h n μ₀ k hh - (((1 * -1 : ℤ)) : ℂ) • LinearMap.id
      = rotC h n μ₀ k hh + LinearMap.id := by
    rw [one_mul, Int.cast_neg, Int.cast_one]
    module
  rw [e] at f1
  have h1 := Submodule.finrank_mono (inf_le_right :
    LinearMap.ker (TC h n μ₀ k hh hn - ((1 : ℤ) : ℂ) • LinearMap.id) ⊓
      LinearMap.ker (rotC h n μ₀ k hh + LinearMap.id) ≤ _)
  rw [f1, finrank_ker_rot_add, finrank_Eminus h n hh m q p hq hp,
    finrank_kerA_eq (MmC q p) nM μ₀ k (by omega)] at h1
  exact h1

theorem rootMult_neg (p : ℂ[X]) (a : ℂ) : (-p).rootMultiplicity a = p.rootMultiplicity a := by
  by_cases hp : p = 0
  · simp [hp]
  rw [show -p = C (-1) * p by simp, rootMultiplicity_mul (mul_ne_zero (by simp) hp),
    rootMultiplicity_C, zero_add]

theorem even_cofactor (D D' χ : ℤ[X]) (hD0 : IsUnit (D.eval 0)) (hχ0 : IsUnit (χ.eval 0))
    (hsym : D' = D.comp (-X) ∨ D' = -D.comp (-X))
    (hle : ∀ μ₀ : ℂ, (χ.map (Int.castRingHom ℂ)).rootMultiplicity μ₀ ≤ (D.map (Int.castRingHom ℂ)).rootMultiplicity μ₀)
    (hord : ∀ μ₀ : ℂ, (D.map (Int.castRingHom ℂ)).rootMultiplicity μ₀ + ((χ.map (Int.castRingHom ℂ)).comp (-X)).rootMultiplicity μ₀
        = (D'.map (Int.castRingHom ℂ)).rootMultiplicity μ₀ + (χ.map (Int.castRingHom ℂ)).rootMultiplicity μ₀) :
    ∃ L : ℤ[X], D = L * χ ∧ L.comp (-X) = L := by
  have nz : ∀ P : ℤ[X], IsUnit (P.eval 0) → P ≠ 0 := by
    rintro P hP rfl
    simp at hP
  have ne0 : ∀ P : ℤ[X], P ≠ 0 → P.map (Int.castRingHom ℂ) ≠ 0 := fun P hP h0 =>
    hP (map_cast_injective (by rw [h0, Polynomial.map_zero]))
  have ev : ∀ P : ℤ[X], (P.comp (-X)).eval 0 = P.eval 0 := by
    intro P; simp [eval_comp]
  have hχ : χ ≠ 0 := nz _ hχ0
  obtain ⟨L, hL⟩ := int_dvd_of_map_dvd χ D hχ0 (dvd_of_rootMultiplicity_le _ _ (ne0 _ hχ) hle)
  have hL0 : IsUnit (L.eval 0) := by
    rw [hL, eval_mul] at hD0
    exact isUnit_of_mul_isUnit_right hD0
  have hLn : L ≠ 0 := nz _ hL0
  have hL0' : IsUnit ((L.comp (-X)).eval 0) := by rw [ev]; exact hL0
  have hLn' : L.comp (-X) ≠ 0 := nz _ hL0'
  have hχn' : χ.comp (-X) ≠ 0 := nz _ (by rw [ev]; exact hχ0)
  have mc : ∀ P : ℤ[X], (P.comp (-X)).map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).comp (-X) := by
    intro P; simp [Polynomial.map_comp]
  have key : ∀ μ₀ : ℂ, (L.map (Int.castRingHom ℂ)).rootMultiplicity μ₀
      = ((L.comp (-X)).map (Int.castRingHom ℂ)).rootMultiplicity μ₀ := by
    intro μ₀
    have h1 := hord μ₀
    have eD : D.map (Int.castRingHom ℂ) = L.map (Int.castRingHom ℂ) * χ.map (Int.castRingHom ℂ) := by
      rw [hL, Polynomial.map_mul, mul_comm]
    have eDc : (D.comp (-X)).map (Int.castRingHom ℂ) = (L.comp (-X)).map (Int.castRingHom ℂ) * (χ.map (Int.castRingHom ℂ)).comp (-X) := by
      rw [hL, mul_comp, Polynomial.map_mul, mc χ, mul_comm]
    have nzc : (L.comp (-X)).map (Int.castRingHom ℂ) * (χ.map (Int.castRingHom ℂ)).comp (-X) ≠ 0 :=
      mul_ne_zero (ne0 _ hLn') (by rw [← mc]; exact ne0 _ hχn')
    have eD' : (D'.map (Int.castRingHom ℂ)).rootMultiplicity μ₀ = ((L.comp (-X)).map (Int.castRingHom ℂ)).rootMultiplicity μ₀
        + ((χ.map (Int.castRingHom ℂ)).comp (-X)).rootMultiplicity μ₀ := by
      rcases hsym with e | e
      · rw [e, eDc, rootMultiplicity_mul nzc]
      · rw [e, Polynomial.map_neg, rootMult_neg, eDc, rootMultiplicity_mul nzc]
    rw [eD, rootMultiplicity_mul (mul_ne_zero (ne0 _ hLn) (ne0 _ hχ)), eD'] at h1
    omega
  have d1 : L ∣ L.comp (-X) := int_dvd_of_map_dvd _ _ hL0
    (dvd_of_rootMultiplicity_le _ _ (ne0 _ hLn) fun μ₀ => (key μ₀).le)
  have d2 : L.comp (-X) ∣ L := int_dvd_of_map_dvd _ _ hL0'
    (dvd_of_rootMultiplicity_le _ _ (ne0 _ hLn') fun μ₀ => (key μ₀).ge)
  rcases Sharp.assoc_pm (associated_of_dvd_dvd d2 d1) with e | e
  · exact ⟨L, by rw [hL, mul_comm], e⟩
  · exfalso
    have h2 := congrArg (eval 0) e
    rw [ev, eval_neg] at h2
    have h3 : L.eval 0 = 0 := by omega
    rw [h3] at hL0
    simp at hL0

/-! ### The Hadamard bound for the folded block -/

theorem bval (h n : ℕ) (a : Fin (n + h - 1 + 1)) (b : Fin (n + h - 1)) :
    aeval Complex.I (Bcyl h n a b) =
      (if siteQ h n a + 1 = siteP h n b ∨ siteQ h n a - 1 = siteP h n b then (1 : ℂ) else 0) +
      (if siteQ h n a + (2 * (h : ℤ) - 1) = siteP h n b ∨
          siteQ h n a - (2 * (h : ℤ) - 1) = siteP h n b then Complex.I else 0) := by
  simp only [Bcyl, Matrix.of_apply]
  split_ifs <;> simp

theorem fold_bound (a b q : ℤ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) (π : ℂ)
    (hπ : π = 1 ∨ π = -1) (P : Prop) [Decidable P] (hP : P ↔ b = 0) :
    ‖((if a + 1 = b ∨ a - 1 = b then (1 : ℂ) else 0)
        + (if a + q = b ∨ a - q = b then Complex.I else 0))
      + (if P then 0 else π * ((if a + 1 = -b ∨ a - 1 = -b then (1 : ℂ) else 0)
        + (if a + q = -b ∨ a - q = -b then Complex.I else 0)))‖ ^ 2
    ≤ (if b = a + 1 ∨ b = a - 1 then (1 : ℝ) else 0)
      + (if b = a + q ∨ b = a - q ∨ b = q - a then (1 : ℝ) else 0) := by
  by_cases hb0 : b = 0
  · rw [ite_eq_left (hP.2 hb0), add_zero]
    split_ifs <;> first
      | (exfalso; omega)
      | simp [Complex.sq_norm, Complex.normSq_apply]
  · rw [ite_eq_right (mt hP.1 hb0)]
    have h3 : ¬(a + 1 = -b ∨ a - 1 = -b) := by omega
    rw [ite_eq_right h3, zero_add]
    by_cases h4 : a - q = -b
    · have h5 : a + q = -b ∨ a - q = -b := Or.inr h4
      have h6 : ¬(a + q = b ∨ a - q = b) := by omega
      have h7 : b = a + q ∨ b = a - q ∨ b = q - a := Or.inr (Or.inr (by omega))
      rw [ite_eq_left h5, ite_eq_right h6, add_zero, ite_eq_left h7]
      rcases hπ with rfl | rfl <;> split_ifs <;> first
        | (exfalso; omega)
        | simp [Complex.sq_norm, Complex.normSq_apply]
    · have h5 : ¬(a + q = -b ∨ a - q = -b) := by omega
      rw [ite_eq_right h5, mul_zero, add_zero]
      split_ifs <;> first
        | (exfalso; omega)
        | simp [Complex.sq_norm, Complex.normSq_apply]

theorem entry_bound (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (i j : Fin ((n + h) / 2)) :
    ‖aeval Complex.I (Fchi h n i j)‖ ^ 2 ≤
      (if (n : ℤ) + h - 2 - 2 * j = (n : ℤ) + h - 1 - 2 * i + 1 ∨
          (n : ℤ) + h - 2 - 2 * j = (n : ℤ) + h - 1 - 2 * i - 1 then (1 : ℝ) else 0) +
      (if (n : ℤ) + h - 2 - 2 * j = (n : ℤ) + h - 1 - 2 * i + (2 * (h : ℤ) - 1) ∨
          (n : ℤ) + h - 2 - 2 * j = (n : ℤ) + h - 1 - 2 * i - (2 * (h : ℤ) - 1) ∨
          (n : ℤ) + h - 2 - 2 * j = (2 * (h : ℤ) - 1) - ((n : ℤ) + h - 1 - 2 * i)
        then (1 : ℝ) else 0) := by
  have hi := i.2
  have hj := j.2
  have hj' : (j : ℕ) < n + h - 1 := by omega
  have hu : siteQ h n (n + h - 1 - i) = (n : ℤ) + h - 1 - 2 * i := by unfold siteQ; omega
  have hv : siteP h n (n + h - 1 - 1 - j) = (n : ℤ) + h - 2 - 2 * j := by unfold siteP; omega
  have hw : siteP h n j = -((n : ℤ) + h - 2 - 2 * j) := by unfold siteP; omega
  simp only [Fchi, Matrix.of_apply, dite_eq_left hj', map_add, apply_ite (aeval Complex.I), map_zero,
    map_mul, aeval_C, bval, hu, hv, hw]
  exact fold_bound _ _ _ (by omega) (by omega) (by omega) _
    (by rcases piS_eq h n with e | e <;> simp [e]) _ (by constructor <;> intro <;> omega)

theorem card_filter_le_two {N : ℕ} (P Q : Fin N → Prop) [DecidablePred P] [DecidablePred Q]
    (hinj : ∀ a b, (P a ∨ Q a) → (P b ∨ Q b) → (P a ↔ P b) → a = b) :
    (Finset.univ.filter fun j : Fin N => P j ∨ Q j).card ≤ 2 := by
  have key := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun j : Fin N => P j ∨ Q j)
    (t := (Finset.univ : Finset Bool)) (fun j => decide (P j))
    (fun _ _ => Finset.mem_univ _) ?_
  · simpa using key
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    simp only [decide_eq_decide] at hab
    exact hinj a b ha hb hab

theorem row_bound (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (i : Fin ((n + h) / 2)) :
    ∑ j, ‖aeval Complex.I (Fchi h n i j)‖ ^ 2 ≤ 4 := by
  refine (Finset.sum_le_sum fun j _ => entry_bound h n hh hn i j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have k1 := card_filter_le_two (N := (n + h) / 2)
    (fun j => (n : ℤ) + h - 2 - 2 * j = (n : ℤ) + h - 1 - 2 * i + 1)
    (fun j => (n : ℤ) + h - 2 - 2 * j = (n : ℤ) + h - 1 - 2 * i - 1)
    (by intro a b ha hb hab; ext; omega)
  have k2 := card_filter_le_two (N := (n + h) / 2)
    (fun j => (n : ℤ) + h - 2 - 2 * j = (n : ℤ) + h - 1 - 2 * i + (2 * (h : ℤ) - 1))
    (fun j => (n : ℤ) + h - 2 - 2 * j = (n : ℤ) + h - 1 - 2 * i - (2 * (h : ℤ) - 1) ∨
          (n : ℤ) + h - 2 - 2 * j = (2 * (h : ℤ) - 1) - ((n : ℤ) + h - 1 - 2 * i))
    (by intro a b ha hb hab; have := a.2; have := b.2; ext; omega)
  have k3 := add_le_add k1 k2
  exact_mod_cast k3

end XMain

open XMain

/-- Every kernel function over `Ak` is killed by `D₊ · D₋`. -/
theorem ker_kill (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (μ₀ : ℂ) (k : ℕ)
    (φ : kerSub h n (Xbar μ₀ k)) (c : Cell) :
    Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((MpC q p).det * (MmC q p).det)
      * (φ : Cell → Ak μ₀ k) c = 0 := by
  have hP : ∀ i j, Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) (MpC q p i j)
      = wA μ₀ k (q i) (p j) + (1 : ℂ) • wA μ₀ k (q i) (rot (p j)) := by
    intro i j
    simp [MpC, wtP, wA, Polynomial.map_add]
  have hMm : ∀ i j, Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) (MmC q p i j)
      = wA μ₀ k (q i) (p j) + (-1 : ℂ) • wA μ₀ k (q i) (rot (p j)) := by
    intro i j
    simp [MmC, wtM, wA, sub_eq_add_neg]
  have m1 := (φ + rotK h n hh (Xbar μ₀ k) φ).2
  have m2 := (φ - rotK h n hh (Xbar μ₀ k) φ).2
  have k1 := kill_gen h n hh m q p hq hp μ₀ k 1 (by norm_num) _ hP _ m1 (by
    funext c
    simp only [rotF, Submodule.coe_add, Pi.add_apply, rotK_apply, rot_rot, one_smul]
    ring) c
  have k2 := kill_gen h n hh m q p hq hp μ₀ k (-1) (by norm_num) _ hMm _ m2 (by
    funext c
    simp only [rotF, Submodule.coe_sub, Pi.sub_apply, rotK_apply, rot_rot, neg_smul, one_smul,
      Pi.neg_apply]
    ring) c
  simp only [Submodule.coe_add, Submodule.coe_sub, Pi.add_apply, Pi.sub_apply, rotK_apply]
    at k1 k2
  have e : (φ : Cell → Ak μ₀ k) c = (1 / 2 : ℂ) • (((φ : Cell → Ak μ₀ k) c
      + (φ : Cell → Ak μ₀ k) (rot c)) + ((φ : Cell → Ak μ₀ k) c - (φ : Cell → Ak μ₀ k) (rot c))) := by
    rw [add_add_sub_cancel, ← two_smul ℂ, smul_smul]
    norm_num
  rw [e, mul_smul_comm, map_mul, mul_add]
  rw [show ∀ a b x : Ak μ₀ k, a * b * x = b * (a * x) from fun a b x => by ring, k1,
    mul_assoc, k2]
  simp

/-- Purity (Lemma 4.2 at finite level): `R ≡ επ` modulo the image of `T - ε`. -/
theorem purity (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (μ₀ : ℂ) (k : ℕ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (hk : (MpC q p).det.rootMultiplicity μ₀ + (MmC q p).det.rootMultiplicity μ₀
      + (chiC h n ε).rootMultiplicity μ₀ ≤ k)
    (φ : kerSub h n (Xbar μ₀ k)) :
    ∃ ψ : kerSub h n (Xbar μ₀ k),
      rotC h n μ₀ k hh φ - ((ε * piS h n : ℤ) : ℂ) • φ = TC h n μ₀ k hh hn ψ - (ε : ℂ) • ψ := by
  classical
  obtain ⟨-, -, nP, nM⟩ := dets h n hh m q p hq hp
  have hχ0 := chiC_ne_zero h n hh hn ε
  have hvk : (chiC h n ε).rootMultiplicity μ₀ ≤ k := by omega
  have hkill : ∀ c, IsPS h n c →
      red μ₀ k ((X - C μ₀) ^ (k - (chiC h n ε).rootMultiplicity μ₀))
        * fullExt h n hh hn (Xbar μ₀ k) φ c = 0 := by
    obtain ⟨w, hw⟩ := red_pow_dvd ((MpC q p).det * (MmC q p).det) (mul_ne_zero nP nM) μ₀ k
      (k - (chiC h n ε).rootMultiplicity μ₀)
      (by rw [rootMultiplicity_mul (mul_ne_zero nP nM)]; omega)
    have hz : red μ₀ k ((X - C μ₀) ^ (k - (chiC h n ε).rootMultiplicity μ₀)) • φ = 0 := by
      apply Subtype.ext
      funext c
      show red μ₀ k ((X - C μ₀) ^ (k - (chiC h n ε).rootMultiplicity μ₀))
        * (φ : Cell → Ak μ₀ k) c = 0
      rw [hw, mul_assoc, ker_kill h n hh m q p hq hp μ₀ k φ c, mul_zero]
    intro c hc
    have h1 := fullExt_smul h n hh hn (Xbar μ₀ k)
      (red μ₀ k ((X - C μ₀) ^ (k - (chiC h n ε).rootMultiplicity μ₀))) φ c hc
    rw [hz] at h1
    have z := fullExt_smul h n hh hn (Xbar μ₀ k) (0 : Ak μ₀ k) φ c hc
    rw [zero_smul (Ak μ₀ k) φ, zero_mul] at z
    rw [← h1, z]
  have H : ∀ a : Cell →₀ Ak μ₀ k, IsC1 h n (Xbar μ₀ k) ((ε : ℤ) : Ak μ₀ k) a →
      pair a (fullExt h n hh hn (Xbar μ₀ k)
        (rotK h n hh (Xbar μ₀ k) φ - ((ε * piS h n : ℤ) : Ak μ₀ k) • φ)) = 0 := by
    intro a ha
    obtain ⟨y, hy1, hy2, hy3⟩ := c1_rot h n hh hn (Xbar μ₀ k) ε hε a ha
    have hη : ∀ c, IsPS h n c →
        fullExt h n hh hn (Xbar μ₀ k)
          (rotK h n hh (Xbar μ₀ k) φ - ((ε * piS h n : ℤ) : Ak μ₀ k) • φ) c
        = fullExt h n hh hn (Xbar μ₀ k) φ (rot c)
          - ((ε * piS h n : ℤ) : Ak μ₀ k) * fullExt h n hh hn (Xbar μ₀ k) φ c := by
      intro c hc
      have eη : rotK h n hh (Xbar μ₀ k) φ - ((ε * piS h n : ℤ) : Ak μ₀ k) • φ
          = rotK h n hh (Xbar μ₀ k) φ + (-((ε * piS h n : ℤ) : Ak μ₀ k)) • φ := by
        module
      rw [eη, fullExt_add h n hh hn _ _ _ c hc,
        fullExt_rot h n hh hn _ _ c hc, fullExt_smul h n hh hn _ _ _ c hc]
      ring
    rw [pair_congr a _ _ (fun c hc => hη c (ha.1 c hc)), pair_sub_smul, ← pair_rotS]
    have e3 : pair (rotS a) (fullExt h n hh hn (Xbar μ₀ k) φ)
        - ((ε * piS h n : ℤ) : Ak μ₀ k) * pair a (fullExt h n hh hn (Xbar μ₀ k) φ)
        = pair y (fullExt h n hh hn (Xbar μ₀ k) φ)
          + pair (rotS a - ((ε * piS h n : ℤ) : Ak μ₀ k) • a - y)
              (fullExt h n hh hn (Xbar μ₀ k) φ) := by
      simp only [pair_eq, map_sub, map_smul, smul_eq_mul]
      ring
    rw [e3, pair_Grel h n (Xbar μ₀ k) _ (fullExt_sol h n hh hn (Xbar μ₀ k) φ) _ hy3, add_zero]
    refine Finset.sum_eq_zero fun c hc => ?_
    refine Ak_mul_eq_zero μ₀ k (chiC h n ε) hχ0 hvk _ _ ?_ (hkill c (hy2 c hc))
    have h2 := DFunLike.congr_fun hy1 c
    rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply] at h2
    change red μ₀ k (chiC h n ε) * y c = 0
    rw [red_chiC]
    exact h2
  obtain ⟨ψ, hψ⟩ := duality h n hh hn (Xbar μ₀ k) ((ε : ℤ) : Ak μ₀ k)
    (fun S g => Ak_extension μ₀ k S g)
    (rotK h n hh (Xbar μ₀ k) φ - ((ε * piS h n : ℤ) : Ak μ₀ k) • φ) H
  refine ⟨ψ, ?_⟩
  have e1 : ((ε * piS h n : ℤ) : ℂ) • φ = ((ε * piS h n : ℤ) : Ak μ₀ k) • φ :=
    (Int.cast_smul_eq_zsmul ℂ _ φ).trans (Int.cast_smul_eq_zsmul (Ak μ₀ k) _ φ).symm
  have e2 : (ε : ℂ) • ψ = ((ε : ℤ) : Ak μ₀ k) • ψ :=
    (Int.cast_smul_eq_zsmul ℂ _ ψ).trans (Int.cast_smul_eq_zsmul (Ak μ₀ k) _ ψ).symm
  rw [e1, e2]
  exact hψ

/-- Formula (6.1): the orders of `D₊` and `D₋` at every point. -/
theorem order_formula (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (μ₀ : ℂ) :
    ((MpC q p).det.rootMultiplicity μ₀ : ℤ) - (MmC q p).det.rootMultiplicity μ₀
      = piS h n * (chiC h n 1).rootMultiplicity μ₀
        - piS h n * (chiC h n (-1)).rootMultiplicity μ₀ := by
  obtain ⟨-, -, nP, nM⟩ := dets h n hh m q p hq hp
  obtain ⟨k, hk⟩ : ∃ k, k = (MpC q p).det.rootMultiplicity μ₀ + (MmC q p).det.rootMultiplicity μ₀
      + (chiC h n 1).rootMultiplicity μ₀ + (chiC h n (-1)).rootMultiplicity μ₀ := ⟨_, rfl⟩
  have hT : (rotC h n μ₀ k hh ∘ₗ TC h n μ₀ k hh hn ∘ₗ rotC h n μ₀ k hh) ∘ₗ TC h n μ₀ k hh hn
      = LinearMap.id := LinearMap.ext fun φ => Shift.RTRT h n hh hn (Xbar μ₀ k) φ
  have hT' : TC h n μ₀ k hh hn ∘ₗ (rotC h n μ₀ k hh ∘ₗ TC h n μ₀ k hh hn ∘ₗ rotC h n μ₀ k hh)
      = LinearMap.id := (LinearMap.comp_eq_id_comm ℂ _).1 hT
  have p1 : ∀ v, ∃ w, rotC h n μ₀ k hh v - ((piS h n : ℤ) : ℂ) • v
      = TC h n μ₀ k hh hn w - w := by
    intro v
    obtain ⟨w, hw⟩ := purity h n hh hn m q p hq hp μ₀ k 1 (Or.inl rfl) (by omega) v
    exact ⟨w, by simpa using hw⟩
  have p2 : ∀ v, ∃ w, rotC h n μ₀ k hh v - ((-piS h n : ℤ) : ℂ) • v
      = TC h n μ₀ k hh hn w + w := by
    intro v
    obtain ⟨w, hw⟩ := purity h n hh hn m q p hq hp μ₀ k (-1) (Or.inr rfl) (by omega) v
    rw [neg_one_mul] at hw
    refine ⟨w, ?_⟩
    rw [hw, Int.cast_neg, Int.cast_one]
    module
  have key := dim_formula (rotC h n μ₀ k hh) (TC h n μ₀ k hh hn)
    (rotC h n μ₀ k hh ∘ₗ TC h n μ₀ k hh hn ∘ₗ rotC h n μ₀ k hh) (rotC_rotC h n μ₀ k hh) hT hT' rfl
    (piS h n) (-piS h n) (piS_eq h n) (by rcases piS_eq h n with e | e <;> rw [e] <;> simp) p1 p2
  have c1 := finrank_kerA_eq (MpC q p) nP μ₀ k (by omega)
  have c2 := finrank_Eplus h n hh m q p hq hp μ₀ k
  have c3 := finrank_Eminus h n hh m q p hq hp μ₀ k
  have c4 := finrank_kerA_eq (MmC q p) nM μ₀ k (by omega)
  have f1 := finrank_eig h n hh hn μ₀ k 1 (Or.inl rfl) (by omega)
  have f2 := finrank_eig h n hh hn μ₀ k (-1) (Or.inr rfl) (by omega)
  rw [one_mul] at f1
  rw [neg_one_mul] at f2
  have e1 : TC h n μ₀ k hh hn - LinearMap.id
      = TC h n μ₀ k hh hn - ((1 : ℤ) : ℂ) • LinearMap.id := by simp
  have e2 : TC h n μ₀ k hh hn + LinearMap.id
      = TC h n μ₀ k hh hn - ((-1 : ℤ) : ℂ) • LinearMap.id := by
    rw [Int.cast_neg, Int.cast_one]
    module
  rw [finrank_ker_rot_sub, finrank_ker_rot_add, c2, c3, c1, c4, e1, e2, f1, f2] at key
  rw [key]
  ring

/-- **Theorem A.** `D_π = L · χ_r` with `L` an even integer polynomial. -/
theorem exact_thm (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) :
    ∃ L : ℤ[X], Matrix.det (Matrix.of fun i j => wtPi h n (q i) (p j)) = L * chi h n ∧
      L.comp (-X) = L := by
  obtain ⟨eP, eM, -, -⟩ := dets h n hh m q p hq hp
  have uP := detP_eval_zero h n hh m q p hq hp
  have uM := detM_eval_zero h n hh m q p hq hp
  have hsym := detM_eq m q p
  have c1 : chiC h n 1 = (chi h n).map (Int.castRingHom ℂ) := by simp [chiC]
  have c2 : chiC h n (-1) = ((chi h n).map (Int.castRingHom ℂ)).comp (-X) := by simp [chiC]
  have hof := fun μ₀ => order_formula h n hh hn m q p hq hp μ₀
  rcases piS_eq h n with hπ | hπ
  · have e : (Matrix.of fun i j => wtPi h n (q i) (p j))
        = Matrix.of fun i j => wtP (q i) (p j) := by
      ext i j
      simp [wtPi, wtP, hπ]
    rw [e]
    refine even_cofactor _ _ _ uP (chi_eval_zero h n hh hn) hsym (fun μ₀ => ?_) (fun μ₀ => ?_)
    · rw [← eP, ← c1]
      exact ord_chi_le_P h n hh hn m q p hq hp hπ μ₀
    · have h1 := hof μ₀
      rw [hπ] at h1
      rw [← eP, ← eM, ← c2, ← c1]
      omega
  · have e : (Matrix.of fun i j => wtPi h n (q i) (p j))
        = Matrix.of fun i j => wtM (q i) (p j) := by
      ext i j
      simp [wtPi, wtM, hπ, sub_eq_add_neg]
    rw [e]
    have hsym' : Matrix.det (Matrix.of fun i j => wtP (q i) (p j))
          = (Matrix.det (Matrix.of fun i j => wtM (q i) (p j))).comp (-X) ∨
        Matrix.det (Matrix.of fun i j => wtP (q i) (p j))
          = -(Matrix.det (Matrix.of fun i j => wtM (q i) (p j))).comp (-X) := by
      rcases hsym with e' | e'
      · left; rw [e', Sharp.comp_neg_comp_neg]
      · right; rw [e', neg_comp, Sharp.comp_neg_comp_neg, neg_neg]
    refine even_cofactor _ _ _ uM (chi_eval_zero h n hh hn) hsym' (fun μ₀ => ?_) (fun μ₀ => ?_)
    · rw [← eM, ← c1]
      exact ord_chi_le_M h n hh hn m q p hq hp hπ μ₀
    · have h1 := hof μ₀
      rw [hπ] at h1
      rw [← eP, ← eM, ← c2, ← c1]
      omega

/-- The small number is at most `4^⌈r/2⌉`. -/
theorem sChi_le (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) : sChi h n ≤ 4 ^ ((n + h) / 2) := by
  have h1 : aeval Complex.I (chi h n) = ((Fchi h n).map (aeval Complex.I)).det := by
    unfold chi
    rw [AlgHom.map_det]
    rfl
  have h2 : ‖aeval Complex.I (chi h n)‖ ≤ 2 ^ ((n + h) / 2) := by
    rw [h1]
    refine (hadamard _).trans ?_
    calc _ ≤ ∏ _k : Fin ((n + h) / 2), (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun k _ => ?_)
          rw [Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          calc _ = ∑ j, ‖aeval Complex.I (Fchi h n k j)‖ ^ 2 := rfl
            _ ≤ 4 := row_bound h n hh hn k
            _ = 2 ^ 2 := by norm_num
      _ = 2 ^ ((n + h) / 2) := by simp
  have h3 : ((sChi h n : ℤ) : ℝ) ≤ ((4 ^ ((n + h) / 2) : ℤ) : ℝ) := by
    unfold sChi
    rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _), GaussianInt.intCast_real_norm,
      toComplex_evG, Complex.normSq_eq_norm_sq]
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 : ((2 : ℝ) ^ ((n + h) / 2)) ^ 2 = 4 ^ ((n + h) / 2) := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    push_cast
    linarith
  exact_mod_cast h3

/-- **Corollary A** (Hanusa's conjecture, parts 1 and 3, with the explicit small number
`s = |χ_r(i)|²`): the number of tilings is `l² · s`, it is `a² + b²` with `l ∣ a`, `l ∣ b`, and
`s` is a sum of two squares. -/
theorem hanusa_exact (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    ∃ l a b c d : ℕ, numTilings h n = l ^ 2 * sChi h n ∧ numTilings h n = a ^ 2 + b ^ 2 ∧
      l ∣ a ∧ l ∣ b ∧ sChi h n = c ^ 2 + d ^ 2 ∧ sChi h n ≤ 4 ^ ((n + h) / 2) := by
  obtain ⟨m, q, p, hq, hp⟩ := exists_enum_up h n hh
  have hQ := enum_full_Q h n hh m q hq
  have hP := enum_full_P h n hh m p hp
  have hK := kasteleyn_abs h n hh _ _ hQ hP
  rw [det_full] at hK
  have hsym := detM_eq m q p
  obtain ⟨L, hL, hLe⟩ := exact_thm h n hh hn m q p hq hp
  have hDpi : Matrix.det (Matrix.of fun i j => wtPi h n (q i) (p j))
        = Matrix.det (Matrix.of fun i j => wtP (q i) (p j)) ∨
      Matrix.det (Matrix.of fun i j => wtPi h n (q i) (p j))
        = Matrix.det (Matrix.of fun i j => wtM (q i) (p j)) := by
    rcases piS_eq h n with hπ | hπ
    · left; congr 1; ext i j; simp [wtPi, wtP, hπ]
    · right; congr 1; ext i j; simp [wtPi, wtM, hπ, sub_eq_add_neg]
  generalize Matrix.det (Matrix.of fun i j => wtPi h n (q i) (p j)) = Ppi at hL hDpi
  generalize Matrix.det (Matrix.of fun i j => wtP (q i) (p j)) = Pp at hK hsym hDpi
  generalize Matrix.det (Matrix.of fun i j => wtM (q i) (p j)) = Pm at hK hsym hDpi
  have hm : evG Pm = star (evG Pp) ∨ evG Pm = -star (evG Pp) := by
    rcases hsym with e | e
    · left; rw [e, evG_comp_neg]
    · right; rw [e, map_neg, evG_comp_neg]
  have hNm : (evG Pm).norm = (evG Pp).norm := by
    rcases hm with e | e <;> rw [e] <;> simp [Zsqrtd.norm_conj, Zsqrtd.norm_neg]
  have hN : (numTilings h n : ℤ) = (evG Pp).norm := by
    have e0 : (evG (Pp * Pm)).norm = (evG Pp).norm * (evG Pp).norm := by
      rw [map_mul, Zsqrtd.norm_mul, hNm]
    have h1 : ((numTilings h n : ℤ) : ℝ) ^ 2 = (((evG Pp).norm * (evG Pp).norm : ℤ) : ℝ) := by
      rw [← e0, GaussianInt.intCast_real_norm, toComplex_evG, Complex.normSq_eq_norm_sq, hK]
      simp
    have h2 : (numTilings h n : ℤ) ^ 2 = (evG Pp).norm ^ 2 := by
      rw [sq (evG Pp).norm]
      exact_mod_cast h1
    exact (sq_eq_sq₀ (by positivity) (GaussianInt.norm_nonneg _)).1 h2
  have hNpi : (numTilings h n : ℤ) = (evG Ppi).norm := by
    rcases hDpi with e | e
    · rw [e, hN]
    · rw [e, hN, hNm]
  have hs : (sChi h n : ℤ) = (evG (chi h n)).re ^ 2 + (evG (chi h n)).im ^ 2 := by
    unfold sChi
    rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _), Zsqrtd.norm_def]
    ring
  have hi : (evG L).im = 0 := by
    have e : star (evG L) = evG L := by rw [← evG_comp_neg, hLe]
    have := congrArg Zsqrtd.im e
    simp only [Zsqrtd.im_star] at this
    omega
  rw [hL, map_mul, Zsqrtd.norm_def] at hNpi
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hNpi
  rw [hi] at hNpi
  generalize evG L = γ at hNpi
  generalize evG (chi h n) = σ at hNpi hs
  refine ⟨γ.re.natAbs, (γ.re * σ.re).natAbs, (γ.re * σ.im).natAbs, σ.re.natAbs, σ.im.natAbs,
    ?_, ?_, Int.natAbs_dvd_natAbs.2 (dvd_mul_right _ _), Int.natAbs_dvd_natAbs.2 (dvd_mul_right _ _),
    ?_, sChi_le h n hh hn⟩
  · zify
    rw [sq_abs, hs]
    linear_combination hNpi
  · zify
    rw [sq_abs, sq_abs]
    linear_combination hNpi
  · zify
    rw [sq_abs, sq_abs, hs]

end QPillow
