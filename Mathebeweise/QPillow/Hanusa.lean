/-
Final theorem: for every odd step length `q = 2h - 1`, the number of domino tilings of the
q-pillow is a square times a small number (Hanusa, Conjecture 6.1, parts 1 and 3).
-/
import Mathebeweise.QPillow.Core
import Mathebeweise.QPillow.SymBlock
import Mathebeweise.QPillow.Kasteleyn
import Mathebeweise.QPillow.NonDeg

open Polynomial

namespace QPillow

/-! ### Linear algebra: a tall matrix with trivial kernel has a non-zero maximal minor -/

theorem exists_minor_ne_zero {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin r) ℂ)
    (hM : ∀ v : Fin r → ℂ, M.mulVec v = 0 → v = 0) :
    ∃ a : Fin (r + 1), (M.submatrix a.succAbove id).det ≠ 0 := by
  have hker : LinearMap.ker (Matrix.vecMulLinear M) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hw' : Matrix.vecMul w M = 0 := by simpa using hw
  obtain ⟨a, ha⟩ : ∃ a, w a ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hw0 (funext hc)
  refine ⟨a, fun hdet => ?_⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv0
  apply hM
  have hrows : ∀ k, M.mulVec v (a.succAbove k) = 0 := fun k => congrFun hv k
  have h1 : w ⬝ᵥ M.mulVec v = 0 := by
    rw [Matrix.dotProduct_mulVec, hw', zero_dotProduct]
  rw [dotProduct, Fin.sum_univ_succAbove _ a] at h1
  simp only [hrows, mul_zero, Finset.sum_const_zero, add_zero] at h1
  have ha0 : M.mulVec v a = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h ha
    · exact h
  funext b
  rcases Fin.eq_self_or_eq_succAbove a b with rfl | ⟨k, rfl⟩
  · exact ha0
  · exact hrows k

/-! ### A determinant is bounded by the product of the absolute column sums -/

theorem norm_det_le {r : ℕ} (N : Matrix (Fin r) (Fin r) ℂ) :
    ‖N.det‖ ≤ ∏ i, ∑ k, ‖N k i‖ := by
  rw [Matrix.det_apply]
  calc ‖∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, N (σ i) i‖
      ≤ ∑ σ : Equiv.Perm (Fin r), ‖Equiv.Perm.sign σ • ∏ i, N (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm (Fin r), ∏ i, ‖N (σ i) i‖ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ f : Fin r → Fin r, ∏ i, ‖N (f i) i‖ := by
        have e := Finset.sum_map (Finset.univ : Finset (Equiv.Perm (Fin r)))
          ⟨fun σ => (σ : Fin r → Fin r), DFunLike.coe_injective⟩
          (fun f => ∏ i, ‖N (f i) i‖)
        simp only [Function.Embedding.coeFn_mk] at e
        rw [← e]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = ∏ i, ∑ k, ‖N k i‖ := by
        rw [Finset.prod_univ_sum]
        simp [Fintype.piFinset_univ]

/-! ### The cylinder matrix at `i` -/

theorem card_siteQ_le (h n N : ℕ) (u v : ℤ) :
    (Finset.univ.filter fun i : Fin N => siteQ h n i = u ∨ siteQ h n i = v).card ≤ 2 := by
  have key := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun i : Fin N => siteQ h n i = u ∨ siteQ h n i = v)
    (t := (Finset.univ : Finset Bool)) (fun i => decide (siteQ h n i = u))
    (fun _ _ => Finset.mem_univ _) ?_
  · simpa using key
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    simp only [decide_eq_decide] at hij
    ext
    unfold siteQ at *
    omega

theorem col_sum_le (h n : ℕ) (j : Fin (n + h - 1)) :
    ∑ i, ‖aeval Complex.I (Bcyl h n i j)‖ ≤ 4 := by
  have hent : ∀ i : Fin (n + h - 1 + 1), ‖aeval Complex.I (Bcyl h n i j)‖ ≤
      (if siteQ h n i = siteP h n j - 1 ∨ siteQ h n i = siteP h n j + 1 then (1 : ℝ) else 0) +
      (if siteQ h n i = siteP h n j - (2 * (h : ℤ) - 1) ∨
          siteQ h n i = siteP h n j + (2 * (h : ℤ) - 1) then (1 : ℝ) else 0) := by
    intro i
    have e1 : (siteQ h n i + 1 = siteP h n j ∨ siteQ h n i - 1 = siteP h n j) ↔
        (siteQ h n i = siteP h n j - 1 ∨ siteQ h n i = siteP h n j + 1) := by omega
    have e2 : (siteQ h n i + (2 * (h : ℤ) - 1) = siteP h n j ∨
          siteQ h n i - (2 * (h : ℤ) - 1) = siteP h n j) ↔
        (siteQ h n i = siteP h n j - (2 * (h : ℤ) - 1) ∨
          siteQ h n i = siteP h n j + (2 * (h : ℤ) - 1)) := by omega
    simp only [Bcyl, Matrix.of_apply, e1, e2, map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · split_ifs <;> simp
    · split_ifs <;> simp
  calc ∑ i, ‖aeval Complex.I (Bcyl h n i j)‖
      ≤ ∑ i : Fin (n + h - 1 + 1),
        ((if siteQ h n i = siteP h n j - 1 ∨ siteQ h n i = siteP h n j + 1 then (1 : ℝ) else 0) +
        (if siteQ h n i = siteP h n j - (2 * (h : ℤ) - 1) ∨
          siteQ h n i = siteP h n j + (2 * (h : ℤ) - 1) then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun i _ => hent i
    _ ≤ 2 + 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
        refine add_le_add ?_ ?_ <;> exact_mod_cast card_siteQ_le h n _ _ _
    _ = 4 := by norm_num

theorem minor_eval (h n : ℕ) (a : Fin (n + h - 1 + 1)) :
    aeval Complex.I (cylMinor h n a)
      = (((Bcyl h n).map (aeval Complex.I)).submatrix a.succAbove id).det := by
  unfold cylMinor
  rw [AlgHom.map_det]
  rfl

theorem norm_minor_le (h n : ℕ) (a : Fin (n + h - 1 + 1)) :
    ‖aeval Complex.I (cylMinor h n a)‖ ≤ 4 ^ (n + h - 1) := by
  rw [minor_eval]
  calc ‖(((Bcyl h n).map (aeval Complex.I)).submatrix a.succAbove id).det‖
      ≤ ∏ i, ∑ k, ‖(((Bcyl h n).map (aeval Complex.I)).submatrix a.succAbove id) k i‖ :=
        norm_det_le _
    _ ≤ ∏ _i : Fin (n + h - 1), (4 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (fun i _ => le_trans ?_ (col_sum_le h n i))
        rw [Fin.sum_univ_succAbove _ a]
        exact le_add_of_nonneg_left (norm_nonneg _)
    _ = 4 ^ (n + h - 1) := by simp

/-! ### Evaluation at `i` in the Gaussian integers -/

/-- Evaluation of an integer polynomial at `i ∈ ℤ[i]`. -/
noncomputable def evG : ℤ[X] →ₐ[ℤ] GaussianInt := aeval (⟨0, 1⟩ : GaussianInt)

theorem toComplex_evG (p : ℤ[X]) : GaussianInt.toComplex (evG p) = aeval Complex.I p := by
  unfold evG
  rw [aeval_def, aeval_def, hom_eval₂]
  have e1 : GaussianInt.toComplex.comp (algebraMap ℤ GaussianInt) = algebraMap ℤ ℂ :=
    RingHom.ext_int _ _
  have e2 : GaussianInt.toComplex ⟨0, 1⟩ = Complex.I := by
    rw [GaussianInt.toComplex_def]; simp
  rw [e1, e2]

theorem evG_comp_neg (p : ℤ[X]) : evG (p.comp (-X)) = star (evG p) := by
  unfold evG
  rw [aeval_comp]
  simp only [map_neg, aeval_X]
  rw [aeval_def, aeval_def, ← starRingEnd_apply, hom_eval₂]
  congr 1

/-! ### Number theory in `ℤ[i]` -/

theorem gauss_nt (α : GaussianInt) (c : ℤ) (hc : 0 < c)
    (hdvd : α ∣ star α * (c : GaussianInt)) :
    ∃ l s a b c' d : ℕ, α.norm = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 ∧ α.norm = (l : ℤ) ^ 2 * s ∧
      l ∣ a ∧ l ∣ b ∧ s = c' ^ 2 + d ^ 2 ∧ (s : ℤ) ≤ 2 * c := by
  by_cases hg : Int.gcd α.re α.im = 0
  · have hx : α.re = 0 := (Int.gcd_eq_zero_iff.1 hg).1
    have hy : α.im = 0 := (Int.gcd_eq_zero_iff.1 hg).2
    refine ⟨0, 0, 0, 0, 0, 0, ?_⟩
    simp [Zsqrtd.norm_def, hx, hy]
    exact hc.le
  obtain ⟨u, v, huv⟩ : ∃ u v : ℤ, (Int.gcd α.re α.im : ℤ) = α.re * u + α.im * v :=
    ⟨_, _, Int.gcd_eq_gcd_ab α.re α.im⟩
  obtain ⟨a', ha'⟩ := Int.gcd_dvd_left α.re α.im
  obtain ⟨b', hb'⟩ := Int.gcd_dvd_right α.re α.im
  have hg0 : (Int.gcd α.re α.im : ℤ) ≠ 0 := by exact_mod_cast hg
  generalize (Int.gcd α.re α.im : ℤ) = g at huv ha' hb' hg0
  have hbez : a' * u + b' * v = 1 :=
    mul_left_cancel₀ hg0 (by linear_combination (-1 : ℤ) * huv - u * ha' - v * hb')
  obtain ⟨γ, hγ⟩ := hdvd
  rw [Zsqrtd.ext_iff] at hγ
  obtain ⟨E1, E2⟩ := hγ
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast] at E1 E2
  have E1' : a' * c = a' * γ.re - b' * γ.im :=
    mul_left_cancel₀ hg0 (by linear_combination E1 + (γ.re - c) * ha' - γ.im * hb')
  have E2' : -(b' * c) = a' * γ.im + b' * γ.re :=
    mul_left_cancel₀ hg0 (by linear_combination E2 + (c + γ.re) * hb' + γ.im * ha')
  have h1 : (a' ^ 2 - b' ^ 2) * c = (a' ^ 2 + b' ^ 2) * γ.re := by
    linear_combination a' * E1' + b' * E2'
  have h2 : -(2 * a' * b' * c) = (a' ^ 2 + b' ^ 2) * γ.im := by
    linear_combination a' * E2' - b' * E1'
  have hNdvd : (a' ^ 2 + b' ^ 2) ∣ 2 * c :=
    ⟨u ^ 2 * (γ.re + c) - 2 * u * v * γ.im + v ^ 2 * (c - γ.re), by
      linear_combination (-2 * c * (1 + a' * u + b' * v)) * hbez + (u ^ 2 - v ^ 2) * h1
        - 2 * u * v * h2⟩
  have hs : ((a'.natAbs ^ 2 + b'.natAbs ^ 2 : ℕ) : ℤ) = a' ^ 2 + b' ^ 2 := by
    push_cast
    rw [sq_abs, sq_abs]
  refine ⟨g.natAbs, a'.natAbs ^ 2 + b'.natAbs ^ 2, α.re.natAbs, α.im.natAbs, a'.natAbs,
    b'.natAbs, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [Zsqrtd.norm_def, Int.natAbs_sq, Int.natAbs_sq]
    ring
  · rw [Zsqrtd.norm_def, Int.natAbs_sq, hs, ha', hb']
    ring
  · exact Int.natAbs_dvd_natAbs.2 ⟨a', ha'⟩
  · exact Int.natAbs_dvd_natAbs.2 ⟨b', hb'⟩
  · rw [hs]
    exact Int.le_of_dvd (by positivity) hNdvd

/-! ### The theorem -/

theorem hanusa (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    ∃ l s a b c d : ℕ,
      numTilings h n = a ^ 2 + b ^ 2 ∧ numTilings h n = l ^ 2 * s ∧
      l ∣ a ∧ l ∣ b ∧ s = c ^ 2 + d ^ 2 ∧ s ≤ 2 * 16 ^ (n + h - 1) := by
  obtain ⟨m, q, p, hq, hp⟩ := exists_enum_up h n hh
  have hQ := enum_full_Q h n hh m q hq
  have hP := enum_full_P h n hh m p hp
  have hK := kasteleyn_abs h n hh _ _ hQ hP
  rw [det_full] at hK
  have hcore := core h n hh hn m q p hq hp
  have hsym := detM_eq m q p
  have hnd := cyl_nondeg h n hh hn _ _ hQ hP Complex.I
  rw [det_full] at hnd
  generalize Matrix.det (Matrix.of fun i j => wtP (q i) (p j)) = Pp at hK hcore hsym hnd
  generalize Matrix.det (Matrix.of fun i j => wtM (q i) (p j)) = Pm at hK hcore hsym hnd
  have hm : evG Pm = star (evG Pp) ∨ evG Pm = -star (evG Pp) := by
    rcases hsym with e | e
    · left; rw [e, evG_comp_neg]
    · right; rw [e, map_neg, evG_comp_neg]
  -- the number of tilings is the norm of `α = D₊(i)`
  have hN : (numTilings h n : ℤ) = (evG Pp).norm := by
    have e0 : (evG (Pp * Pm)).norm = (evG Pp).norm * (evG Pp).norm := by
      rw [map_mul, Zsqrtd.norm_mul]
      rcases hm with e | e <;> rw [e] <;> simp [Zsqrtd.norm_conj, Zsqrtd.norm_neg]
    have h1 : ((numTilings h n : ℤ) : ℝ) ^ 2 = (((evG Pp).norm * (evG Pp).norm : ℤ) : ℝ) := by
      rw [← e0, GaussianInt.intCast_real_norm, toComplex_evG, Complex.normSq_eq_norm_sq, hK]
      simp
    have h2 : (numTilings h n : ℤ) ^ 2 = (evG Pp).norm ^ 2 := by
      rw [sq (evG Pp).norm]
      exact_mod_cast h1
    exact (sq_eq_sq₀ (by positivity) (GaussianInt.norm_nonneg _)).1 h2
  by_cases h0 : numTilings h n = 0
  · exact ⟨0, 0, 0, 0, 0, 0, by simp [h0]⟩
  -- a non-vanishing maximal minor of `B(i)`
  obtain ⟨a, ha⟩ : ∃ a, aeval Complex.I (cylMinor h n a) ≠ 0 := by
    have hD : aeval Complex.I (Pp * Pm) ≠ 0 := by
      intro hc
      rw [hc, norm_zero] at hK
      exact h0 (by exact_mod_cast hK.symm)
    obtain ⟨a, ha⟩ := exists_minor_ne_zero ((Bcyl h n).map (aeval Complex.I))
      (fun v hv => by
        by_contra hv0
        exact hD (hnd v hv0 hv))
    exact ⟨a, by rwa [minor_eval]⟩
  have hμ : evG (cylMinor h n a) ≠ 0 := by
    intro hc
    apply ha
    rw [← toComplex_evG, hc, map_zero]
  have hc : 0 < (evG (cylMinor h n a)).norm := GaussianInt.norm_pos.2 hμ
  have hcb : (evG (cylMinor h n a)).norm ≤ 16 ^ (n + h - 1) := by
    have h1 : (((evG (cylMinor h n a)).norm : ℤ) : ℝ) ≤ ((16 ^ (n + h - 1) : ℤ) : ℝ) := by
      rw [GaussianInt.intCast_real_norm, toComplex_evG, Complex.normSq_eq_norm_sq]
      have h2 := norm_minor_le h n a
      have h3 : ‖aeval Complex.I (cylMinor h n a)‖ ^ 2 ≤ ((4 : ℝ) ^ (n + h - 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 : ((4 : ℝ) ^ (n + h - 1)) ^ 2 = 16 ^ (n + h - 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      push_cast
      linarith
    exact_mod_cast h1
  have hdvd : evG Pp ∣ star (evG Pp) * (((evG (cylMinor h n a)).norm : ℤ) : GaussianInt) := by
    have h1 := map_dvd evG (hcore a a)
    rw [map_mul, map_mul, evG_comp_neg, mul_assoc, ← Zsqrtd.norm_eq_mul_conj] at h1
    rcases hm with e | e
    · rwa [e] at h1
    · rw [e, neg_mul, dvd_neg] at h1
      exact h1
  obtain ⟨l, s, a', b', c', d', h1, h2, h3, h4, h5, h6⟩ := gauss_nt _ _ hc hdvd
  refine ⟨l, s, a', b', c', d', ?_, ?_, h3, h4, h5, ?_⟩
  · exact_mod_cast hN.trans h1
  · exact_mod_cast hN.trans h2
  · have : (s : ℤ) ≤ 2 * 16 ^ (n + h - 1) := by linarith
    exact_mod_cast this

end QPillow
