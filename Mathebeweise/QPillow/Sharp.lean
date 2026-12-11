/-
Sharp form of the main theorem, exactly as in the paper proof `pillow/q-Kissen-Beweis.md`:
`D₊ = G S₊`, `D₋ = G S₋` with `S₊, S₋` coprime, `S₊ S₋` divides `m_a(X) m_b(-X)` for all
maximal minors of the cylinder matrix, and the number of tilings is `l² s` with
`s ≤ 4 ^ (n + h - 1)`.
-/
import Mathebeweise.QPillow.Hanusa
import Mathebeweise.QPillow.Hadamard

open Polynomial

namespace QPillow

namespace Sharp

/-! ### The substitution `X ↦ -X` -/

theorem comp_neg_comp_neg (p : ℤ[X]) : (p.comp (-X)).comp (-X) = p := by
  rw [comp_assoc]
  simp

theorem comp_neg_dvd {p q : ℤ[X]} (h : p ∣ q) : p.comp (-X) ∣ q.comp (-X) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c.comp (-X), mul_comp _ _ _⟩

/-! ### Divisibility in `ℤ[X]` -/

theorem dvd_of_relPrime {G Sp Sm d : ℤ[X]} (hrel : IsRelPrime Sp Sm)
    (h1 : d ∣ G * Sp) (h2 : d ∣ G * Sm) : d ∣ G := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid ℤ[X]
  have h3 : d ∣ gcd (G * Sp) (G * Sm) := dvd_gcd h1 h2
  have h4 : Associated (gcd (G * Sp) (G * Sm)) (G * gcd Sp Sm) := gcd_mul_left' G Sp Sm
  obtain ⟨u, hu⟩ : IsUnit (gcd Sp Sm) := gcd_isUnit_iff_isRelPrime.2 hrel
  refine (h3.trans h4.dvd).trans ?_
  rw [← hu]
  exact Units.mul_right_dvd.2 dvd_rfl

theorem assoc_pm {p q : ℤ[X]} (h : Associated p q) : p = q ∨ p = -q := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.1 u.isUnit
  rw [← hru] at hu
  rcases Int.isUnit_iff.1 hr with rfl | rfl
  · left
    simpa using hu
  · right
    rw [← hu]
    simp

/-! ### The rows of the cylinder matrix at `i` -/

theorem card_siteP_le (h n N : ℕ) (u v : ℤ) :
    (Finset.univ.filter fun j : Fin N => u = siteP h n j ∨ v = siteP h n j).card ≤ 2 := by
  have key := Finset.card_le_card_of_injOn
    (s := Finset.univ.filter fun j : Fin N => u = siteP h n j ∨ v = siteP h n j)
    (t := (Finset.univ : Finset Bool)) (fun j => decide (u = siteP h n j))
    (fun _ _ => Finset.mem_univ _) ?_
  · simpa using key
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    simp only [decide_eq_decide] at hij
    ext
    unfold siteP at *
    omega

theorem norm_sq_entry (h n : ℕ) (i : Fin (n + h - 1 + 1)) (j : Fin (n + h - 1)) :
    ‖aeval Complex.I (Bcyl h n i j)‖ ^ 2 =
      (if siteQ h n i + 1 = siteP h n j ∨ siteQ h n i - 1 = siteP h n j then (1 : ℝ) else 0) +
      (if siteQ h n i + (2 * (h : ℤ) - 1) = siteP h n j ∨
          siteQ h n i - (2 * (h : ℤ) - 1) = siteP h n j then (1 : ℝ) else 0) := by
  simp only [Bcyl, Matrix.of_apply]
  split_ifs <;> simp [Complex.sq_norm, Complex.normSq_apply]

theorem row_sq_sum_le (h n : ℕ) (i : Fin (n + h - 1 + 1)) :
    ∑ j, ‖aeval Complex.I (Bcyl h n i j)‖ ^ 2 ≤ 4 := by
  simp only [norm_sq_entry]
  calc _ ≤ (2 : ℝ) + 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
        refine add_le_add ?_ ?_ <;> exact_mod_cast card_siteP_le h n _ _ _
    _ = 4 := by norm_num

theorem norm_minor_le_two (h n : ℕ) (a : Fin (n + h - 1 + 1)) :
    ‖aeval Complex.I (cylMinor h n a)‖ ≤ 2 ^ (n + h - 1) := by
  rw [minor_eval]
  refine (hadamard _).trans ?_
  calc _ ≤ ∏ _k : Fin (n + h - 1), (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _) (fun k _ => ?_)
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        have := row_sq_sum_le h n (a.succAbove k)
        norm_num
        exact this
    _ = 2 ^ (n + h - 1) := by simp

/-! ### Passing to natural numbers -/

theorem final_nat (N r : ℕ) (g x y A B : ℤ) (hA : g ∣ A) (hB : g ∣ B)
    (h1 : (N : ℤ) = A ^ 2 + B ^ 2) (h2 : (N : ℤ) = g ^ 2 * (x ^ 2 + y ^ 2))
    (h3 : x ^ 2 + y ^ 2 ≤ 4 ^ r) :
    ∃ l s a b c d : ℕ, N = a ^ 2 + b ^ 2 ∧ N = l ^ 2 * s ∧
      l ∣ a ∧ l ∣ b ∧ s = c ^ 2 + d ^ 2 ∧ s ≤ 4 ^ r := by
  refine ⟨g.natAbs, x.natAbs ^ 2 + y.natAbs ^ 2, A.natAbs, B.natAbs, x.natAbs, y.natAbs,
    ?_, ?_, Int.natAbs_dvd_natAbs.2 hA, Int.natAbs_dvd_natAbs.2 hB, rfl, ?_⟩
  · have : (N : ℤ) = ((A.natAbs ^ 2 + B.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, h1]
    exact_mod_cast this
  · have : (N : ℤ) = ((g.natAbs ^ 2 * (x.natAbs ^ 2 + y.natAbs ^ 2) : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs, h2]
    exact_mod_cast this
  · have : ((x.natAbs ^ 2 + y.natAbs ^ 2 : ℕ) : ℤ) ≤ ((4 ^ r : ℕ) : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs]
      exact h3
    exact_mod_cast this

end Sharp

open Sharp

/-- Structure theorem: common factor `G` and coprime cofactors `Sp`, `Sm`. -/
theorem structure_thm (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) :
    ∃ G Sp Sm : ℤ[X],
      (Matrix.of fun i j => wtP (q i) (p j)).det = G * Sp ∧
      (Matrix.of fun i j => wtM (q i) (p j)).det = G * Sm ∧
      IsRelPrime Sp Sm ∧
      (G.comp (-X) = G ∨ G.comp (-X) = -G) ∧
      (Sm = Sp.comp (-X) ∨ Sm = -Sp.comp (-X)) ∧
      ∀ a b : Fin (n + h - 1 + 1),
        Sp * Sm ∣ cylMinor h n a * (cylMinor h n b).comp (-X) := by
  have hcore := core h n hh hn m q p hq hp
  have hsym := detM_eq m q p
  have hu := detP_eval_zero h n hh m q p hq hp
  generalize Matrix.det (Matrix.of fun i j => wtP (q i) (p j)) = Dp at hcore hsym hu ⊢
  generalize Matrix.det (Matrix.of fun i j => wtM (q i) (p j)) = Dm at hcore hsym ⊢
  have hDp0 : Dp ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨Sp, Sm, G, hrel, hGp, hGm⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors Dp hDp0 Dm
  subst hGp hGm
  have hG0 : G ≠ 0 := left_ne_zero_of_mul hDp0
  have hsym2 : (G * Sm).comp (-X) = G * Sp ∨ (G * Sm).comp (-X) = -(G * Sp) := by
    rcases hsym with e | e
    · left
      rw [e, comp_neg_comp_neg]
    · right
      rw [e, neg_comp, comp_neg_comp_neg]
  -- `G * Sm ∣ (G * Sp)(-X)` and `(G * Sm)(-X) ∣ G * Sp`
  have hsym3 : G * Sm ∣ (G * Sp).comp (-X) := by
    rcases hsym with e | e
    · rw [e]
    · rw [e, neg_dvd]
  have hsym4 : (G * Sm).comp (-X) ∣ G * Sp := by
    rcases hsym2 with e | e
    · rw [e]
    · rw [e, neg_dvd]
  have hsym5 : (G * Sp).comp (-X) ∣ G * Sm := by
    rcases hsym with e | e
    · rw [e]
    · rw [e, dvd_neg]
  have h1 : G.comp (-X) ∣ G := by
    apply dvd_of_relPrime hrel
    · exact (comp_neg_dvd (Dvd.intro Sm rfl : G ∣ G * Sm)).trans hsym4
    · exact (comp_neg_dvd (Dvd.intro Sp rfl : G ∣ G * Sp)).trans hsym5
  have h2 : G ∣ G.comp (-X) := by
    have := comp_neg_dvd h1
    rwa [comp_neg_comp_neg] at this
  have hGs : G.comp (-X) = G ∨ G.comp (-X) = -G := assoc_pm (associated_of_dvd_dvd h1 h2)
  have hSs : Sm = Sp.comp (-X) ∨ Sm = -Sp.comp (-X) := by
    rcases hsym with e | e <;> rcases hGs with g | g <;> rw [mul_comp, g] at e
    · left
      exact mul_left_cancel₀ hG0 e
    · right
      exact mul_left_cancel₀ hG0 (by linear_combination e)
    · right
      exact mul_left_cancel₀ hG0 (by linear_combination e)
    · left
      exact mul_left_cancel₀ hG0 (by linear_combination e)
  refine ⟨G, Sp, Sm, rfl, rfl, hrel, hGs, hSs, fun a b => ?_⟩
  have d1 : Sp ∣ cylMinor h n a * (cylMinor h n b).comp (-X) := by
    have h3 := hcore a b
    rw [mul_assoc, mul_assoc] at h3
    exact hrel.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hG0).1 h3)
  have d2 : Sm ∣ cylMinor h n a * (cylMinor h n b).comp (-X) := by
    have h3 := comp_neg_dvd (hcore b a)
    have e3 : (G * Sm * cylMinor h n b * (cylMinor h n a).comp (-X)).comp (-X)
        = (G * Sm).comp (-X) * (cylMinor h n a * (cylMinor h n b).comp (-X)) := by
      simp only [mul_comp, comp_neg_comp_neg]
      ring
    rw [e3] at h3
    have h4 : G * Sm ∣ G * (Sp * (cylMinor h n a * (cylMinor h n b).comp (-X))) := by
      rw [← mul_assoc]
      exact hsym3.trans (h3.trans (mul_dvd_mul_right hsym4 _))
    exact hrel.symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left hG0).1 h4)
  exact hrel.mul_dvd d1 d2

/-- Hanusa's conjecture 6.1, parts 1 and 3, with the sharp bound of the paper proof. -/
theorem hanusa_sharp (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    ∃ l s a b c d : ℕ,
      numTilings h n = a ^ 2 + b ^ 2 ∧ numTilings h n = l ^ 2 * s ∧
      l ∣ a ∧ l ∣ b ∧ s = c ^ 2 + d ^ 2 ∧ s ≤ 4 ^ (n + h - 1) := by
  obtain ⟨m, q, p, hq, hp⟩ := exists_enum_up h n hh
  have hQ := enum_full_Q h n hh m q hq
  have hP := enum_full_P h n hh m p hp
  have hK := kasteleyn_abs h n hh _ _ hQ hP
  rw [det_full] at hK
  have hsym := detM_eq m q p
  have hnd := cyl_nondeg h n hh hn _ _ hQ hP Complex.I
  rw [det_full] at hnd
  obtain ⟨G, Sp, Sm, hDp, hDm, -, hGs, hSs, hdiv⟩ := structure_thm h n hh hn m q p hq hp
  generalize Matrix.det (Matrix.of fun i j => wtP (q i) (p j)) = Pp at hK hsym hnd hDp
  generalize Matrix.det (Matrix.of fun i j => wtM (q i) (p j)) = Pm at hK hsym hnd hDm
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
  have hcb : (evG (cylMinor h n a)).norm ≤ 4 ^ (n + h - 1) := by
    have h1 : (((evG (cylMinor h n a)).norm : ℤ) : ℝ) ≤ ((4 ^ (n + h - 1) : ℤ) : ℝ) := by
      rw [GaussianInt.intCast_real_norm, toComplex_evG, Complex.normSq_eq_norm_sq]
      have h2 := norm_minor_le_two h n a
      have h3 : ‖aeval Complex.I (cylMinor h n a)‖ ^ 2 ≤ ((2 : ℝ) ^ (n + h - 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 : ((2 : ℝ) ^ (n + h - 1)) ^ 2 = 4 ^ (n + h - 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      push_cast
      linarith
    exact_mod_cast h1
  -- `γ = G(i)`, `σ = S₊(i)`
  obtain ⟨γ, hγd⟩ : ∃ γ, γ = evG G := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = evG Sp := ⟨_, rfl⟩
  have hα : evG Pp = γ * σ := by rw [hDp, map_mul, hγd, hσd]
  have hγ : star γ = γ ∨ star γ = -γ := by
    rcases hGs with e | e
    · left; rw [hγd, ← evG_comp_neg, e]
    · right; rw [hγd, ← evG_comp_neg, e, map_neg]
  have hσm : evG Sm = star σ ∨ evG Sm = -star σ := by
    rcases hSs with e | e
    · left; rw [e, evG_comp_neg, hσd]
    · right; rw [e, map_neg, evG_comp_neg, hσd]
  have hd : ((σ.norm : ℤ) : GaussianInt) ∣ (((evG (cylMinor h n a)).norm : ℤ) : GaussianInt) := by
    have h1 := map_dvd evG (hdiv a a)
    rw [map_mul, map_mul, evG_comp_neg, ← Zsqrtd.norm_eq_mul_conj, ← hσd] at h1
    rcases hσm with e | e <;> rw [e] at h1
    · rwa [← Zsqrtd.norm_eq_mul_conj] at h1
    · rwa [mul_neg, neg_dvd, ← Zsqrtd.norm_eq_mul_conj] at h1
  have hd' : σ.norm ∣ (evG (cylMinor h n a)).norm := (Zsqrtd.intCast_dvd_intCast _ _).1 hd
  have hs : σ.re ^ 2 + σ.im ^ 2 ≤ 4 ^ (n + h - 1) := by
    have := (Int.le_of_dvd hc hd').trans hcb
    rw [Zsqrtd.norm_def] at this
    linarith
  rw [hα] at hN
  rw [Zsqrtd.norm_def] at hN
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hN
  rcases hγ with e | e
  · have hi : γ.im = 0 := by
      have := congrArg Zsqrtd.im e
      simp only [Zsqrtd.im_star] at this
      omega
    rw [hi] at hN
    exact final_nat _ _ γ.re σ.re σ.im (γ.re * σ.re) (γ.re * σ.im) (dvd_mul_right _ _)
      (dvd_mul_right _ _) (by rw [hN]; ring) (by rw [hN]; ring) hs
  · have hr : γ.re = 0 := by
      have := congrArg Zsqrtd.re e
      simp only [Zsqrtd.re_star, Zsqrtd.re_neg] at this
      omega
    rw [hr] at hN
    exact final_nat _ _ γ.im σ.re σ.im (γ.im * σ.im) (γ.im * σ.re) (dvd_mul_right _ _)
      (dvd_mul_right _ _) (by rw [hN]; ring) (by rw [hN]; ring) hs

end QPillow
