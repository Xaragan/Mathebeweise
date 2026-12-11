/-
Module XC: cylinder solutions.  `ker (T - ε)` is the kernel of the cylinder matrix `B(εμ)`,
the rotation corresponds to the flip, and the dimension of the `π`-symmetric part is the
multiplicity of `χ(εX)`.  Paper: `pillow/q-Kissen-Hanusa-exakt.md`, Lemma 2.1 and (3.1).
-/
import Mathebeweise.QPillow.XDefs

open Polynomial

namespace QPillow

namespace XCyl

/-! ### Lemma 2.1 -/

theorem bcyl0 (h n : ℕ) (i : Fin (n + h - 1 + 1)) (j : Fin (n + h - 1)) :
    (Bcyl h n i j).eval 0 = if (i : ℕ) = j ∨ (i : ℕ) = j + 1 then 1 else 0 := by
  simp only [Bcyl, Matrix.of_apply, eval_add]
  rw [apply_ite (eval 0), apply_ite (eval 0)]
  simp only [eval_one, eval_zero, eval_X, ite_self, add_zero]
  refine if_congr ?_ rfl rfl
  simp only [siteQ, siteP]
  omega

theorem Fchi_eval_zero (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (i j : Fin ((n + h) / 2)) :
    (Fchi h n i j).eval 0 = if (j : ℕ) = i ∨ (j : ℕ) + 1 = i then 1 else 0 := by
  have hi := i.2
  have hj := j.2
  have hj' : (j : ℕ) < n + h - 1 := by omega
  simp only [Fchi, Matrix.of_apply, hj', ↓reduceDIte]
  have hb := bcyl0 h n ⟨n + h - 1 - i, by omega⟩ ⟨n + h - 1 - 1 - j, by omega⟩
  have hb2 := bcyl0 h n ⟨n + h - 1 - i, by omega⟩ ⟨j, hj'⟩
  dsimp only at hb hb2
  by_cases h1 : 2 * (j : ℕ) + 1 = n + h - 1
  · simp only [h1, ↓reduceIte, add_zero]
    rw [hb]
    refine if_congr ?_ rfl rfl
    omega
  · have hz : ¬ (n + h - 1 - (i : ℕ) = j ∨ n + h - 1 - (i : ℕ) = j + 1) := by omega
    simp only [h1, ↓reduceIte, eval_add, eval_mul]
    rw [hb, hb2, if_neg hz, mul_zero, add_zero]
    refine if_congr ?_ rfl rfl
    omega

theorem chi_eq_one (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) : (chi h n).eval 0 = 1 := by
  unfold chi
  have e : eval 0 (Fchi h n).det = ((evalRingHom (0 : ℤ)).mapMatrix (Fchi h n)).det :=
    RingHom.map_det (evalRingHom 0) (Fchi h n)
  rw [e, Matrix.det_of_lowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    show eval 0 (Fchi h n i i) = 1
    rw [Fchi_eval_zero h n hh hn, if_pos (Or.inl rfl)]
  · intro i j hij
    have hij' : i < j := hij
    show eval 0 (Fchi h n i j) = 0
    rw [Fchi_eval_zero h n hh hn, if_neg]
    rw [Fin.lt_def] at hij'
    omega

section Ring

variable {A : Type*} [CommRing A]

/-! ### The sign `ε ^ y` for integers `y` -/

/-- `ε ^ y` for an integer `y`, when `ε * ε = 1`. -/
def ep (ε : A) (y : ℤ) : A := if y % 2 = 0 then 1 else ε

theorem ep_succ (ε : A) (hε : ε * ε = 1) (y : ℤ) : ep ε (y + 1) = ε * ep ε y := by
  unfold ep
  split_ifs with h1 h2 h2
  · exfalso; omega
  · rw [hε]
  · rw [mul_one]
  · exfalso; omega

theorem ep_pred (ε : A) (hε : ε * ε = 1) (y : ℤ) : ep ε (y - 1) = ε * ep ε y := by
  unfold ep
  split_ifs with h1 h2 h2
  · exfalso; omega
  · rw [hε]
  · rw [mul_one]
  · exfalso; omega

theorem ep_neg (ε : A) (y : ℤ) : ep ε (-y) = ep ε y := by
  unfold ep
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; omega
  · exfalso; omega
  · rfl

theorem ep_nat (ε : A) (hε : ε * ε = 1) (k : ℕ) : ep ε (k : ℤ) = ε ^ k := by
  induction k with
  | zero => simp [ep]
  | succ k ih => push_cast; rw [ep_succ ε hε, ih, pow_succ, mul_comm]

/-! ### The cylinder solution belonging to a kernel vector -/

/-- `Γ` as a function of the site `m`, zero outside the P-sites. -/
noncomputable def gz (h n : ℕ) (Γ : Fin (n + h - 1) → A) (m : ℤ) : A :=
  if hm : (-((n : ℤ) + h - 1) ≤ m ∧ m ≤ (n : ℤ) + h - 1) ∧ (m - (n + h)) % 2 = 0 then
    Γ ⟨((m + n + h - 2) / 2).toNat, by omega⟩
  else 0

theorem gz_site (h n : ℕ) (Γ : Fin (n + h - 1) → A) (j : Fin (n + h - 1)) :
    gz h n Γ (siteP h n j) = Γ j := by
  have hj := j.2
  unfold gz
  rw [dif_pos (by simp only [siteP]; omega)]
  congr 1
  apply Fin.ext
  simp only [siteP]
  omega

theorem gz_out (h n : ℕ) (Γ : Fin (n + h - 1) → A) (t : ℤ) (ht : ¬ |t| ≤ (n : ℤ) + h - 1) :
    gz h n Γ t = 0 := by
  unfold gz
  rw [dif_neg]
  intro hm
  exact ht (abs_le.2 hm.1)

/-- The cylinder solution `ε ^ y · Γ(m)`. -/
noncomputable def psi (h n : ℕ) (ε : A) (Γ : Fin (n + h - 1) → A) (c : Cell) : A :=
  ep ε c.2 * gz h n Γ (mm h c)

theorem row_sum (h n : ℕ) (hh : 1 ≤ h) (ν : A) (G : ℤ → A)
    (hG : ∀ t, ¬ |t| ≤ (n : ℤ) + h - 1 → G t = 0) (i : Fin (n + h - 1 + 1)) :
    ∑ j : Fin (n + h - 1), Polynomial.aeval ν (Bcyl h n i j) * G (siteP h n j) =
      G (siteQ h n i + 1) + G (siteQ h n i - 1)
        + ν * (G (siteQ h n i + (2 * (h : ℤ) - 1)) + G (siteQ h n i - (2 * (h : ℤ) - 1))) := by
  have hi := i.2
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hterm : ∀ j : Fin (n + h - 1),
      (Polynomial.aeval ν) (Bcyl h n i j) * G (siteP h n j) =
        (((if siteQ h n i + 1 = siteP h n j then G (siteP h n j) else 0)
          + (if siteQ h n i - 1 = siteP h n j then G (siteP h n j) else 0))
        + ν *
          ((if siteQ h n i + (2 * (h : ℤ) - 1) = siteP h n j then G (siteP h n j) else 0)
          + (if siteQ h n i - (2 * (h : ℤ) - 1) = siteP h n j then G (siteP h n j) else 0))) := by
    intro j
    simp only [Bcyl, Matrix.of_apply]
    rw [Shift.ite_or_excl (1 : ℤ[X]) (by omega), Shift.ite_or_excl (X : ℤ[X]) (by omega)]
    split_ifs <;> simp only [map_add, map_one, map_zero, aeval_X] <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [Shift.sum_site h n G (siteQ h n i + 1) (by simp only [siteQ]; omega) (hG _),
    Shift.sum_site h n G (siteQ h n i - 1) (by simp only [siteQ]; omega) (hG _),
    Shift.sum_site h n G (siteQ h n i + (2 * (h : ℤ) - 1)) (by simp only [siteQ]; omega) (hG _),
    Shift.sum_site h n G (siteQ h n i - (2 * (h : ℤ) - 1)) (by simp only [siteQ]; omega) (hG _)]

theorem extS_psi (h n : ℕ) (ε : A) (Γ : Fin (n + h - 1) → A) (c : Cell) :
    extS h n (psi h n ε Γ) c = psi h n ε Γ c := by
  unfold extS
  split_ifs with h1
  · rfl
  · unfold psi
    rw [gz_out h n Γ _ h1, mul_zero]

/-- The cylinder solution satisfies (★) at every Q-cell of the strip. -/
theorem psi_eqn (h n : ℕ) (hh : 1 ≤ h) (μ ε : A) (hε : ε * ε = 1) (Γ : Fin (n + h - 1) → A)
    (hΓ : ((Bcyl h n).map (Polynomial.aeval (ε * μ))).mulVec Γ = 0) (q : Cell)
    (hp : (lvl q - n) % 2 = 1) (hi : inStrip h n q) : eqnAt h n μ (psi h n ε Γ) q := by
  obtain ⟨x, y⟩ := q
  have hms := mm_sub_lvl h x y
  have hst := (inStrip_iff h n (x, y)).1 hi
  have hlt : ((mm h (x, y) + n + h - 1) / 2).toNat < n + h - 1 + 1 := by omega
  have hs : siteQ h n ((mm h (x, y) + n + h - 1) / 2).toNat = mm h (x, y) := by
    simp only [siteQ]; omega
  have row : ((Bcyl h n).map (Polynomial.aeval (ε * μ))).mulVec Γ ⟨_, hlt⟩ = (0 : A) :=
    congrFun hΓ ⟨_, hlt⟩
  have row2 : ∑ j : Fin (n + h - 1),
      Polynomial.aeval (ε * μ) (Bcyl h n ⟨_, hlt⟩ j) * gz h n Γ (siteP h n j) = 0 := by
    simp only [gz_site]
    exact row
  rw [row_sum h n hh (ε * μ) (gz h n Γ) (gz_out h n Γ) ⟨_, hlt⟩] at row2
  dsimp only at row2
  rw [hs] at row2
  unfold eqnAt
  rw [extS_psi, extS_psi, extS_psi, extS_psi]
  simp only [psi]
  rw [mm_right, mm_left, mm_up, mm_down, ep_succ ε hε, ep_pred ε hε]
  linear_combination ep ε y * row2

/-- The eigenfunction belonging to a kernel vector, with its forward extension. -/
theorem cyl_struct (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (hε : ε * ε = 1)
    (Γ : Fin (n + h - 1) → A)
    (hΓ : ((Bcyl h n).map (Polynomial.aeval (ε * μ))).mulVec Γ = 0) :
    ∃ φ : kerSub h n μ, Shift.T0 h n hh hn μ φ = ε • φ ∧ Shift.fmap h n hh hn μ ε φ = Γ ∧
      ∀ c, Shift.FH h n c →
        Shift.fwdExt h n hh hn μ (rotK h n hh μ φ) c = psi h n ε Γ (rot c) := by
  have hψ := psi_eqn h n hh μ ε hε Γ hΓ
  have hmem : Shift.res h n (psi h n ε Γ) ∈ kerSub h n μ := by
    apply Shift.res_mem h n hh
    intro q hq
    simp only [Qcells, Finset.mem_filter, mem_region_iff h n hh] at hq
    exact hψ q hq.2 hq.1.2
  have hF : ∀ c, Shift.FH h n c →
      Shift.fwdExt h n hh hn μ ⟨_, hmem⟩ c = psi h n ε Γ c := by
    refine Shift.fwdExt_unique h n hh hn μ ⟨_, hmem⟩ (psi h n ε Γ) (fun q a b _ => hψ q a b) ?_
    intro c hc
    show psi h n ε Γ c = Shift.res h n (psi h n ε Γ) c
    simp only [Shift.res]
    rw [if_pos hc]
  refine ⟨⟨_, hmem⟩, ?_, ?_, ?_⟩
  · apply Subtype.ext
    funext c
    by_cases hc : c ∈ Pcells h n
    · rw [Shift.T0_apply_P h n hh hn μ _ hc, hF _ (Shift.FH_sh h n (Shift.FH_of_P h n hh hc))]
      show psi h n ε Γ (Shift.sh h c) = ε * Shift.res h n (psi h n ε Γ) c
      simp only [Shift.res, if_pos hc, psi, Shift.mm_sh]
      show ep ε (c.2 + 1) * _ = _
      rw [ep_succ ε hε]
      ring
    · rw [Shift.T0_apply_not_P h n hh hn μ _ hc]
      show 0 = ε * Shift.res h n (psi h n ε Γ) c
      simp only [Shift.res, if_neg hc, mul_zero]
  · funext j
    show ε ^ (n + 1) * Shift.fwdExt h n hh hn μ ⟨_, hmem⟩ (Shift.cellP h n (siteP h n j)) = Γ j
    rw [hF _ (Shift.FH_cellP_site h n j j.2)]
    simp only [psi, Shift.mm_cellP, gz_site]
    show ε ^ (n + 1) * (ep ε ((n : ℤ) + 1) * Γ j) = Γ j
    have e1 : ep ε ((n : ℤ) + 1) = ε ^ (n + 1) := by
      have := ep_nat ε hε (n + 1)
      push_cast at this
      exact this
    have e2 : ε ^ (n + 1) * ε ^ (n + 1) = 1 := by rw [← mul_pow, hε, one_pow]
    rw [e1]
    linear_combination Γ j * e2
  · refine Shift.fwdExt_unique h n hh hn μ _ (rotF (psi h n ε Γ)) ?_ ?_
    · intro q a b _
      exact (Shift.eqnAt_rotF h n μ _ q).2
        (hψ (rot q) (by rw [lvl_rot]; omega) ((Shift.inStrip_rot h n q).2 b))
    · intro c hc
      show psi h n ε Γ (rot c) = Shift.res h n (psi h n ε Γ) (rot c)
      simp only [Shift.res]
      rw [if_pos ((rot_mem_P h n hh c).2 hc)]

/-- The forward extension of the rotated eigenfunction. -/
theorem eig_struct (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (hε : ε * ε = 1)
    (φ : kerSub h n μ) (hT : Shift.T0 h n hh hn μ φ = ε • φ) :
    ∀ c, Shift.FH h n c → Shift.fwdExt h n hh hn μ (rotK h n hh μ φ) c
      = psi h n ε (Shift.fmap h n hh hn μ ε φ) (rot c) := by
  obtain ⟨φ', hT', hf', hr'⟩ := cyl_struct h n hh hn μ ε hε _
    (Shift.mulVec_zero h n hh hn μ ε hε φ hT)
  have h0 : φ - φ' = 0 := by
    apply Shift.fmap_inj h n hh hn μ ε hε
    · rw [map_sub, hT, hT', smul_sub]
    · rw [map_sub, hf', sub_self]
  have : φ = φ' := sub_eq_zero.1 h0
  subst this
  exact hr'

end Ring

end XCyl

/-- Lemma 2.1: `χ(0) = ±1`. -/
theorem chi_eval_zero (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) : IsUnit ((chi h n).eval 0) := by
  rw [XCyl.chi_eq_one h n hh hn]
  exact isUnit_one

section Ring

variable {A : Type*} [CommRing A]

/-- Every vector in the kernel of the cylinder matrix comes from an eigenfunction of the shift. -/
theorem cyl_exists (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (hε : ε * ε = 1)
    (Γ : Fin (n + h - 1) → A)
    (hΓ : ((Bcyl h n).map (Polynomial.aeval (ε * μ))).mulVec Γ = 0) :
    ∃ φ : kerSub h n μ, Shift.T0 h n hh hn μ φ = ε • φ ∧ Shift.fmap h n hh hn μ ε φ = Γ := by
  obtain ⟨φ, h1, h2, -⟩ := XCyl.cyl_struct h n hh hn μ ε hε Γ hΓ
  exact ⟨φ, h1, h2⟩

/-- The rotation corresponds to the flip `j ↦ r - 1 - j`, up to the factor `ε`. -/
theorem fmap_rot (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (hε : ε * ε = 1)
    (φ : kerSub h n μ) (hT : Shift.T0 h n hh hn μ φ = ε • φ) :
    Shift.fmap h n hh hn μ ε (rotK h n hh μ φ) = fun j => ε * Shift.fmap h n hh hn μ ε φ (Fin.rev j) := by
  funext j
  have hj := j.2
  show ε ^ (n + 1) * Shift.fwdExt h n hh hn μ (rotK h n hh μ φ) (Shift.cellP h n (siteP h n j)) = _
  rw [XCyl.eig_struct h n hh hn μ ε hε φ hT _ (Shift.FH_cellP_site h n j j.2)]
  simp only [XCyl.psi, mm_rot, Shift.mm_cellP]
  have e0 : -siteP h n j = siteP h n (Fin.rev j) := by
    simp only [siteP, Fin.val_rev]; omega
  rw [e0, XCyl.gz_site]
  show ε ^ (n + 1) * (XCyl.ep ε (1 - ((n : ℤ) + 1)) * _) = _
  have e1 : (1 : ℤ) - ((n : ℤ) + 1) = -(n : ℤ) := by ring
  rw [e1, XCyl.ep_neg, XCyl.ep_nat ε hε]
  have e2 : ε ^ n * ε ^ n = 1 := by rw [← mul_pow, hε, one_pow]
  rw [pow_succ]
  linear_combination ε * Shift.fmap h n hh hn μ ε φ (Fin.rev j) * e2

end Ring

namespace XCyl

section Ring

variable {A : Type*} [CommRing A]

/-! ### Folding a symmetric vector -/

/-- The upper half: `j ↦ r - 1 - j`. -/
def up (h n : ℕ) (j : Fin ((n + h) / 2)) : Fin (n + h - 1) :=
  ⟨n + h - 1 - 1 - j, by have := j.2; omega⟩

theorem range_fold (r N : ℕ) (hN : N = (r + 1) / 2) (f : ℕ → A) :
    ∑ j ∈ Finset.range r, f j =
      ∑ j ∈ Finset.range N, (f (r - 1 - j) + if 2 * j + 1 = r then 0 else f j) := by
  rw [Finset.sum_add_distrib]
  have e1 : ∑ j ∈ Finset.range N, f (r - 1 - j) = ∑ x ∈ Finset.range N, f (r - N + x) := by
    rw [← Finset.sum_range_reflect (fun x => f (r - N + x)) N]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    congr 1
    omega
  have e2 : ∑ j ∈ Finset.range N, (if 2 * j + 1 = r then 0 else f j)
      = ∑ j ∈ Finset.range (r - N), f j := by
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hN' : N = t := by omega
      have hr : r - N = t := by omega
      rw [hr, hN']
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega)]
    · have hN' : N = t + 1 := by omega
      have hr : r - N = t := by omega
      rw [hr, hN', Finset.sum_range_succ, if_pos (by omega), add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega)]
  have hr : ∑ j ∈ Finset.range r, f j = ∑ j ∈ Finset.range (r - N + N), f j := by
    congr 2
    omega
  rw [e1, e2, add_comm, hr, Finset.sum_range_add]

/-- For a `π`-symmetric vector the rows `m' > 0` of `B Γ` are the rows of the folded block. -/
theorem fold_row (h n : ℕ) (ν p : A) (hp : p * p = 1) (hpS : p = ((piS h n : ℤ) : A))
    (Γ : Fin (n + h - 1) → A) (hΓ : ∀ j, Γ (Fin.rev j) = p * Γ j) (i : Fin ((n + h) / 2)) :
    ((Bcyl h n).map (aeval ν)).mulVec Γ ⟨n + h - 1 - i, by omega⟩ =
      ((Fchi h n).map (aeval ν)).mulVec (fun j => Γ (up h n j)) i := by
  have hi := i.2
  let f : ℕ → A := fun j =>
    if hj : j < n + h - 1 then
      aeval ν (Bcyl h n ⟨n + h - 1 - i, by omega⟩ ⟨j, hj⟩) * Γ ⟨j, hj⟩
    else 0
  have hf : ∀ j (hj : j < n + h - 1),
      f j = aeval ν (Bcyl h n ⟨n + h - 1 - i, by omega⟩ ⟨j, hj⟩) * Γ ⟨j, hj⟩ :=
    fun j hj => dif_pos hj
  have key : ∀ b g : A, p * b * (p * g) = b * g := fun b g => by linear_combination b * g * hp
  have e1 : ((Bcyl h n).map (aeval ν)).mulVec Γ ⟨n + h - 1 - i, by omega⟩
      = ∑ j ∈ Finset.range (n + h - 1), f j := by
    rw [← Fin.sum_univ_eq_sum_range]
    show ∑ j : Fin (n + h - 1), aeval ν (Bcyl h n ⟨n + h - 1 - i, by omega⟩ j) * Γ j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf j j.2]
  have e2 : ((Fchi h n).map (aeval ν)).mulVec (fun j => Γ (up h n j)) i
      = ∑ j ∈ Finset.range ((n + h) / 2),
          (f (n + h - 1 - 1 - j) + if 2 * j + 1 = n + h - 1 then 0 else f j) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => f (n + h - 1 - 1 - j) + if 2 * j + 1 = n + h - 1 then 0 else f j)]
    show ∑ j : Fin ((n + h) / 2), aeval ν (Fchi h n i j) * Γ (up h n j) = _
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.2
    have hj' : (j : ℕ) < n + h - 1 := by omega
    rw [hf _ (show n + h - 1 - 1 - (j : ℕ) < n + h - 1 by omega)]
    simp only [Fchi, Matrix.of_apply, hj', ↓reduceDIte]
    by_cases h1 : 2 * (j : ℕ) + 1 = n + h - 1
    · simp only [h1, ↓reduceIte, add_zero]
      rfl
    · simp only [h1, ↓reduceIte]
      rw [hf _ hj', map_add, map_mul, aeval_C, add_mul]
      have hrev : Γ (up h n j) = p * Γ ⟨j, hj'⟩ := by
        rw [← hΓ]
        congr 1
        apply Fin.ext
        simp only [Fin.val_rev, up]
        omega
      have hc : (algebraMap ℤ A) (piS h n) = p := by rw [hpS]; exact eq_intCast _ _
      congr 1
      rw [hrev, hc]
      exact key _ _
  rw [e1, e2]
  exact range_fold (n + h - 1) ((n + h) / 2) (by omega) f

theorem bcyl_rev (h n : ℕ) (i : Fin (n + h - 1 + 1)) (j : Fin (n + h - 1)) :
    Bcyl h n (Fin.rev i) (Fin.rev j) = Bcyl h n i j := by
  have hi := i.2
  have hj := j.2
  simp only [Bcyl, Matrix.of_apply, siteQ, siteP, Fin.val_rev]
  congr 1 <;> refine if_congr ?_ rfl rfl <;> omega

theorem flip_row (h n : ℕ) (ν p : A) (Γ : Fin (n + h - 1) → A)
    (hΓ : ∀ j, Γ (Fin.rev j) = p * Γ j) (i : Fin (n + h - 1 + 1)) :
    ((Bcyl h n).map (aeval ν)).mulVec Γ (Fin.rev i)
      = p * ((Bcyl h n).map (aeval ν)).mulVec Γ i := by
  show ∑ j, aeval ν (Bcyl h n (Fin.rev i) j) * Γ j = p * ∑ j, aeval ν (Bcyl h n i j) * Γ j
  rw [← Equiv.sum_comp Fin.revPerm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.revPerm_apply, bcyl_rev, hΓ]
  ring

/-- A `π`-symmetric vector whose half is in the kernel of the folded block is in the kernel of
the cylinder matrix. -/
theorem B_zero (h n : ℕ) (hnh : 1 ≤ n + h) (ν p : A) (hp : p * p = 1) (hpS : p = ((piS h n : ℤ) : A))
    (h2 : ∀ x : A, x + x = 0 → x = 0)
    (Γ : Fin (n + h - 1) → A) (hΓ : ∀ j, Γ (Fin.rev j) = p * Γ j)
    (hF : ((Fchi h n).map (aeval ν)).mulVec (fun j => Γ (up h n j)) = 0) :
    ((Bcyl h n).map (aeval ν)).mulVec Γ = 0 := by
  have c1 : ∀ i : Fin (n + h - 1 + 1), n + h - 1 - (i : ℕ) < (n + h) / 2 →
      ((Bcyl h n).map (aeval ν)).mulVec Γ i = 0 := by
    intro i hi
    have hi' := i.2
    have e := fold_row h n ν p hp hpS Γ hΓ ⟨n + h - 1 - i, hi⟩
    rw [hF] at e
    have hi2 : (⟨n + h - 1 - ((⟨n + h - 1 - i, hi⟩ : Fin ((n + h) / 2)) : ℕ), by omega⟩ :
        Fin (n + h - 1 + 1)) = i := by
      apply Fin.ext
      show n + h - 1 - (n + h - 1 - (i : ℕ)) = i
      omega
    rw [hi2] at e
    exact e
  funext i
  have hi := i.2
  show ((Bcyl h n).map (aeval ν)).mulVec Γ i = 0
  by_cases a1 : n + h - 1 - (i : ℕ) < (n + h) / 2
  · exact c1 i a1
  by_cases a2 : (i : ℕ) < (n + h) / 2
  · have e := flip_row h n ν p Γ hΓ (Fin.rev i)
    rw [Fin.rev_rev, c1 (Fin.rev i) (by rw [Fin.val_rev]; omega), mul_zero] at e
    exact e
  · have hrev : Fin.rev i = i := by
      apply Fin.ext
      rw [Fin.val_rev]
      omega
    have hodd : Odd (n + h) := by rw [Nat.odd_iff]; omega
    have hpm : p = -1 := by
      rw [hpS, piS, hodd.neg_one_pow]
      simp
    have e := flip_row h n ν p Γ hΓ i
    rw [hrev, hpm] at e
    apply h2
    linear_combination e

/-- Extension of a half vector to a `π`-symmetric vector. -/
theorem sym_ext (h n : ℕ) (p : A) (hp : p * p = 1) (hp1 : (n + h) % 2 = 0 → p = 1)
    (v : Fin ((n + h) / 2) → A) :
    ∃ Γ : Fin (n + h - 1) → A, (∀ j, Γ (Fin.rev j) = p * Γ j) ∧ ∀ j, Γ (up h n j) = v j := by
  let Γ : Fin (n + h - 1) → A := fun j =>
    if hj : n + h - 1 - 1 - (j : ℕ) < (n + h) / 2 then v ⟨n + h - 1 - 1 - j, hj⟩
    else p * v ⟨j, by have := j.2; omega⟩
  have g1 : ∀ (j : Fin (n + h - 1)) (hj : n + h - 1 - 1 - (j : ℕ) < (n + h) / 2),
      Γ j = v ⟨n + h - 1 - 1 - j, hj⟩ := fun j hj => dif_pos hj
  have g2 : ∀ (j : Fin (n + h - 1)) (hj : ¬ n + h - 1 - 1 - (j : ℕ) < (n + h) / 2),
      Γ j = p * v ⟨j, by have := j.2; omega⟩ := fun j hj => dif_neg hj
  refine ⟨Γ, fun j => ?_, fun j => ?_⟩
  · have hj := j.2
    have hr : ((Fin.rev j : Fin (n + h - 1)) : ℕ) = n + h - 1 - 1 - j := by
      rw [Fin.val_rev]; omega
    by_cases h1 : n + h - 1 - 1 - (j : ℕ) < (n + h) / 2
    · by_cases h2 : (j : ℕ) < (n + h) / 2
      · rw [g1 (Fin.rev j) (by rw [hr]; omega), g1 j h1, hp1 (by omega), one_mul]
        exact congrArg v (Fin.ext (by
          show n + h - 1 - 1 - ((Fin.rev j : Fin (n + h - 1)) : ℕ) = n + h - 1 - 1 - j
          rw [hr]; omega))
      · rw [g2 (Fin.rev j) (by rw [hr]; omega), g1 j h1]
        congr 1
        exact congrArg v (Fin.ext hr)
    · rw [g1 (Fin.rev j) (by rw [hr]; omega), g2 j h1, ← mul_assoc, hp, one_mul]
      exact congrArg v (Fin.ext (by
        show n + h - 1 - 1 - ((Fin.rev j : Fin (n + h - 1)) : ℕ) = j
        rw [hr]; omega))
  · have hj := j.2
    rw [g1 (up h n j) (by show n + h - 1 - 1 - (n + h - 1 - 1 - (j : ℕ)) < _; omega)]
    exact congrArg v (Fin.ext (by
      show n + h - 1 - 1 - (n + h - 1 - 1 - (j : ℕ)) = j
      omega))

theorem half_zero (h n : ℕ) (p : A) (hp : p * p = 1) (Γ : Fin (n + h - 1) → A)
    (hΓ : ∀ j, Γ (Fin.rev j) = p * Γ j) (h0 : ∀ j, Γ (up h n j) = 0) : Γ = 0 := by
  funext j
  have hj := j.2
  show Γ j = 0
  by_cases h1 : n + h - 1 - 1 - (j : ℕ) < (n + h) / 2
  · have e := h0 ⟨_, h1⟩
    rwa [show up h n ⟨_, h1⟩ = j from Fin.ext (by
      show n + h - 1 - 1 - (n + h - 1 - 1 - (j : ℕ)) = j
      omega)] at e
  · have hj2 : (j : ℕ) < (n + h) / 2 := by omega
    have e := h0 ⟨j, hj2⟩
    rw [show up h n ⟨j, hj2⟩ = Fin.rev j from Fin.ext (by
      rw [Fin.val_rev]
      show n + h - 1 - 1 - (j : ℕ) = _
      omega), hΓ] at e
    linear_combination p * e - Γ j * hp

/-! ### The rotation on eigenfunctions -/

theorem rot_eig (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (hε : ε * ε = 1)
    (φ : kerSub h n μ) (hT : Shift.T0 h n hh hn μ φ = ε • φ) :
    Shift.T0 h n hh hn μ (rotK h n hh μ φ) = ε • rotK h n hh μ φ := by
  have h1 := Shift.RTRT h n hh hn μ φ
  rw [hT, map_smul, map_smul, map_smul] at h1
  have h2 := congrArg (rotK h n hh μ) h1
  rw [map_smul, Shift.rotK_rotK] at h2
  calc Shift.T0 h n hh hn μ (rotK h n hh μ φ)
      = (ε * ε) • Shift.T0 h n hh hn μ (rotK h n hh μ φ) := by rw [hε, one_smul]
    _ = ε • (ε • Shift.T0 h n hh hn μ (rotK h n hh μ φ)) := (smul_smul _ _ _).symm
    _ = ε • rotK h n hh μ φ := by rw [h2]

theorem rot_of_sym (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (ε : A) (hε : ε * ε = 1) (p : A)
    (φ : kerSub h n μ) (hT : Shift.T0 h n hh hn μ φ = ε • φ)
    (hΓ : ∀ j, Shift.fmap h n hh hn μ ε φ (Fin.rev j) = p * Shift.fmap h n hh hn μ ε φ j) :
    rotK h n hh μ φ = (ε * p) • φ := by
  have h0 : rotK h n hh μ φ - (ε * p) • φ = 0 := by
    apply Shift.fmap_inj h n hh hn μ ε hε
    · rw [map_sub, map_smul, rot_eig h n hh hn μ ε hε φ hT, hT, smul_sub,
        smul_comm ε (ε * p) φ]
    · rw [map_sub, map_smul, fmap_rot h n hh hn μ ε hε φ hT]
      funext j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hΓ j]
      ring
  exact sub_eq_zero.1 h0

end Ring

theorem red_rho (μ₀ : ℂ) (k : ℕ) (ε : ℤ) (q : ℤ[X]) :
    red μ₀ k ((q.map (Int.castRingHom ℂ)).comp (C (ε : ℂ) * X))
      = aeval (((ε : ℤ) : Ak μ₀ k) * Xbar μ₀ k) q := by
  have : ((red μ₀ k).comp (compRingHom (C (ε : ℂ) * X))).comp (mapRingHom (Int.castRingHom ℂ)) =
      (aeval (((ε : ℤ) : Ak μ₀ k) * Xbar μ₀ k) : ℤ[X] →ₐ[ℤ] Ak μ₀ k).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp
    · simp [Xbar]
  exact RingHom.congr_fun this q

end XCyl

/-- The dimension of `ker (T - ε) ∩ ker (R - επ)` is the multiplicity of `χ(εX)` at `μ₀`. -/
theorem finrank_eig (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ₀ : ℂ) (k : ℕ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hk : (chiC h n ε).rootMultiplicity μ₀ ≤ k) :
    Module.finrank ℂ
      ↥(LinearMap.ker (TC h n μ₀ k hh hn - (ε : ℂ) • LinearMap.id) ⊓
        LinearMap.ker (rotC h n μ₀ k hh - ((ε * piS h n : ℤ) : ℂ) • LinearMap.id))
      = (chiC h n ε).rootMultiplicity μ₀ := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Ak μ₀ k, e = ((ε : ℤ) : Ak μ₀ k) := ⟨_, rfl⟩
  obtain ⟨p, hpdef⟩ : ∃ p : Ak μ₀ k, p = ((piS h n : ℤ) : Ak μ₀ k) := ⟨_, rfl⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hee : e * e = 1 := by rw [he, ← Int.cast_mul, hεε, Int.cast_one]
  have hpp : p * p = 1 := by rw [hpdef, ← Int.cast_mul, piS_sq, Int.cast_one]
  have hp1 : (n + h) % 2 = 0 → p = 1 := by
    intro hpar
    have hev : Even (n + h) := by rw [Nat.even_iff]; exact hpar
    rw [hpdef, piS, hev.neg_one_pow, Int.cast_one]
  have h2 : ∀ x : Ak μ₀ k, x + x = 0 → x = 0 := by
    intro x hx
    have h3 : (2 : ℂ) • x = 0 := by rw [two_smul]; exact hx
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  let ρ : ℤ[X] →+* ℂ[X] :=
    (compRingHom (C (ε : ℂ) * X)).comp (mapRingHom (Int.castRingHom ℂ))
  let M : Matrix (Fin ((n + h) / 2)) (Fin ((n + h) / 2)) ℂ[X] := (Fchi h n).map ρ
  have hdet : M.det = chiC h n ε := (RingHom.map_det ρ (Fchi h n)).symm
  have hM : M.det ≠ 0 := by
    rw [hdet]
    intro h0
    have h1 := congrArg (eval 0) h0
    rw [chiC, eval_comp, eval_mul, eval_X, mul_zero, eval_zero_map,
      XCyl.chi_eq_one h n hh hn] at h1
    simp at h1
  have hMred : M.map (red μ₀ k) = (Fchi h n).map (aeval (e * Xbar μ₀ k)) := by
    ext i j
    rw [he]
    exact XCyl.red_rho μ₀ k ε _
  let V : Submodule ℂ (kerSub h n (Xbar μ₀ k)) :=
    LinearMap.ker (TC h n μ₀ k hh hn - (ε : ℂ) • LinearMap.id) ⊓
      LinearMap.ker (rotC h n μ₀ k hh - ((ε * piS h n : ℤ) : ℂ) • LinearMap.id)
  have hV : ∀ φ : kerSub h n (Xbar μ₀ k), φ ∈ V ↔
      (Shift.T0 h n hh hn (Xbar μ₀ k) φ = e • φ ∧ rotK h n hh (Xbar μ₀ k) φ = (e * p) • φ) := by
    intro φ
    simp only [V, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
    rw [Int.cast_smul_eq_zsmul ℂ ε φ, Int.cast_smul_eq_zsmul ℂ (ε * piS h n) φ,
      ← Int.cast_smul_eq_zsmul (Ak μ₀ k) ε φ, ← Int.cast_smul_eq_zsmul (Ak μ₀ k) (ε * piS h n) φ,
      Int.cast_mul, ← he, ← hpdef]
    exact Iff.rfl
  let F : kerSub h n (Xbar μ₀ k) →ₗ[ℂ] (Fin ((n + h) / 2) → Ak μ₀ k) :=
    (LinearMap.funLeft ℂ (Ak μ₀ k) (XCyl.up h n)) ∘ₗ
      ((Shift.fmap h n hh hn (Xbar μ₀ k) e).restrictScalars ℂ)
  have hFa : ∀ φ j, F φ j = Shift.fmap h n hh hn (Xbar μ₀ k) e φ (XCyl.up h n j) :=
    fun _ _ => rfl
  have hsym : ∀ φ ∈ V, ∀ j, Shift.fmap h n hh hn (Xbar μ₀ k) e φ (Fin.rev j)
      = p * Shift.fmap h n hh hn (Xbar μ₀ k) e φ j := by
    intro φ hφ j
    obtain ⟨hT, hR⟩ := (hV φ).1 hφ
    have h1 := congrFun (fmap_rot h n hh hn (Xbar μ₀ k) e hee φ hT) j
    rw [hR, map_smul] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    linear_combination (-e) * h1 - (Shift.fmap h n hh hn (Xbar μ₀ k) e φ (Fin.rev j)
      - p * Shift.fmap h n hh hn (Xbar μ₀ k) e φ j) * hee
  have hker : ∀ φ ∈ V, F φ ∈ kerA M μ₀ k := by
    intro φ hφ
    rw [mem_kerA, hMred]
    obtain ⟨hT, hR⟩ := (hV φ).1 hφ
    have hB := Shift.mulVec_zero h n hh hn (Xbar μ₀ k) e hee φ hT
    funext i
    have e1 := XCyl.fold_row h n (e * Xbar μ₀ k) p hpp hpdef _ (hsym φ hφ) i
    rw [hB] at e1
    exact e1.symm
  let g : V →ₗ[ℂ] kerA M μ₀ k :=
    LinearMap.codRestrict _ (F ∘ₗ V.subtype) (fun x => hker x.1 x.2)
  have ginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 : F a.1 = 0 := congrArg Subtype.val ha
    obtain ⟨hT, hR⟩ := (hV a.1).1 a.2
    have h3 := XCyl.half_zero h n p hpp _ (hsym a.1 a.2) (fun j => congrFun h1 j)
    exact Subtype.ext (Shift.fmap_inj h n hh hn (Xbar μ₀ k) e hee a.1 hT h3)
  have gsurj : Function.Surjective g := by
    rintro ⟨v, hv⟩
    rw [mem_kerA, hMred] at hv
    obtain ⟨Γ, hΓ, hup⟩ := XCyl.sym_ext h n p hpp hp1 v
    have hvΓ : (fun j => Γ (XCyl.up h n j)) = v := funext hup
    have hB := XCyl.B_zero h n (by omega) (e * Xbar μ₀ k) p hpp hpdef h2 Γ hΓ (by rw [hvΓ]; exact hv)
    obtain ⟨φ, hT, hf⟩ := cyl_exists h n hh hn (Xbar μ₀ k) e hee Γ hB
    have hR := XCyl.rot_of_sym h n hh hn (Xbar μ₀ k) e hee p φ hT (by rw [hf]; exact hΓ)
    refine ⟨⟨φ, (hV φ).2 ⟨hT, hR⟩⟩, Subtype.ext ?_⟩
    show F φ = v
    funext j
    rw [hFa, hf, hup]
  have hfin : Module.finrank ℂ V = Module.finrank ℂ (kerA M μ₀ k) :=
    (LinearEquiv.ofBijective g ⟨ginj, gsurj⟩).finrank_eq
  refine hfin.trans ?_
  rw [finrank_kerA_eq M hM μ₀ k (by rw [hdet]; exact hk), hdet]

end QPillow
