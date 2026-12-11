/-
Module D0: at `X = 0` (only horizontal dominoes) the determinants are `±1`.
-/
import Mathebeweise.QPillow.Common2

open Polynomial

namespace QPillow

/-- The left neighbour of an upper P-cell is an upper Q-cell. -/
theorem left_mem_Qup (h n : ℕ) (hh : 1 ≤ h) (x y : ℤ) (hc : (x, y) ∈ Pup h n) :
    (x - 1, y) ∈ Qup h n := by
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have e2 : (2 * (h : ℤ) - 1) * y = 2 * ((h : ℤ) * y) - y := by ring
  have f1 : 1 ≤ y → (h : ℤ) + (y - 1) ≤ (h : ℤ) * y := by
    intro hy
    nlinarith [mul_nonneg (sub_nonneg.2 hh') (sub_nonneg.2 hy)]
  simp only [mem_Pup, mem_Qup, mem_region_iff h n hh, lvl, mm, abs_le, e2] at hc ⊢
  generalize (h : ℤ) * y = t at f1 hc ⊢
  omega

/-- The matrix of horizontal adjacency between upper Q-cells and upper P-cells has trivial
kernel over every commutative ring. -/
theorem horiz_ker_zero {K : Type*} [CommRing K] (h n : ℕ) (hh : 1 ≤ h) (m : ℕ)
    (q p : Fin m → Cell) (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (v : Fin m → K)
    (hv : ∀ i, ∑ j, ((if p j = ((q i).1 + 1, (q i).2) then (1 : K) else 0) +
      (if p j = ((q i).1 - 1, (q i).2) then (1 : K) else 0)) * v j = 0) : v = 0 := by
  classical
  let φ : Cell → K := fun c => ∑ j, if p j = c then v j else 0
  have hφp : ∀ j, φ (p j) = v j := by
    intro j
    simp [φ, hp.1.eq_iff]
  have hφ0 : ∀ c, c ∉ Pup h n → φ c = 0 := by
    intro c hc
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with e
    · exact absurd ((hp.2 c).2 ⟨j, e⟩) hc
    · rfl
  have heq : ∀ a ∈ Qup h n, φ (a.1 + 1, a.2) + φ (a.1 - 1, a.2) = 0 := by
    intro a ha
    obtain ⟨i, rfl⟩ := (hq.2 a).1 ha
    simp only [φ]
    rw [← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hv i)
    split_ifs <;> ring
  have key : ∀ k : ℕ, ∀ x y : ℤ, (x, y) ∈ Pup h n → x + n < k → φ (x, y) = 0 := by
    intro k
    induction k with
    | zero =>
      intro x y hc hk
      have hr := ((mem_Pup h n _).1 hc).1.1
      simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hr
      push_cast at hk
      omega
    | succ k ih =>
      intro x y hc hk
      have e := heq _ (left_mem_Qup h n hh x y hc)
      simp only [sub_add_cancel] at e
      have z : φ (x - 1 - 1, y) = 0 := by
        by_cases hm : (x - 1 - 1, y) ∈ Pup h n
        · exact ih _ _ hm (by push_cast at hk; omega)
        · exact hφ0 _ hm
      rw [z, add_zero] at e
      exact e
  funext j
  rw [← hφp j]
  have hm : p j ∈ Pup h n := (hp.2 (p j)).2 ⟨j, rfl⟩
  exact key (((p j).1 + n).toNat + 1) (p j).1 (p j).2 hm (by push_cast; omega)

theorem wt0_eval_zero (a b : Cell) :
    (wt0 a b).eval 0 = if b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) then 1 else 0 := by
  unfold wt0
  split_ifs <;> simp

theorem wt0_rot_eval_zero (a b : Cell) (ha : 1 ≤ a.2) (hb : 1 ≤ b.2) :
    (wt0 a (rot b)).eval 0 = 0 := by
  rw [wt0_eval_zero]
  split_ifs with e
  · exfalso
    rcases e with e | e <;>
    · have := congrArg Prod.snd e
      simp only [rot] at this
      omega
  · rfl

theorem wt0_eval_zero_split (a b : Cell) :
    (wt0 a b).eval 0 = (if b = (a.1 + 1, a.2) then 1 else 0) +
      (if b = (a.1 - 1, a.2) then 1 else 0) := by
  rw [wt0_eval_zero]
  by_cases h1 : b = (a.1 + 1, a.2)
  · have h2 : ¬ b = (a.1 - 1, a.2) := by
      intro e
      have := congrArg Prod.fst (h1.symm.trans e)
      simp only at this
      omega
    simp [h1]
    omega
  · simp [h1]

/-- Common core: a weight which at `X = 0` is the horizontal adjacency on the upper half. -/
theorem det_eval_zero_core (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) (W : Cell → Cell → ℤ[X])
    (hW : ∀ a b : Cell, 1 ≤ a.2 → 1 ≤ b.2 → (W a b).eval 0 =
      (if b = (a.1 + 1, a.2) then 1 else 0) + (if b = (a.1 - 1, a.2) then 1 else 0)) :
    IsUnit ((Matrix.det (Matrix.of fun i j => W (q i) (p j))).eval 0) := by
  classical
  let M : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j =>
    (if p j = ((q i).1 + 1, (q i).2) then 1 else 0) +
      (if p j = ((q i).1 - 1, (q i).2) then 1 else 0)
  have hq2 : ∀ i, 1 ≤ (q i).2 := fun i => ((mem_Qup h n _).1 ((hq.2 (q i)).2 ⟨i, rfl⟩)).2
  have hp2 : ∀ j, 1 ≤ (p j).2 := fun j => ((mem_Pup h n _).1 ((hp.2 (p j)).2 ⟨j, rfl⟩)).2
  have hdet : (Matrix.det (Matrix.of fun i j => W (q i) (p j))).eval 0 = M.det := by
    rw [← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, coe_evalRingHom, M]
    exact hW _ _ (hq2 i) (hp2 j)
  rw [hdet, Int.isUnit_iff_natAbs_eq]
  by_contra hne
  obtain ⟨r, hr, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact r.Prime := ⟨hr⟩
  have h0 : ((M.det : ℤ) : ZMod r) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.2 hdvd
  have h1 : (M.map (Int.castRingHom (ZMod r))).det = 0 := by
    have := (RingHom.map_det (Int.castRingHom (ZMod r)) M).symm
    rw [RingHom.mapMatrix_apply] at this
    rw [this]
    simpa using h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  apply hv0
  refine horiz_ker_zero h n hh m q p hq hp v fun i => ?_
  have := congrFun hv i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
  simp only [M, Matrix.of_apply]
  congr 1
  split_ifs <;> norm_num

theorem detP_eval_zero (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) :
    IsUnit ((Matrix.det (Matrix.of fun i j => wtP (q i) (p j))).eval 0) := by
  refine det_eval_zero_core h n hh m q p hq hp wtP fun a b ha hb => ?_
  rw [wtP, eval_add, wt0_rot_eval_zero a b ha hb, add_zero, wt0_eval_zero_split]

theorem detM_eval_zero (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q p : Fin m → Cell)
    (hq : Enum (Qup h n) q) (hp : Enum (Pup h n) p) :
    IsUnit ((Matrix.det (Matrix.of fun i j => wtM (q i) (p j))).eval 0) := by
  refine det_eval_zero_core h n hh m q p hq hp wtM fun a b ha hb => ?_
  rw [wtM, eval_sub, wt0_rot_eval_zero a b ha hb, sub_zero, wt0_eval_zero_split]

end QPillow
