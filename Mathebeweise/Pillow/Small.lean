/-
Module S: the cosine product equals the recurrence sequence A112835.
-/
import Mathebeweise.Pillow.Common

namespace Pillow

open Polynomial in
/-- The sequence `s 0 = a`, `s 1 = b`, `s (k+2) = x * s (k+1) - s k`. -/
def sq {R : Type*} [CommRing R] (a b x : R) : ℕ → R
  | 0 => a
  | 1 => b
  | k + 2 => x * sq a b x (k + 1) - sq a b x k

theorem sq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a b x : R) :
    ∀ k, f (sq a b x k) = sq (f a) (f b) (f x) k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [sq, map_sub, map_mul, sq_map f a b x (k + 1), sq_map f a b x k]

theorem sq_scale {R : Type*} [CommRing R] (a b x c : R) :
    ∀ k, sq a b x k * c = sq (a * c) (b * c) x k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [sq, ← sq_scale a b x c (k + 1), ← sq_scale a b x c k]; ring

theorem sq_sin (α θ : ℝ) :
    ∀ k : ℕ, sq (Real.sin α) (Real.sin (α + θ)) (2 * Real.cos θ) k = Real.sin (α + k * θ)
  | 0 => by simp [sq]
  | 1 => by simp [sq]
  | k + 2 => by
    rw [sq, sq_sin α θ (k + 1), sq_sin α θ k]
    push_cast
    rw [show α + ((k : ℝ) + 2) * θ = (α + ((k : ℝ) + 1) * θ) + θ by ring,
      show α + (k : ℝ) * θ = (α + ((k : ℝ) + 1) * θ) - θ by ring,
      Real.sin_add (α + ((k : ℝ) + 1) * θ) θ, Real.sin_sub (α + ((k : ℝ) + 1) * θ) θ]
    ring

open Polynomial in
theorem sq_monic (δ : ℝ) :
    ∀ k, (sq (1 : ℝ[X]) (X + C δ) X k).Monic ∧ (sq (1 : ℝ[X]) (X + C δ) X k).natDegree = k
  | 0 => by simp [sq]
  | 1 => by
    refine ⟨monic_X_add_C δ, natDegree_X_add_C δ⟩
  | k + 2 => by
    obtain ⟨hm1, hd1⟩ := sq_monic δ (k + 1)
    obtain ⟨_, hd0⟩ := sq_monic δ k
    have hmX : (X * sq (1 : ℝ[X]) (X + C δ) X (k + 1)).Monic := monic_X.mul hm1
    have hdX : (X * sq (1 : ℝ[X]) (X + C δ) X (k + 1)).natDegree = k + 2 := by
      rw [natDegree_X_mul hm1.ne_zero, hd1]
    have hlt : (sq (1 : ℝ[X]) (X + C δ) X k).degree
        < (X * sq (1 : ℝ[X]) (X + C δ) X (k + 1)).degree := by
      apply degree_lt_degree
      rw [hdX, hd0]; omega
    refine ⟨?_, ?_⟩
    · show (X * sq (1 : ℝ[X]) (X + C δ) X (k + 1) - sq (1 : ℝ[X]) (X + C δ) X k).Monic
      exact hmX.sub_of_left hlt
    · show (X * sq (1 : ℝ[X]) (X + C δ) X (k + 1) - sq (1 : ℝ[X]) (X + C δ) X k).natDegree = _
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hdX, hd0]; omega), hdX]

open Polynomial in
theorem eval_mul_sin (δ α θ : ℝ) (h : (2 * Real.cos θ + δ) * Real.sin α = Real.sin (α + θ))
    (k : ℕ) :
    eval (2 * Real.cos θ) (sq (1 : ℝ[X]) (X + C δ) X k) * Real.sin α = Real.sin (α + k * θ) := by
  have := sq_map (evalRingHom (2 * Real.cos θ)) 1 (X + C δ) X k
  simp only [coe_evalRingHom, eval_one, eval_add, eval_X, eval_C] at this
  rw [this, sq_scale, one_mul, h, sq_sin]

open Polynomial in
theorem eq_prod_of_roots (k : ℕ) (x : ℕ → ℝ) (hinj : Set.InjOn x (Finset.Icc 1 k))
    (p : ℝ[X]) (hm : p.Monic) (hd : p.natDegree = k)
    (hr : ∀ d ∈ Finset.Icc 1 k, p.eval (x d) = 0) :
    p = ∏ d ∈ Finset.Icc 1 k, (X - C (x d)) := by
  have hdvd : ∏ d ∈ Finset.Icc 1 k, (X - C (x d)) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi j hj hij
      apply isCoprime_X_sub_C_of_isUnit_sub
      rw [isUnit_iff_ne_zero, sub_ne_zero]
      exact fun h => hij (hinj hi hj h)
    · intro d hd
      exact dvd_iff_isRoot.mpr (hr d hd)
  have hmq : (∏ d ∈ Finset.Icc 1 k, (X - C (x d))).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  refine eq_of_monic_of_dvd_of_natDegree_le hmq hm hdvd ?_
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp [hd]

theorem nsq_rec (a b : ℂ) (k : ℕ) :
    Complex.normSq (sq a b (-1 - Complex.I) (k + 4))
      = 2 * Complex.normSq (sq a b (-1 - Complex.I) (k + 3))
        + 2 * Complex.normSq (sq a b (-1 - Complex.I) (k + 2))
        + 2 * Complex.normSq (sq a b (-1 - Complex.I) (k + 1))
        - Complex.normSq (sq a b (-1 - Complex.I) k) := by
  have key : ∀ c0 c1 : ℂ,
      Complex.normSq ((-1 - Complex.I) * ((-1 - Complex.I) * ((-1 - Complex.I) * c1 - c0) - c1)
          - ((-1 - Complex.I) * c1 - c0))
        = 2 * Complex.normSq ((-1 - Complex.I) * ((-1 - Complex.I) * c1 - c0) - c1)
          + 2 * Complex.normSq ((-1 - Complex.I) * c1 - c0)
          + 2 * Complex.normSq c1 - Complex.normSq c0 := by
    intro c0 c1
    simp [Complex.normSq_apply]
    ring
  exact key (sq a b (-1 - Complex.I) k) (sq a b (-1 - Complex.I) (k + 1))

theorem small_of_rec (u : ℕ → ℝ) (e : ℕ)
    (hrec : ∀ k, u (k + 4) = 2 * u (k + 3) + 2 * u (k + 2) + 2 * u (k + 1) - u k)
    (h0 : u 0 = small e) (h1 : u 1 = small (e + 2)) (h2 : u 2 = small (e + 4))
    (h3 : u 3 = small (e + 6)) : ∀ j, u j = small (2 * j + e)
  | 0 => by simpa using h0
  | 1 => by rw [h1, show 2 * 1 + e = e + 2 by omega]
  | 2 => by rw [h2, show 2 * 2 + e = e + 4 by omega]
  | 3 => by rw [h3, show 2 * 3 + e = e + 6 by omega]
  | j + 4 => by
    rw [hrec, small_of_rec u e hrec h0 h1 h2 h3 j, small_of_rec u e hrec h0 h1 h2 h3 (j + 1),
      small_of_rec u e hrec h0 h1 h2 h3 (j + 2), small_of_rec u e hrec h0 h1 h2 h3 (j + 3),
      show 2 * (j + 4) + e = (2 * j + e) + 8 by omega,
      show 2 * (j + 3) + e = (2 * j + e) + 6 by omega,
      show 2 * (j + 2) + e = (2 * j + e) + 4 by omega,
      show 2 * (j + 1) + e = (2 * j + e) + 2 by omega]
    have : small ((2 * j + e) + 8) = 2 * small ((2 * j + e) + 6) + 2 * small ((2 * j + e) + 4)
        + 2 * small ((2 * j + e) + 2) - small (2 * j + e) := by rw [small]
    rw [this]; push_cast; ring

open Polynomial in
theorem main_aux (k : ℕ) (M δ : ℝ) (hM : 2 * (k : ℝ) < M)
    (hroot : ∀ d ∈ Finset.Icc 1 k,
      eval (2 * Real.cos (2 * Real.pi * d / M)) (sq (1 : ℝ[X]) (X + C δ) X k) = 0) :
    ∏ d ∈ Finset.Icc 1 k, (1 + (1 + 2 * Real.cos (2 * Real.pi * d / M)) ^ 2)
      = Complex.normSq (sq (1 : ℂ) ((-1 - Complex.I) + (δ : ℂ)) (-1 - Complex.I) k) := by
  have hMpos : 0 < M := lt_of_le_of_lt (by positivity) hM
  have hinj : Set.InjOn (fun d : ℕ => 2 * Real.cos (2 * Real.pi * d / M)) (Finset.Icc 1 k) := by
    intro d hd e he hde
    simp only [Finset.coe_Icc, Set.mem_Icc] at hd he
    have hdk : (d : ℝ) ≤ k := by exact_mod_cast hd.2
    have hek : (e : ℝ) ≤ k := by exact_mod_cast he.2
    have mem : ∀ t : ℝ, 0 ≤ t → t ≤ k → 2 * Real.pi * t / M ∈ Set.Icc 0 Real.pi := by
      intro t ht0 htk
      constructor
      · have := Real.pi_pos; positivity
      · rw [div_le_iff₀ hMpos]; nlinarith [Real.pi_pos]
    have h := Real.injOn_cos (mem d (by positivity) hdk) (mem e (by positivity) hek)
      (by simpa using hde)
    have hpi := Real.pi_pos
    field_simp at h
    exact_mod_cast h
  obtain ⟨hm, hd⟩ := sq_monic δ k
  have hfac := eq_prod_of_roots k _ hinj _ hm hd hroot
  have hev : ∀ z : ℂ, sq (1 : ℂ) (z + (δ : ℂ)) z k
      = ∏ d ∈ Finset.Icc 1 k, (z - ((2 * Real.cos (2 * Real.pi * d / M) : ℝ) : ℂ)) := by
    intro z
    have h1 := sq_map (eval₂RingHom Complex.ofRealHom z) 1 (X + C δ) X k
    rw [hfac] at h1
    simp only [coe_eval₂RingHom, eval₂_one, eval₂_add, eval₂_X, eval₂_C, eval₂_finsetProd,
      eval₂_sub,Complex.ofRealHom_eq_coe] at h1
    exact h1.symm
  have hconj : (starRingEnd ℂ) (sq (1 : ℂ) ((-1 - Complex.I) + (δ : ℂ)) (-1 - Complex.I) k)
      = sq (1 : ℂ) ((-1 + Complex.I) + (δ : ℂ)) (-1 + Complex.I) k := by
    rw [sq_map]
    congr 1 <;> simp
  apply Complex.ofReal_injective
  rw [← Complex.mul_conj, hconj, hev, hev, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun d _ => ?_
  generalize Real.cos (2 * Real.pi * ↑d / M) = c
  push_cast
  linear_combination Complex.I_sq

theorem small_eq_prod (n : ℕ) :
    ∏ d ∈ Finset.Icc 1 ((n + 2) / 2),
        (1 + (1 + 2 * Real.cos (2 * Real.pi * d / (n + 3))) ^ 2) = (small n : ℝ) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · -- `N = 2 j + 3` odd, `k = j + 1`
    rw [show (2 * j + 2) / 2 = j + 1 by omega]
    rw [main_aux (j + 1) (((2 * j : ℕ) : ℝ) + 3) 1 (by push_cast; linarith)]
    · have h := small_of_rec
        (fun i => Complex.normSq (sq (1 : ℂ) ((-1 - Complex.I) + ((1 : ℝ) : ℂ))
          (-1 - Complex.I) (i + 1))) 0
        (fun i => nsq_rec _ _ (i + 1))
        (by simp [sq, small, Complex.normSq_apply])
        (by simp [sq, small, Complex.normSq_apply]; norm_num)
        (by simp [sq, small, Complex.normSq_apply]; norm_num)
        (by simp [sq, small, Complex.normSq_apply]; norm_num) j
      simpa using h
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
      have hd2 : (d : ℝ) ≤ j + 1 := by exact_mod_cast hd.2
      have hj : (0 : ℝ) ≤ j := by positivity
      have hpi := Real.pi_pos
      set θ : ℝ := 2 * Real.pi * d / (((2 * j : ℕ) : ℝ) + 3) with hθ
      have key := eval_mul_sin 1 (θ / 2) θ (by
        have := Real.sin_add (θ / 2) (2 * (θ / 2))
        rw [Real.sin_two_mul, Real.cos_two_mul] at this
        rw [show θ / 2 + θ = θ / 2 + 2 * (θ / 2) by ring, this,
          show θ = 2 * (θ / 2) by ring, Real.cos_two_mul]
        ring_nf) (j + 1)
      have harg : θ / 2 + ((j + 1 : ℕ) : ℝ) * θ = d * Real.pi := by
        rw [hθ]; push_cast; field_simp; ring
      rw [harg, Real.sin_nat_mul_pi] at key
      have hpos : 0 < Real.sin (θ / 2) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · rw [hθ]; push_cast; positivity
        · rw [hθ]; push_cast
          rw [div_div, div_lt_iff₀ (by positivity)]; nlinarith
      exact (mul_eq_zero.mp key).resolve_right hpos.ne'
  · -- `N = 2 j + 4` even, `k = j + 1`
    rw [show (2 * j + 1 + 2) / 2 = j + 1 by omega]
    rw [main_aux (j + 1) (((2 * j + 1 : ℕ) : ℝ) + 3) 0 (by push_cast; linarith)]
    · have h := small_of_rec
        (fun i => Complex.normSq (sq (1 : ℂ) ((-1 - Complex.I) + ((0 : ℝ) : ℂ))
          (-1 - Complex.I) (i + 1))) 1
        (fun i => nsq_rec _ _ (i + 1))
        (by simp [sq, small, Complex.normSq_apply]; norm_num)
        (by simp [sq, small, Complex.normSq_apply]; norm_num)
        (by simp [sq, small, Complex.normSq_apply]; norm_num)
        (by simp [sq, small, Complex.normSq_apply]; norm_num) j
      simpa using h
    · intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
      have hd2 : (d : ℝ) ≤ j + 1 := by exact_mod_cast hd.2
      have hj : (0 : ℝ) ≤ j := by positivity
      have hpi := Real.pi_pos
      set θ : ℝ := 2 * Real.pi * d / (((2 * j + 1 : ℕ) : ℝ) + 3) with hθ
      have key := eval_mul_sin 0 θ θ (by
        rw [Real.sin_add]; ring) (j + 1)
      have harg : θ + ((j + 1 : ℕ) : ℝ) * θ = d * Real.pi := by
        rw [hθ]; push_cast; field_simp; ring
      rw [harg, Real.sin_nat_mul_pi] at key
      have hpos : 0 < Real.sin θ := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · rw [hθ]; push_cast; positivity
        · rw [hθ]; push_cast
          rw [div_lt_iff₀ (by positivity)]; nlinarith
      exact (mul_eq_zero.mp key).resolve_right hpos.ne'

end Pillow
