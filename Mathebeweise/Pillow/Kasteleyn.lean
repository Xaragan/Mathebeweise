/-
Module Kb2: Kasteleyn's theorem for the pillow.
-/
import Mathebeweise.Pillow.DetPerm
import Mathebeweise.Pillow.TilingPerm

open Polynomial

namespace Pillow

/-! ### Membership -/

theorem mem_region_iff (n : ℕ) (c : Cell) :
    c ∈ region n ↔ (-(n : ℤ) ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ n) ∧
      (-((n : ℤ) + 1) ≤ c.1 - 3 * c.2 + 2 ∧ c.1 - 3 * c.2 + 2 ≤ n + 1) := by
  unfold region
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, abs_le, abs_le]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; refine ⟨?_, h⟩; omega

theorem mem_P (n : ℕ) (c : Cell) :
    c ∈ Pcells n ↔ ((-(n : ℤ) ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ n) ∧
      (-((n : ℤ) + 1) ≤ c.1 - 3 * c.2 + 2 ∧ c.1 - 3 * c.2 + 2 ≤ n + 1)) ∧
      (c.1 + c.2 - n) % 2 = 0 := by
  rw [Pcells, Finset.mem_filter, mem_region_iff]
  simp only [lvl]

theorem mem_Q (n : ℕ) (c : Cell) :
    c ∈ Qcells n ↔ ((-(n : ℤ) ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ n) ∧
      (-((n : ℤ) + 1) ≤ c.1 - 3 * c.2 + 2 ∧ c.1 - 3 * c.2 + 2 ≤ n + 1)) ∧
      (c.1 + c.2 - n) % 2 = 1 := by
  rw [Qcells, Finset.mem_filter, mem_region_iff]
  simp only [lvl]

/-! ### Step 1: equally many cells of both colours -/

theorem card_P_eq_Q (n : ℕ) : (Pcells n).card = (Qcells n).card := by
  refine Finset.card_nbij' (fun c => if 1 ≤ c.2 then (c.1 - 1, c.2) else (c.1 + 1, c.2))
    (fun c => if 1 ≤ c.2 then (c.1 + 1, c.2) else (c.1 - 1, c.2)) ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hc
    simp only [Finset.mem_coe, mem_P, mem_Q] at hc ⊢
    split_ifs <;> simp only [] <;> omega
  · rintro ⟨x, y⟩ hc
    simp only [Finset.mem_coe, mem_P, mem_Q] at hc ⊢
    split_ifs <;> simp only [] <;> omega
  · rintro ⟨x, y⟩ _
    simp only
    split_ifs <;> simp
  · rintro ⟨x, y⟩ _
    simp only
    split_ifs <;> simp

/-! ### Step 2: sorted enumerations -/

def invQ (k : ℤ ×ₗ ℤ) : Cell :=
  ((ofLex k).1 - ((ofLex k).1 + 2 + (ofLex k).2) / 4, ((ofLex k).1 + 2 + (ofLex k).2) / 4)

def invP (k : ℤ ×ₗ ℤ) : Cell :=
  ((ofLex k).1 - ((ofLex k).1 + 2 - (ofLex k).2) / 4, ((ofLex k).1 + 2 - (ofLex k).2) / 4)

theorem invQ_keyQ (c : Cell) : invQ (keyQ c) = c := by
  rcases c with ⟨x, y⟩
  simp only [invQ, keyQ, lvl, mm, ofLex_toLex]
  ext <;> simp only [] <;> omega

theorem invP_keyP (c : Cell) : invP (keyP c) = c := by
  rcases c with ⟨x, y⟩
  simp only [invP, keyP, lvl, mm, ofLex_toLex]
  ext <;> simp only [] <;> omega

theorem exists_sorted (S : Finset Cell) (key : Cell → ℤ ×ₗ ℤ) (inv : ℤ ×ₗ ℤ → Cell)
    (hinv : ∀ c, inv (key c) = c) (m : ℕ) (hm : S.card = m) :
    ∃ f : Fin m → Cell, StrictMono (key ∘ f) ∧ ∀ x, x ∈ S ↔ ∃ i, f i = x := by
  have hinj : Function.Injective key := Function.LeftInverse.injective hinv
  have hc : (S.image key).card = m := by rw [Finset.card_image_of_injective _ hinj, hm]
  obtain ⟨e, hmem, hrange⟩ : ∃ e : Fin m ↪o ℤ ×ₗ ℤ,
      (∀ i, e i ∈ S.image key) ∧ Set.range e = ↑(S.image key) :=
    ⟨_, Finset.orderEmbOfFin_mem _ hc, Finset.range_orderEmbOfFin _ hc⟩
  have hkey : ∀ i, key (inv (e i)) = e i := by
    intro i
    obtain ⟨c, _, hc'⟩ := Finset.mem_image.1 (hmem i)
    rw [← hc', hinv]
  refine ⟨fun i => inv (e i), ?_, ?_⟩
  · intro i j hij
    simp only [Function.comp, hkey]
    exact e.strictMono hij
  · intro x
    constructor
    · intro hx
      have : key x ∈ Set.range e := by
        rw [hrange]; exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by simp only [hi, hinv]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨c, hcS, hc'⟩ := Finset.mem_image.1 (hmem i)
      show inv (e i) ∈ S
      rw [← hc', hinv]; exact hcS

/-! ### Step 4: the local sign lemma -/

/-- Largest `y` in level `s`. -/
def ymax (n : ℕ) (s : ℤ) : ℤ := (s + n + 3) / 4
/-- Smallest `y` in level `s`. -/
def ymin (n : ℕ) (s : ℤ) : ℤ := (s + 4 - n) / 4

def yext (n : ℕ) (s : ℤ) : ℤ := if (s - n) % 2 = 0 then ymax n s else ymin n s

/-- Exponent of the level sign `g`. -/
def Eg (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => Eg n k + yext n (k + 1 - n)

noncomputable def gam (n : ℕ) (c : Cell) : ℂ :=
  (-1) ^ (Eg n (lvl c + n).toNat) * (-Complex.I) ^ c.2

theorem gam_ne_zero (n : ℕ) (c : Cell) : gam n c ≠ 0 := by
  unfold gam
  refine mul_ne_zero (zpow_ne_zero _ (by norm_num)) (zpow_ne_zero _ ?_)
  simp [Complex.I_ne_zero]

theorem rhoP_eq (n m : ℕ) (p : Fin m → Cell) (hp : Function.Injective p)
    (hpr : ∀ x, x ∈ Pcells n ↔ ∃ j, p j = x) (c : Cell) (hc : c ∈ Pcells n) :
    (rhoP p c : ℤ) = ymax n (lvl c) - c.2 := by
  rcases c with ⟨x, y⟩
  rw [mem_P] at hc
  simp only [] at hc
  have h : rhoP p (x, y) = (Finset.Ioc y (ymax n (lvl (x, y)))).card := by
    unfold rhoP
    refine Finset.card_bij (fun j _ => (p j).2) ?_ ?_ ?_
    · intro j hj
      have hj' := (hpr (p j)).2 ⟨j, rfl⟩
      rw [Finset.mem_filter] at hj
      rw [mem_P] at hj'
      rw [Finset.mem_Ioc]
      simp only [ymax, lvl, mm] at *
      omega
    · intro j1 h1 j2 h2 h
      rw [Finset.mem_filter] at h1 h2
      apply hp
      simp only [lvl] at h1 h2
      ext
      · omega
      · exact h
    · intro y' hy
      rw [Finset.mem_Ioc] at hy
      obtain ⟨j, hj⟩ := (hpr (x + y - y', y')).1 (by
        rw [mem_P]; simp only [ymax, lvl] at *; omega)
      refine ⟨j, ?_, by rw [hj]⟩
      rw [Finset.mem_filter, hj]
      simp only [lvl, mm, Finset.mem_univ, true_and]
      omega
  rw [h, Int.card_Ioc]
  simp only [ymax, lvl] at *
  omega

theorem rhoQ_eq (n m : ℕ) (q : Fin m → Cell) (hq : Function.Injective q)
    (hqr : ∀ x, x ∈ Qcells n ↔ ∃ i, q i = x) (c : Cell) (hc : c ∈ Qcells n) :
    (rhoQ q c : ℤ) = c.2 - ymin n (lvl c) := by
  rcases c with ⟨x, y⟩
  rw [mem_Q] at hc
  simp only [] at hc
  have h : rhoQ q (x, y) = (Finset.Ico (ymin n (lvl (x, y))) y).card := by
    unfold rhoQ
    refine Finset.card_bij (fun j _ => (q j).2) ?_ ?_ ?_
    · intro j hj
      have hj' := (hqr (q j)).2 ⟨j, rfl⟩
      rw [Finset.mem_filter] at hj
      rw [mem_Q] at hj'
      rw [Finset.mem_Ico]
      simp only [ymin, lvl, mm] at *
      omega
    · intro j1 h1 j2 h2 h
      rw [Finset.mem_filter] at h1 h2
      apply hq
      simp only [lvl] at h1 h2
      ext
      · omega
      · exact h
    · intro y' hy
      rw [Finset.mem_Ico] at hy
      obtain ⟨j, hj⟩ := (hqr (x + y - y', y')).1 (by
        rw [mem_Q]; simp only [ymin, lvl] at *; omega)
      refine ⟨j, ?_, by rw [hj]⟩
      rw [Finset.mem_filter, hj]
      simp only [lvl, mm, Finset.mem_univ, true_and]
      omega
  rw [h, Int.card_Ico]
  simp only [ymin, lvl] at *
  omega

theorem negone_zpow_congr (a b : ℤ) (h : (a - b) % 2 = 0) : (-1 : ℂ) ^ a = (-1) ^ b := by
  obtain ⟨k, hk⟩ : ∃ k, a = b + 2 * k := ⟨(a - b) / 2, by omega⟩
  rw [hk, zpow_add₀ (by norm_num), zpow_mul]
  norm_num

theorem negI_zpow_double (y : ℤ) : (-Complex.I) ^ (y + y) = (-1 : ℂ) ^ y := by
  rw [zpow_add₀ (by simp [Complex.I_ne_zero]), ← mul_zpow]
  congr 1
  simp

/-- Product of `gam` over two cells in consecutive levels `s - 1`, `s`. -/
theorem gam_mul (n : ℕ) (a b : Cell) (s : ℤ) (hs : -(n : ℤ) < s)
    (ha : lvl a = s) (hb : lvl b = s - 1) :
    gam n a * gam n b = (-1) ^ (yext n s) * (-Complex.I) ^ (a.2 + b.2) := by
  unfold gam
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = s - 1 + n := ⟨(s - 1 + n).toNat, by omega⟩
  have h1 : (lvl a + n).toNat = k + 1 := by omega
  have h2 : (lvl b + n).toNat = k := by omega
  have h3 : ((k : ℤ) + 1 - n) = s := by omega
  rw [h1, h2, Eg, h3, zpow_add₀ (by norm_num), zpow_add₀ (by simp [Complex.I_ne_zero])]
  have h4 : ((-1 : ℂ) ^ Eg n k) * ((-1 : ℂ) ^ Eg n k) = 1 := by
    rw [← mul_zpow]; norm_num
  linear_combination ((-1 : ℂ) ^ yext n s * (-Complex.I) ^ a.2 * (-Complex.I) ^ b.2) * h4

theorem local_sign (n : ℕ) (a b : Cell) (ha : a ∈ Qcells n) (hb : b ∈ Pcells n) (rQ rP : ℕ)
    (hQ : (rQ : ℤ) = a.2 - ymin n (lvl a)) (hP : (rP : ℤ) = ymax n (lvl b) - b.2) :
    (-1 : ℂ[X]) ^ (if lvl b < lvl a then rQ else rP) * wt a b
      = C (gam n a * gam n b) * (wt0 a b).map (Int.castRingHom ℂ) := by
  rcases a with ⟨x, y⟩
  have ha' := (mem_Q n _).1 ha
  simp only [] at ha' hQ
  have hI : (-Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
  unfold wt wt0
  simp only []
  by_cases h1 : b = (x + 1, y)
  · subst h1
    have hb' := (mem_P n _).1 hb
    simp only [] at hb' hP
    have hl : ¬ (lvl (x + 1, y) < lvl (x, y)) := by simp only [lvl]; omega
    have hg := gam_mul n (x + 1, y) (x, y) (x + 1 + y) (by omega) rfl (by simp only [lvl]; omega)
    simp only [] at hg
    have hy : yext n (x + 1 + y) = ymax n (x + 1 + y) := by unfold yext; rw [if_pos (by omega)]
    rw [if_neg hl, if_pos (Or.inl rfl), if_pos (Or.inl rfl), mul_comm (gam n (x, y)), hg, hy,
      negI_zpow_double, ← zpow_add₀ (by norm_num),
      negone_zpow_congr _ (rP : ℤ) (by simp only [lvl] at hP; omega), zpow_natCast]
    simp
  by_cases h2 : b = (x - 1, y)
  · subst h2
    have hb' := (mem_P n _).1 hb
    simp only [] at hb' hP
    have hl : lvl (x - 1, y) < lvl (x, y) := by simp only [lvl]; omega
    have hg := gam_mul n (x, y) (x - 1, y) (x + y) (by omega) rfl (by simp only [lvl]; omega)
    simp only [] at hg
    have hy : yext n (x + y) = ymin n (x + y) := by unfold yext; rw [if_neg (by omega)]
    rw [if_pos hl, if_pos (Or.inr rfl), if_pos (Or.inr rfl), hg, hy,
      negI_zpow_double, ← zpow_add₀ (by norm_num),
      negone_zpow_congr _ (rQ : ℤ) (by simp only [lvl] at hQ; omega), zpow_natCast]
    simp
  rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg (not_or.2 ⟨h1, h2⟩)]
  by_cases h3 : b = (x, y + 1)
  · subst h3
    have hb' := (mem_P n _).1 hb
    simp only [] at hb' hP
    have hl : ¬ (lvl (x, y + 1) < lvl (x, y)) := by simp only [lvl]; omega
    have hg := gam_mul n (x, y + 1) (x, y) (x + (y + 1)) (by omega) rfl
      (by simp only [lvl]; omega)
    simp only [] at hg
    have hy : yext n (x + (y + 1)) = ymax n (x + (y + 1)) := by
      unfold yext; rw [if_pos (by omega)]
    have e1 : (-Complex.I) ^ (y + 1 + y) = (-1 : ℂ) ^ y * (-Complex.I) := by
      rw [show y + 1 + y = y + y + 1 by ring, zpow_add_one₀ hI, negI_zpow_double]
    have e2 : gam n (x, y) * gam n (x, y + 1) = (-1 : ℂ) ^ (rP : ℤ) * Complex.I := by
      rw [mul_comm, hg, hy, e1,
        negone_zpow_congr (rP : ℤ) (ymax n (x + (y + 1)) + y + 1)
          (by simp only [lvl] at hP; omega),
        zpow_add_one₀ (by norm_num), zpow_add₀ (by norm_num)]
      ring
    rw [if_neg hl, if_pos (Or.inl rfl), if_pos (Or.inl rfl), e2, zpow_natCast]
    simp
    ring
  by_cases h4 : b = (x, y - 1)
  · subst h4
    have hb' := (mem_P n _).1 hb
    simp only [] at hb' hP
    have hl : lvl (x, y - 1) < lvl (x, y) := by simp only [lvl]; omega
    have hg := gam_mul n (x, y) (x, y - 1) (x + y) (by omega) rfl (by simp only [lvl]; omega)
    simp only [] at hg
    have hy : yext n (x + y) = ymin n (x + y) := by unfold yext; rw [if_neg (by omega)]
    have e1 : (-Complex.I) ^ (y + (y - 1)) = (-1 : ℂ) ^ y * Complex.I := by
      rw [show y + (y - 1) = y + y - 1 by ring, zpow_sub_one₀ hI, negI_zpow_double]
      simp [Complex.inv_I]
    have e2 : gam n (x, y) * gam n (x, y - 1) = (-1 : ℂ) ^ (rQ : ℤ) * Complex.I := by
      rw [hg, hy, e1,
        negone_zpow_congr (rQ : ℤ) (ymin n (x + y) + y) (by simp only [lvl] at hQ; omega),
        zpow_add₀ (by norm_num)]
      ring
    rw [if_pos hl, if_pos (Or.inr rfl), if_pos (Or.inr rfl), e2, zpow_natCast]
    simp
    ring
  rw [if_neg (not_or.2 ⟨h3, h4⟩), if_neg (not_or.2 ⟨h3, h4⟩)]
  simp

/-! ### The theorem -/

theorem kasteleyn (n : ℕ) :
    ∃ (m : ℕ) (q p : Fin m → Cell) (c : ℂ),
      Function.Injective q ∧ Function.Injective p ∧
      (∀ x, x ∈ Qcells n ↔ ∃ i, q i = x) ∧ (∀ x, x ∈ Pcells n ↔ ∃ j, p j = x) ∧
      c ≠ 0 ∧
      Matrix.det (Matrix.of fun i j => wt (q i) (p j))
        = C c * (Zpoly n).map (Int.castRingHom ℂ) := by
  obtain ⟨q, hqs, hqr⟩ := exists_sorted (Qcells n) keyQ invQ invQ_keyQ _ rfl
  obtain ⟨p, hps, hpr⟩ := exists_sorted (Pcells n) keyP invP invP_keyP _ (card_P_eq_Q n)
  have hqi : Function.Injective q := fun a b h =>
    hqs.injective (by simp only [Function.comp, h])
  have hpi : Function.Injective p := fun a b h =>
    hps.injective (by simp only [Function.comp, h])
  have hqm : ∀ i, q i ∈ Qcells n := fun i => (hqr _).2 ⟨i, rfl⟩
  have hpm : ∀ j, p j ∈ Pcells n := fun j => (hpr _).2 ⟨j, rfl⟩
  have hpar : ∀ i j, (lvl (q i) - lvl (p j)) % 2 = 1 := by
    intro i j
    have h1 := (mem_Q n _).1 (hqm i)
    have h2 := (mem_P n _).1 (hpm j)
    simp only [lvl]
    omega
  have hsw : ∀ i j, swt q p i j
      = C (gam n (q i)) * C (gam n (p j)) * (wt0 (q i) (p j)).map (Int.castRingHom ℂ) := by
    intro i j
    rw [← C_mul]
    exact local_sign n (q i) (p j) (hqm i) (hpm j) _ _
      (rhoQ_eq n _ q hqi hqr _ (hqm i)) (rhoP_eq n _ p hpi hpr _ (hpm j))
  refine ⟨_, q, p, (∏ i, gam n (q i)) * ∏ j, gam n (p j), hqi, hpi, hqr, hpr, ?_, ?_⟩
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => gam_ne_zero n _)
      (Finset.prod_ne_zero_iff.2 fun i _ => gam_ne_zero n _)
  · rw [det_eq_permanent q p hqs hps hpar, ← Matrix.permanent_transpose,
      ← sum_perm_eq_Zpoly n _ q p hqi hpi hqr hpr]
    unfold Matrix.permanent
    rw [Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, hsw]
    rw [Polynomial.map_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib, C_mul,
      map_prod C, map_prod C, Equiv.prod_comp σ (fun j => C (gam n (p j)))]

end Pillow
