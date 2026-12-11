/-
Assembly: the product formula (Theorem 1 of Beweis.md), in the rotation-free form
`Z_n(t)^N = ∏_{T} (1 + |S_T|² t²)`, the product over all 3-subsets of `{0,…,N-1}`, `N = n + 3`.
-/
import Mathebeweise.Pillow.Kasteleyn
import Mathebeweise.Pillow.KernelVec
import Mathebeweise.Pillow.Indep
import Mathebeweise.Pillow.RootMult
import Mathebeweise.Pillow.Degree
import Mathebeweise.Pillow.Counting

open Polynomial

namespace Pillow

/-! ### The unique tiling without vertical dominoes -/

theorem main_mem_region_iff (n : ℕ) (x y : ℤ) :
    (x, y) ∈ region n ↔ -(n : ℤ) ≤ x + y ∧ x + y ≤ n ∧ -((n : ℤ) + 1) ≤ x - 3 * y + 2 ∧
      x - 3 * y + 2 ≤ n + 1 := by
  simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

/-- The cell is the left cell of its domino in the all-horizontal tiling. -/
def isLeft (n : ℕ) (c : Cell) : Prop :=
  (1 ≤ c.2 → (c.1 + n + 1 + c.2) % 2 = 0) ∧ (c.2 ≤ 0 → (c.1 + n + c.2) % 2 = 0)

instance (n : ℕ) : DecidablePred (isLeft n) := fun c => by unfold isLeft; infer_instance

theorem isLeft_right_mem {n : ℕ} {x y : ℤ} (h : (x, y) ∈ region n) (hl : isLeft n (x, y)) :
    (x + 1, y) ∈ region n := by
  rw [main_mem_region_iff] at *
  simp only [isLeft] at hl
  omega

theorem not_isLeft_left_mem {n : ℕ} {x y : ℤ} (h : (x, y) ∈ region n) (hl : ¬ isLeft n (x, y)) :
    (x - 1, y) ∈ region n ∧ isLeft n (x - 1, y) := by
  rw [main_mem_region_iff] at *
  simp only [isLeft] at hl ⊢
  omega

theorem isLeft_succ {n : ℕ} {x y : ℤ} (hl : isLeft n (x, y)) : ¬ isLeft n (x + 1, y) := by
  simp only [isLeft] at hl ⊢
  omega

theorem cover_unique {n : ℕ} {T : Finset Domino} (hT : IsTiling n T) {c : Cell}
    (hc : c ∈ region n) {d d' : Domino} (hd : d ∈ T) (hd' : d' ∈ T) (h : c ∈ d.cells)
    (h' : c ∈ d'.cells) : d = d' := by
  have := hT.2 c hc
  exact Finset.card_le_one.1 this.le d (Finset.mem_filter.2 ⟨hd, h⟩) d'
    (Finset.mem_filter.2 ⟨hd', h'⟩)

theorem cells_false (c : Cell) : Domino.cells (c, false) = {c, (c.1 + 1, c.2)} := by
  simp [Domino.cells]

theorem horiz_mem {n : ℕ} {T : Finset Domino} (hT : IsTiling n T) (hv : ∀ d ∈ T, d.2 = false) :
    ∀ k : ℕ, ∀ x y : ℤ, x + n = k → (x, y) ∈ region n → isLeft n (x, y) → ((x, y), false) ∈ T := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x y hk hc hl
    obtain ⟨d, hd⟩ := Finset.card_eq_one.1 (hT.2 _ hc)
    have hd' : d ∈ T ∧ (x, y) ∈ d.cells := by
      have : d ∈ T.filter fun d => (x, y) ∈ d.cells := by rw [hd]; simp
      simpa using this
    obtain ⟨⟨u, v⟩, b⟩ := d
    have hb : b = false := hv _ hd'.1
    subst hb
    have hmem := hd'.2
    rw [cells_false] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hd'.1
    · exfalso
      have hu : (u, y) ∈ region n := hT.1 _ hd'.1 (by rw [cells_false]; simp)
      have hnl : ¬ isLeft n (u, y) := fun h => isLeft_succ h hl
      obtain ⟨h1, h2⟩ := not_isLeft_left_mem hu hnl
      have hk' : u - 1 + n = ((k - 2 : ℕ) : ℤ) := by
        rw [main_mem_region_iff] at h1
        omega
      have h3 := ih (k - 2) (by omega) (u - 1) y hk' h1 h2
      have := cover_unique hT hu h3 hd'.1 (by rw [cells_false]; simp) (by rw [cells_false]; simp)
      simp at this

/-- The all-horizontal tiling. -/
def T0 (n : ℕ) : Finset Domino := ((region n).filter (isLeft n)).image fun c => (c, false)

theorem mem_T0 (n : ℕ) (d : Domino) : d ∈ T0 n ↔ d.1 ∈ region n ∧ isLeft n d.1 ∧ d.2 = false := by
  obtain ⟨c, b⟩ := d
  simp only [T0, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨c, ⟨h1, h2⟩, rfl, h3.symm⟩

theorem tiling_eq_T0 {n : ℕ} {T : Finset Domino} (hT : IsTiling n T) (hv : ∀ d ∈ T, d.2 = false) :
    T = T0 n := by
  ext d
  rw [mem_T0]
  constructor
  · intro hd
    obtain ⟨⟨x, y⟩, b⟩ := d
    have hb : b = false := hv _ hd
    subst hb
    have hc : (x, y) ∈ region n := hT.1 _ hd (by rw [cells_false]; simp)
    refine ⟨hc, ?_, rfl⟩
    by_contra hnl
    obtain ⟨h1, h2⟩ := not_isLeft_left_mem hc hnl
    have h1' := h1
    rw [main_mem_region_iff] at h1'
    have h3 := horiz_mem hT hv (x - 1 + n).toNat (x - 1) y (by omega) h1 h2
    have := cover_unique hT hc h3 hd (by rw [cells_false]; simp) (by rw [cells_false]; simp)
    simp at this
  · obtain ⟨⟨x, y⟩, b⟩ := d
    rintro ⟨h1, h2, h3⟩
    simp only at h3
    subst h3
    have h1' := h1
    rw [main_mem_region_iff] at h1'
    exact horiz_mem hT hv (x + n).toNat x y (by omega) h1 h2

theorem T0_isTiling (n : ℕ) : IsTiling n (T0 n) := by
  constructor
  · rintro ⟨⟨x, y⟩, b⟩ hd
    rw [mem_T0] at hd
    obtain ⟨h1, h2, h3⟩ := hd
    simp only at h3
    subst h3
    rw [cells_false]
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact h1
    · exact isLeft_right_mem h1 h2
  · rintro ⟨x, y⟩ hc
    rw [Finset.card_eq_one]
    by_cases hl : isLeft n (x, y)
    · refine ⟨((x, y), false), ?_⟩
      ext ⟨⟨u, v⟩, b⟩
      simp only [Finset.mem_filter, mem_T0, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2, rfl⟩, h4⟩
        rw [cells_false] at h4
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h4
        rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · exact absurd hl (isLeft_succ h2)
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨⟨hc, hl, rfl⟩, by rw [cells_false]; simp⟩
    · obtain ⟨h1, h2⟩ := not_isLeft_left_mem hc hl
      refine ⟨((x - 1, y), false), ?_⟩
      ext ⟨⟨u, v⟩, b⟩
      simp only [Finset.mem_filter, mem_T0, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2, rfl⟩, h4⟩
        rw [cells_false] at h4
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h4
        rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd h2 hl
        · simp
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩
        exact ⟨⟨h1, h2, rfl⟩, by rw [cells_false]; simp⟩

theorem vcount_eq_zero_iff (T : Finset Domino) : vcount T = 0 ↔ ∀ d ∈ T, d.2 = false := by
  simp [vcount, Finset.filter_eq_empty_iff]

theorem Zpoly_coeff_zero (n : ℕ) : (Zpoly n).coeff 0 = 1 := by
  have h : (tilings n).filter (fun T => vcount T = 0) = {T0 n} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_singleton, tilings, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨_, hT⟩, hv⟩
      exact tiling_eq_T0 hT ((vcount_eq_zero_iff T).1 hv)
    · rintro rfl
      refine ⟨⟨?_, T0_isTiling n⟩, (vcount_eq_zero_iff _).2 fun d hd => ((mem_T0 n d).1 hd).2.2⟩
      intro d hd
      simp [((mem_T0 n d).1 hd).1]
  have : (Zpoly n).coeff 0 = (((tilings n).filter (fun T => vcount T = 0)).card : ℤ) := by
    rw [Zpoly, finsetSum_coeff, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun T _ => by rw [coeff_X_pow]; simp [eq_comm]
  rw [this, h]; simp

/-! ### The right-hand side -/

/-- One factor of the product. -/
noncomputable def fac (s : ℂ) : ℂ[X] := 1 + C s * X ^ 2

theorem fac_ne_zero (s : ℂ) : fac s ≠ 0 := fun h => by
  have := congrArg (eval 0) h
  simp [fac] at this

theorem fac_natDegree (s : ℂ) : (fac s).natDegree = if s = 0 then 0 else 2 := by
  split_ifs with h
  · simp [fac, h]
  · rw [fac, add_comm, ← C_1, natDegree_add_C, natDegree_C_mul_X_pow 2 s h]

theorem fac_rootMult (s t₀ : ℂ) :
    (fac s).rootMultiplicity t₀ ≤ if (Complex.I * t₀) ^ 2 * s = 1 then 1 else 0 := by
  split_ifs with h
  · by_contra hc
    rw [not_le] at hc
    have := (one_lt_rootMultiplicity_iff_isRoot (fac_ne_zero s)).1 hc
    simp only [fac, IsRoot, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X, derivative_add,
      derivative_one, derivative_mul, derivative_C, derivative_X_pow, zero_add, zero_mul] at this
    obtain ⟨h1, h2⟩ := this
    simp at h2
    rcases h2 with h2 | h2 <;> simp [h2] at h1
  · rw [rootMultiplicity_eq_zero]
    intro hr
    apply h
    simp only [fac, IsRoot, eval_add, eval_one, eval_mul, eval_C, eval_pow, eval_X] at hr
    rw [mul_pow, Complex.I_sq]
    linear_combination -hr

theorem rootMultiplicity_prod' {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) (h : ∀ i ∈ s, f i ≠ 0)
    (t : ℂ) : (∏ i ∈ s, f i).rootMultiplicity t = ∑ i ∈ s, (f i).rootMultiplicity t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootMultiplicity_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, rootMultiplicity_mul,
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]
    exact mul_ne_zero (h a (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.2 fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The right-hand side of the product formula. -/
noncomputable def Rpoly (N : ℕ) : ℂ[X] := ∏ T ∈ triples N, fac (SS N T)

open Classical in
/-- The triples whose factor vanishes at `t₀`. -/
noncomputable def TT (N : ℕ) (t₀ : ℂ) : Finset (Finset ℕ) :=
  (triples N).filter fun T => (Complex.I * t₀) ^ 2 * SS N T = 1

theorem Rpoly_ne_zero (N : ℕ) : Rpoly N ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ _ => fac_ne_zero _

theorem Rpoly_rootMult (N : ℕ) (t₀ : ℂ) : (Rpoly N).rootMultiplicity t₀ ≤ (TT N t₀).card := by
  rw [Rpoly, rootMultiplicity_prod' _ _ (fun _ _ => fac_ne_zero _), TT, Finset.card_filter]
  exact Finset.sum_le_sum fun T _ => fac_rootMult _ _

theorem Rpoly_eval_zero (N : ℕ) : (Rpoly N).eval 0 = 1 := by
  simp [Rpoly, eval_prod, fac]

theorem Rpoly_natDegree (N : ℕ) (hN : 3 ≤ N) :
    (Rpoly N).natDegree = 2 * (N * ((N - 1) * (N - 2) / 6)) := by
  classical
  rw [Rpoly, natDegree_prod _ _ (fun _ _ => fac_ne_zero _), ← card_SS_ne_zero N hN,
    Finset.card_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ => by rw [fac_natDegree]; split_ifs <;> simp_all

/-! ### Kernel vectors of the Kasteleyn matrix -/

theorem eval_wt (t₀ : ℂ) (a c : Cell) : eval t₀ (wt a c) =
    (if c = (a.1 + 1, a.2) then 1 else 0) + (if c = (a.1 - 1, a.2) then 1 else 0)
      + Complex.I * t₀ * ((if c = (a.1, a.2 + 1) then 1 else 0)
        + (if c = (a.1, a.2 - 1) then 1 else 0)) := by
  obtain ⟨x, y⟩ := a
  obtain ⟨u, v⟩ := c
  simp only [wt, Prod.mk.injEq]
  split_ifs <;> first | (exfalso; omega) | simp

theorem sum_ite_P {n : ℕ} (φ : Cell → ℂ) (b : Cell) (hb : (lvl b - n) % 2 = 0) :
    ∑ c ∈ Pcells n, (if c = b then (1 : ℂ) else 0) * φ c = ext0 n φ b := by
  have hb' : (2 : ℤ) ∣ lvl b - n := Int.dvd_of_emod_eq_zero hb
  simp [ite_mul, ext0, Pcells, hb']

theorem sum_wt_eq {n : ℕ} (t₀ : ℂ) (φ : Cell → ℂ) {a : Cell} (ha : a ∈ Qcells n) :
    ∑ c ∈ Pcells n, eval t₀ (wt a c) * φ c
      = ext0 n φ (a.1 + 1, a.2) + ext0 n φ (a.1 - 1, a.2)
        + Complex.I * t₀ * (ext0 n φ (a.1, a.2 + 1) + ext0 n φ (a.1, a.2 - 1)) := by
  obtain ⟨x, y⟩ := a
  rw [Qcells, Finset.mem_filter] at ha
  have ha2 := ha.2
  simp only [lvl] at ha2
  rw [← sum_ite_P φ (x + 1, y) (by simp only [lvl]; omega),
    ← sum_ite_P φ (x - 1, y) (by simp only [lvl]; omega),
    ← sum_ite_P φ (x, y + 1) (by simp only [lvl]; omega),
    ← sum_ite_P φ (x, y - 1) (by simp only [lvl]; omega),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => by rw [eval_wt]; ring

theorem triples4 : ∀ T₁ ∈ triples 4, ∀ T₂ ∈ triples 4, ∃ r < 4, T₂ = rot 4 r T₁ := by
  decide

theorem key_dvd (n : ℕ) (hn : 1 ≤ n) (t₀ : ℂ) :
    (X - C t₀) ^ (TT (n + 3) t₀).card ∣ ((Zpoly n).map (Int.castRingHom ℂ)) ^ (n + 3) := by
  classical
  obtain ⟨m, q, p, c, hq, hp, hQ, hP, hc, hdet⟩ := kasteleyn n
  have hTT : ∀ T, T ∈ TT (n + 3) t₀ ↔
      T ∈ triples (n + 3) ∧ (Complex.I * t₀) ^ 2 * SS (n + 3) T = 1 := by
    intro T; simp [TT]
  generalize hμ : Complex.I * t₀ = μ at hTT
  set E := (TT (n + 3) t₀).image (fun T => Theta (n + 3) T μ) with hEdef
  have hE : ∀ θ : E, ∃ T, T ∈ triples (n + 3) ∧ μ ^ 2 * SS (n + 3) T = 1 ∧
      Theta (n + 3) T μ = θ.1 := by
    rintro ⟨θ, hθ⟩
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hθ
    exact ⟨T, ((hTT T).1 hT).1, ((hTT T).1 hT).2, rfl⟩
  choose Tθ hT1 hT2 hT3 using hE
  have hex := fun θ : E => exists_kernel n hn (Tθ θ) (hT1 θ) μ (hT2 θ)
  choose φ hφ1 hφ2 hφ3 using hex
  have hsub : 2 ≤ n ∨ Subsingleton E := by
    by_cases h2 : 2 ≤ n
    · exact Or.inl h2
    · right
      obtain rfl : n = 1 := by omega
      refine ⟨fun θ₁ θ₂ => Subtype.ext ?_⟩
      rw [← hT3 θ₁, ← hT3 θ₂]
      obtain ⟨r, -, hr⟩ := triples4 _ (hT1 θ₁) _ (hT1 θ₂)
      rw [hr, Theta_rot 4 (by norm_num) _ (hT1 θ₁)]
  have hind : LinearIndependent ℂ (fun θ : E => fun j => φ θ (p j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    refine ker_indep n μ hsub φ (fun θ => θ.1) Subtype.val_injective hφ1
      (fun θ c hc hc' => by rw [hφ3 θ c hc hc', hT3]) hφ2 g ?_
    intro c hc
    obtain ⟨j, rfl⟩ := (hP c).1 hc
    have := congrFun hg j
    simpa [Finset.sum_apply, smul_eq_mul] using this
  have hker : ∀ θ : E, ((Matrix.of fun i j => wt (q i) (p j)).map (eval t₀)).mulVec
      (fun j => φ θ (p j)) = 0 := by
    intro θ
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
    have hqi : q i ∈ Qcells n := (hQ _).2 ⟨i, rfl⟩
    have : ∑ j, eval t₀ (wt (q i) (p j)) * φ θ (p j)
        = ∑ c ∈ Pcells n, eval t₀ (wt (q i) c) * φ θ c := by
      have himg : Pcells n = Finset.univ.image p := by ext x; simp [hP]
      rw [himg, Finset.sum_image (fun a _ b _ h => hp h)]
    rw [this, sum_wt_eq t₀ _ hqi, hμ]
    exact hφ1 θ _ hqi
  have h1 := pow_dvd_det_of_kernel _ t₀ _ hind hker
  rw [hdet, Fintype.card_coe] at h1
  have h2 : (X - C t₀) ^ E.card ∣ (Zpoly n).map (Int.castRingHom ℂ) :=
    (IsUnit.dvd_mul_left (isUnit_C.2 (isUnit_iff_ne_zero.2 hc))).1 h1
  have h3 : (TT (n + 3) t₀).card ≤ (n + 3) * E.card := by
    refine Finset.card_le_mul_card_image _ _ ?_
    intro b hb
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.1 hb
    have hsubset : (TT (n + 3) t₀).filter (fun T => Theta (n + 3) T μ = Theta (n + 3) T₁ μ)
        ⊆ (Finset.range (n + 3)).image (fun r => rot (n + 3) r T₁) := by
      intro T hT
      obtain ⟨hT, hθ⟩ := Finset.mem_filter.1 hT
      obtain ⟨r, hr, rfl⟩ := Theta_inj (n + 3) (by omega) T₁ T ((hTT _).1 hT₁).1 ((hTT _).1 hT).1 μ
        ((hTT _).1 hT₁).2 ((hTT _).1 hT).2 hθ.symm
      exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 hr, rfl⟩
    calc _ ≤ _ := Finset.card_le_card hsubset
      _ ≤ (Finset.range (n + 3)).card := Finset.card_image_le
      _ = n + 3 := Finset.card_range _
  calc (X - C t₀) ^ (TT (n + 3) t₀).card ∣ (X - C t₀) ^ ((n + 3) * E.card) := pow_dvd_pow _ h3
    _ = ((X - C t₀) ^ E.card) ^ (n + 3) := by rw [mul_comm, pow_mul]
    _ ∣ _ := pow_dvd_pow_of_dvd h2 _

/-! ### The product formula -/

theorem Zc_natDegree (n : ℕ) :
    ((Zpoly n).map (Int.castRingHom ℂ)).natDegree ≤ 2 * ((n + 1) * (n + 2) / 6) := by
  refine natDegree_map_le.trans ?_
  rw [Zpoly]
  exact natDegree_sum_le_of_forall_le _ _ fun T hT => by
    rw [natDegree_X_pow]; exact vcount_le n T hT

theorem product_formula (n : ℕ) (hn : 1 ≤ n) :
    ((Zpoly n).map (Int.castRingHom ℂ)) ^ (n + 3)
      = ∏ T ∈ triples (n + 3), (1 + C (SS (n + 3) T) * X ^ 2) := by
  classical
  change _ = Rpoly (n + 3)
  set Zc := (Zpoly n).map (Int.castRingHom ℂ) with hZc
  have hZ0 : Zc.eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, hZc, coeff_map, Zpoly_coeff_zero]; simp
  have hZne : Zc ≠ 0 := fun h => by rw [h] at hZ0; simp at hZ0
  have hZNne : Zc ^ (n + 3) ≠ 0 := pow_ne_zero _ hZne
  have hroots : (Rpoly (n + 3)).roots ≤ (Zc ^ (n + 3)).roots := by
    rw [Multiset.le_iff_count]
    intro t₀
    rw [count_roots, count_roots]
    exact (Rpoly_rootMult _ t₀).trans ((le_rootMultiplicity_iff hZNne).2 (key_dvd n hn t₀))
  obtain ⟨g, hg⟩ := (IsAlgClosed.splits (Rpoly (n + 3))).dvd_of_roots_le_roots
    (Rpoly_ne_zero _) hroots
  have hgne : g ≠ 0 := fun h => hZNne (by rw [hg, h, mul_zero])
  have hdeg : (Zc ^ (n + 3)).natDegree ≤ (Rpoly (n + 3)).natDegree := by
    rw [Rpoly_natDegree _ (by omega)]
    refine natDegree_pow_le.trans ?_
    have := Zc_natDegree n
    have e : (n + 3 - 1) * (n + 3 - 2) = (n + 1) * (n + 2) := by
      rw [mul_comm]; rfl
    rw [e]
    calc (n + 3) * Zc.natDegree ≤ (n + 3) * (2 * ((n + 1) * (n + 2) / 6)) :=
          Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have hg0 : g.natDegree = 0 := by
    rw [hg, natDegree_mul (Rpoly_ne_zero _) hgne] at hdeg
    omega
  rw [eq_C_of_natDegree_eq_zero hg0] at hg
  have := congrArg (eval 0) hg
  rw [eval_pow, hZ0, eval_mul, Rpoly_eval_zero, eval_C, one_pow, one_mul] at this
  rw [hg, ← this]; simp

end Pillow

