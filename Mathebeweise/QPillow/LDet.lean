/-
Module LD: the determinant formula (Lemma 7.1) at `μ = i`.
-/
import Mathebeweise.QPillow.LDefs

open Polynomial

namespace QPillow

namespace LDet

open Complex Matrix

/-! ### Entries of `B(i)` and of the folded block -/

/-- The entries of `B(i)` in natural indices (`h = g + 1`). -/
noncomputable def bN (g a c : ℕ) : ℂ :=
  (if c = a ∨ c + 1 = a then 1 else 0) + (if c = a + g ∨ c + g + 1 = a then I else 0)

theorem aeval_Bcyl (g n : ℕ) (a : Fin (n + (g + 1) - 1 + 1)) (c : Fin (n + (g + 1) - 1)) :
    aeval I (Bcyl (g + 1) n a c) = bN g a c := by
  have e1 : (siteQ (g + 1) n a + 1 = siteP (g + 1) n c ∨ siteQ (g + 1) n a - 1 = siteP (g + 1) n c)
      ↔ ((c : ℕ) = a ∨ (c : ℕ) + 1 = a) := by
    unfold siteQ siteP; push_cast; omega
  have e2 : (siteQ (g + 1) n a + (2 * ((g + 1 : ℕ) : ℤ) - 1) = siteP (g + 1) n c ∨
      siteQ (g + 1) n a - (2 * ((g + 1 : ℕ) : ℤ) - 1) = siteP (g + 1) n c)
      ↔ ((c : ℕ) = a + g ∨ (c : ℕ) + g + 1 = a) := by
    unfold siteQ siteP; push_cast; omega
  simp only [Bcyl, of_apply, bN, e1, e2]
  split_ifs <;> simp

/-- The folded block at `μ = i`. -/
noncomputable def Fc (g n : ℕ) : Matrix (Fin ((n + (g + 1)) / 2)) (Fin ((n + (g + 1)) / 2)) ℂ :=
  (Fchi (g + 1) n).map (aeval I)

theorem chiI_eq (g n : ℕ) : chiI (g + 1) n = (Fc g n).det := by
  unfold chiI chi Fc
  rw [AlgHom.map_det]
  rfl

theorem Fc_apply (g n : ℕ) (hn : 1 ≤ n) (i j : Fin ((n + (g + 1)) / 2)) :
    Fc g n i j = bN g (n + g - i) (n + g - 1 - j) +
      (if 2 * (j : ℕ) + 1 = n + g then 0 else (piS (g + 1) n : ℂ) * bN g (n + g - i) j) := by
  have hj : (j : ℕ) < n + (g + 1) - 1 := by have := j.2; omega
  simp only [Fc, Fchi, map_apply, of_apply, dif_pos hj, map_add, aeval_Bcyl, apply_ite (aeval I),
    map_zero, map_mul, eq_intCast, map_intCast]
  rfl

theorem sum_bN (g r a : ℕ) (f : ℕ → ℂ) (ha : g + 1 ≤ a) (hr : a ≤ r) :
    ∑ c ∈ Finset.range r, bN g a c * f c =
      (if a < r then f a else 0) + f (a - 1) +
        I * ((if a + g < r then f (a + g) else 0) + f (a - (g + 1))) := by
  have e : ∀ c, bN g a c * f c = (if c = a then f c else 0) + (if c = a - 1 then f c else 0)
      + I * ((if c = a + g then f c else 0) + (if c = a - (g + 1) then f c else 0)) := by
    intro c
    have p1 : (if c = a ∨ c + 1 = a then (1 : ℂ) else 0)
        = (if c = a then 1 else 0) + (if c = a - 1 then 1 else 0) := by
      split_ifs <;> first | (exfalso; omega) | simp
    have p2 : (if c = a + g ∨ c + g + 1 = a then I else 0)
        = I * ((if c = a + g then 1 else 0) + (if c = a - (g + 1) then 1 else 0)) := by
      split_ifs <;> first | (exfalso; omega) | simp
    rw [bN, p1, p2]
    split_ifs <;> ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range]
  rw [if_pos (by omega : a - 1 < r), if_pos (by omega : a - (g + 1) < r)]

theorem sum_bN_u (g r i : ℕ) (u : ℤ → ℂ) (hi : i + g + 1 ≤ r) :
    ∑ c ∈ Finset.range r, bN g (r - i) c * u (-((r : ℤ) - 1) + 2 * (c : ℤ)) =
      (if i = 0 then 0 else u ((r : ℤ) - 2 * (i : ℤ) + 1)) + u ((r : ℤ) - 2 * (i : ℤ) - 1) +
        I * ((if i < g + 1 then 0 else u ((r : ℤ) - 2 * (i : ℤ) + (2 * (g : ℤ) + 1))) +
          u ((r : ℤ) - 2 * (i : ℤ) - (2 * (g : ℤ) + 1))) := by
  have key : ∀ x y : ℤ, x = y → u x = u y := by rintro x y rfl; rfl
  rw [sum_bN g r (r - i) (fun c => u (-((r : ℤ) - 1) + 2 * (c : ℤ))) (by omega) (by omega)]
  rw [key (-((r : ℤ) - 1) + 2 * ((r - i : ℕ) : ℤ)) ((r : ℤ) - 2 * (i : ℤ) + 1) (by omega),
    key (-((r : ℤ) - 1) + 2 * ((r - i - 1 : ℕ) : ℤ)) ((r : ℤ) - 2 * (i : ℤ) - 1) (by omega),
    key (-((r : ℤ) - 1) + 2 * ((r - i + g : ℕ) : ℤ)) ((r : ℤ) - 2 * (i : ℤ) + (2 * (g : ℤ) + 1))
      (by omega),
    key (-((r : ℤ) - 1) + 2 * ((r - i - (g + 1) : ℕ) : ℤ))
      ((r : ℤ) - 2 * (i : ℤ) - (2 * (g : ℤ) + 1)) (by omega)]
  split_ifs <;> first | (exfalso; omega) | rfl

theorem fold_sum (r : ℕ) (G : ℕ → ℂ) :
    ∑ j ∈ Finset.range ((r + 1) / 2), (G (r - 1 - j) + (if 2 * j + 1 = r then 0 else G j))
      = ∑ c ∈ Finset.range r, G c := by
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · have e1 : (2 * k + 1) / 2 = k := by omega
    have e2 : Finset.range (2 * k) = Finset.range (k + k) := by rw [two_mul]
    rw [e1, e2, Finset.sum_range_add G k k, Finset.sum_add_distrib, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega)]
    · rw [← Finset.sum_range_reflect (fun x => G (k + x))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      show G _ = G _
      congr 1
      omega
  · have e1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have e2 : Finset.range (2 * k + 1) = Finset.range (k + (k + 1)) := by congr 1; omega
    rw [e1, e2, Finset.sum_range_add G k (k + 1), Finset.sum_add_distrib, add_comm]
    congr 1
    · rw [Finset.sum_range_succ, if_pos (by ring), add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [if_neg (by omega)]
    · rw [← Finset.sum_range_reflect (fun x => G (k + x))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      show G _ = G _
      congr 1
      omega

/-- The folded block applied to a `π`-symmetric solution of the recursion. -/
theorem Fc_mulVec (g n : ℕ) (hn : g + 2 ≤ n) (u : ℤ → ℂ)
    (hsym : ∀ m, u (-m) = (piS (g + 1) n : ℂ) * u m)
    (hsol : ∀ m : ℤ, u (m + 1) + u (m - 1) +
      I * (u (m + (2 * (g : ℤ) + 1)) + u (m - (2 * (g : ℤ) + 1))) = 0)
    (i : Fin ((n + (g + 1)) / 2)) :
    ∑ j, Fc g n i j * u (((n + g : ℕ) : ℤ) - 1 - 2 * ((j : ℕ) : ℤ)) =
      -(if (i : ℕ) = 0 then u (((n + g : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ) + 1) else 0)
        - I * (if (i : ℕ) < g + 1
            then u (((n + g : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ) + (2 * (g : ℤ) + 1)) else 0) := by
  have hi := i.2
  have key : ∀ x y : ℤ, x = y → u x = u y := by rintro x y rfl; rfl
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℂ,
      G = fun c : ℕ => bN g (n + g - i) c * u (-(((n + g : ℕ) : ℤ) - 1) + 2 * (c : ℤ)) := ⟨_, rfl⟩
  have s1 : ∑ j, Fc g n i j * u (((n + g : ℕ) : ℤ) - 1 - 2 * ((j : ℕ) : ℤ)) =
      ∑ j : Fin ((n + g + 1) / 2),
        (G (n + g - 1 - j) + (if 2 * (j : ℕ) + 1 = n + g then 0 else G j)) := by
    apply Finset.sum_congr rfl
    intro j _
    have hj := j.2
    rw [hG]
    beta_reduce
    rw [Fc_apply g n (by omega), add_mul]
    congr 1
    · congr 1
      apply key
      omega
    · split_ifs with hc
      · rw [zero_mul]
      · rw [key (-(((n + g : ℕ) : ℤ) - 1) + 2 * ((j : ℕ) : ℤ))
          (-(((n + g : ℕ) : ℤ) - 1 - 2 * ((j : ℕ) : ℤ))) (by omega), hsym]
        ring
  rw [s1, Fin.sum_univ_eq_sum_range
    (fun j : ℕ => G (n + g - 1 - j) + (if 2 * j + 1 = n + g then 0 else G j)),
    fold_sum (n + g) G, hG, sum_bN_u g (n + g) i u (by omega)]
  have h0 := hsol (((n + g : ℕ) : ℤ) - 2 * ((i : ℕ) : ℤ))
  split_ifs <;> first | (exfalso; omega) | linear_combination h0

/-! ### The sequences `U` -/

/-- `U(m) = v^m + π v^(-m)`. -/
noncomputable def Us (p v : ℂ) (m : ℤ) : ℂ := v ^ m + p * v⁻¹ ^ m

theorem Us_neg (p v : ℂ) (hp : p * p = 1) (m : ℤ) : Us p v (-m) = p * Us p v m := by
  have a1 : v ^ (-m) = v⁻¹ ^ m := (_root_.inv_zpow' v m).symm
  have a2 : v⁻¹ ^ (-m) = v ^ m := by rw [← _root_.inv_zpow', inv_inv]
  unfold Us
  rw [a1, a2]
  linear_combination (-(v⁻¹ ^ m)) * hp

theorem zpow_sol (g : ℕ) (v : ℂ) (hv : v ≠ 0)
    (hQ : v ^ (2 * g + 2) + v ^ (2 * g) + I * v ^ (4 * g + 2) + I = 0) (m : ℤ) :
    v ^ (m + 1) + v ^ (m - 1) +
      I * (v ^ (m + (2 * (g : ℤ) + 1)) + v ^ (m - (2 * (g : ℤ) + 1))) = 0 := by
  have z : ∀ (a : ℕ) (b : ℤ), b = m - (2 * (g : ℤ) + 1) + a →
      v ^ b = v ^ (m - (2 * (g : ℤ) + 1)) * v ^ a := by
    intro a b hb
    rw [hb, zpow_add₀ hv, zpow_natCast]
  rw [z (2 * g + 2) (m + 1) (by push_cast; ring), z (2 * g) (m - 1) (by push_cast; ring),
    z (4 * g + 2) (m + (2 * (g : ℤ) + 1)) (by push_cast; ring)]
  linear_combination v ^ (m - (2 * (g : ℤ) + 1)) * hQ

theorem hQ_inv (g : ℕ) (v : ℂ) (hv : v ≠ 0)
    (hQ : v ^ (2 * g + 2) + v ^ (2 * g) + I * v ^ (4 * g + 2) + I = 0) :
    v⁻¹ ^ (2 * g + 2) + v⁻¹ ^ (2 * g) + I * v⁻¹ ^ (4 * g + 2) + I = 0 := by
  have e : ∀ x : ℂ, x ^ (4 * g + 2) = x ^ (2 * g + 2) * x ^ (2 * g) := by
    intro x; rw [← pow_add]; congr 1; ring
  rw [e] at hQ ⊢
  rw [inv_pow, inv_pow]
  have hA : v ^ (2 * g + 2) ≠ 0 := pow_ne_zero _ hv
  have hB : v ^ (2 * g) ≠ 0 := pow_ne_zero _ hv
  generalize v ^ (2 * g + 2) = A at *
  generalize v ^ (2 * g) = B at *
  field_simp
  linear_combination hQ

theorem Us_sol (g : ℕ) (p v : ℂ) (hv : v ≠ 0)
    (hQ : v ^ (2 * g + 2) + v ^ (2 * g) + I * v ^ (4 * g + 2) + I = 0) (m : ℤ) :
    Us p v (m + 1) + Us p v (m - 1) +
      I * (Us p v (m + (2 * (g : ℤ) + 1)) + Us p v (m - (2 * (g : ℤ) + 1))) = 0 := by
  have h1 := zpow_sol g v hv hQ m
  have h2 := zpow_sol g v⁻¹ (inv_ne_zero hv) (hQ_inv g v hv hQ) m
  unfold Us
  linear_combination h1 + p * h2

theorem Us_add (p v : ℂ) (hv : v ≠ 0) (m : ℤ) :
    Us p v (m + 2) + Us p v m = (v + v⁻¹) * (v ^ (m + 1) + p * v⁻¹ ^ (m + 1)) := by
  unfold Us
  have hv' : v⁻¹ ≠ 0 := inv_ne_zero hv
  rw [zpow_add₀ hv, zpow_add₀ hv, zpow_add₀ hv', zpow_add₀ hv', zpow_one, zpow_one]
  have e2 : v ^ (2 : ℤ) = v ^ 2 := by norm_cast
  have e3 : v⁻¹ ^ (2 : ℤ) = v⁻¹ ^ 2 := by norm_cast
  rw [e2, e3]
  have hvv : v * v⁻¹ = 1 := mul_inv_cancel₀ hv
  generalize v ^ m = x
  generalize v⁻¹ ^ m = y
  generalize v⁻¹ = z at *
  linear_combination (-x - p * y) * hvv

theorem hQ_I (g : ℕ) : I ^ (2 * g + 2) + I ^ (2 * g) + I * I ^ (4 * g + 2) + I = 0 := by
  have a : I ^ (2 * g) = (-1) ^ g := by rw [pow_mul, I_sq]
  have b : I ^ (4 * g) = 1 := by rw [pow_mul, I_pow_four, one_pow]
  rw [pow_add, pow_add, a, b, I_sq]
  ring

theorem Us_I (g n : ℕ) (m : ℤ) (hm : (m - ((n + (g + 1) : ℕ) : ℤ)) % 2 = 0) :
    Us (piS (g + 1) n : ℂ) I m = 2 * I ^ m := by
  have e : (piS (g + 1) n : ℂ) * I⁻¹ ^ m = I ^ m := by
    obtain ⟨d, hd⟩ : ∃ d : ℤ, m = ((n + (g + 1) : ℕ) : ℤ) + 2 * d :=
      ⟨(m - ((n + (g + 1) : ℕ) : ℤ)) / 2, by omega⟩
    have e1 : (I⁻¹ : ℂ) = (-1) * I := by rw [inv_I]; ring
    have e2 : ((piS (g + 1) n : ℤ) : ℂ) = (-1 : ℂ) ^ (((n + (g + 1) : ℕ) : ℤ)) := by
      unfold piS
      rw [zpow_natCast]
      push_cast
      rfl
    rw [e1, mul_zpow, e2, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have ev : Even (((n + (g + 1) : ℕ) : ℤ) + m) := ⟨((n + (g + 1) : ℕ) : ℤ) + d, by omega⟩
    rw [ev.neg_one_zpow, one_mul]
  unfold Us
  rw [e]
  ring

theorem norm_Us_I (g n : ℕ) (m : ℤ) (hm : (m - ((n + (g + 1) : ℕ) : ℤ)) % 2 = 0) :
    ‖Us (piS (g + 1) n : ℂ) I m‖ = 2 := by
  rw [Us_I g n m hm, norm_mul, norm_zpow, norm_I, _root_.one_zpow, mul_one]
  simp

/-! ### Abstract determinant lemmas -/

section Abstract

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem norm_det_submatrix_equiv (M : Matrix β β ℂ) (e₁ e₂ : α ≃ β) :
    ‖(M.submatrix e₁ e₂).det‖ = ‖M.det‖ := by
  have e : M.submatrix e₁ e₂ = (M.submatrix (e₂.symm.trans e₁) id).submatrix e₂ e₂ := by
    ext x y; simp
  rw [e, det_submatrix_equiv_self, det_permute, norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₂.symm.trans e₁)) with h | h <;> simp [h]

theorem det_of_inr_inl_zero (M : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (h : ∀ y x, M (Sum.inr y) (Sum.inl x) = 0) :
    M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  have z : M.toBlocks₂₁ = 0 := by ext y x; exact h y x
  conv_lhs => rw [← fromBlocks_toBlocks M, z]
  exact det_fromBlocks_zero₂₁ _ _ _

theorem det_of_inl_inr_zero (M : Matrix (α ⊕ β) (α ⊕ β) ℂ)
    (h : ∀ x y, M (Sum.inl x) (Sum.inr y) = 0) :
    M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  have z : M.toBlocks₁₂ = 0 := by ext y x; exact h y x
  conv_lhs => rw [← fromBlocks_toBlocks M, z]
  exact det_fromBlocks_zero₁₂ _ _ _

end Abstract

/-- Row equivalence: the first `a` rows, then the rest. -/
def eR {a b k : ℕ} (h : a + b = k) : Fin a ⊕ Fin b ≃ Fin k :=
  finSumFinEquiv.trans (finCongr h)

/-- Column equivalence: the last `a` columns in reverse order, then the first `b`. -/
def eC {a b k : ℕ} (h : a + b = k) : Fin a ⊕ Fin b ≃ Fin k :=
  ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans (Equiv.sumComm _ _)).trans
    (finSumFinEquiv.trans (finCongr (by omega : b + a = k)))

theorem eR_inl {a b k : ℕ} (h : a + b = k) (x : Fin a) : ((eR h (Sum.inl x) : Fin k) : ℕ) = x := by
  simp [eR]

theorem eR_inr {a b k : ℕ} (h : a + b = k) (y : Fin b) :
    ((eR h (Sum.inr y) : Fin k) : ℕ) = a + y := by
  simp [eR]

theorem eC_inl {a b k : ℕ} (h : a + b = k) (x : Fin a) :
    ((eC h (Sum.inl x) : Fin k) : ℕ) = b + (a - (x + 1)) := by
  simp [eC, Fin.val_rev]

theorem eC_inr {a b k : ℕ} (h : a + b = k) (y : Fin b) : ((eC h (Sum.inr y) : Fin k) : ℕ) = y := by
  simp [eC]

/-- The matrix `G`: the columns `Ū_l`, then unit vectors. -/
noncomputable def Gm {a b k : ℕ} (hab : a + b = k) (Ucol : Fin a → Fin k → ℂ) :
    Matrix (Fin k) (Fin a ⊕ Fin b) ℂ := of fun j s =>
  Sum.elim (fun l => Ucol l j) (fun y => if j = eC hab (Sum.inr y) then 1 else 0) s

theorem Gm_inl {a b k : ℕ} (hab : a + b = k) (Ucol : Fin a → Fin k → ℂ) (j : Fin k) (l : Fin a) :
    (Gm hab Ucol : Matrix (Fin k) (Fin a ⊕ Fin b) ℂ) j (Sum.inl l) = Ucol l j := rfl

theorem Gm_inr {a b k : ℕ} (hab : a + b = k) (Ucol : Fin a → Fin k → ℂ) (j : Fin k) (y : Fin b) :
    Gm hab Ucol j (Sum.inr y) = if j = eC hab (Sum.inr y) then 1 else 0 := rfl

theorem block_det {a b k : ℕ} (hab : a + b = k) (F : Matrix (Fin k) (Fin k) ℂ)
    (Ucol : Fin a → Fin k → ℂ) (W : Matrix (Fin a) (Fin a) ℂ)
    (hW : ∀ (x l : Fin a), ∑ j, F (eR hab (Sum.inl x)) j * Ucol l j = W x l)
    (h0 : ∀ (y : Fin b) (l : Fin a), ∑ j, F (eR hab (Sum.inr y)) j * Ucol l j = 0)
    (hD0 : ∀ y y' : Fin b, y' < y → F (eR hab (Sum.inr y)) (eC hab (Sum.inr y')) = 0)
    (hD1 : ∀ y : Fin b, F (eR hab (Sum.inr y)) (eC hab (Sum.inr y)) = I) :
    ‖F.det‖ * ‖(of fun (x l : Fin a) => Ucol l (eC hab (Sum.inl x))).det‖ = ‖W.det‖ := by
  have hmul : F.submatrix (eR hab) (eC hab) * (Gm hab Ucol).submatrix (eC hab) id
      = (F * Gm hab Ucol).submatrix (eR hab) id := by
    rw [submatrix_mul_equiv]
  have hdet := congrArg det hmul
  rw [det_mul] at hdet
  have g1 : ((Gm hab Ucol).submatrix (eC hab) id).det
      = (of fun (x l : Fin a) => Ucol l (eC hab (Sum.inl x))).det := by
    rw [det_of_inl_inr_zero]
    · have o : ((Gm hab Ucol).submatrix (eC hab) id).toBlocks₂₂ = 1 := by
        ext y y'
        show Gm hab Ucol (eC hab (Sum.inr y)) (Sum.inr y') = _
        rw [Gm_inr, Matrix.one_apply]
        simp
      rw [o, det_one, mul_one]
      rfl
    · intro x y
      show Gm hab Ucol (eC hab (Sum.inl x)) (Sum.inr y) = _
      rw [Gm_inr]
      simp
  have g2 : ((F * Gm hab Ucol).submatrix (eR hab) id).det = W.det * I ^ b := by
    rw [det_of_inr_inl_zero]
    · have o1 : ((F * Gm hab Ucol).submatrix (eR hab) id).toBlocks₁₁ = W := by
        ext x l
        show (F * Gm hab Ucol) (eR hab (Sum.inl x)) (Sum.inl l) = _
        rw [Matrix.mul_apply]
        simp only [Gm_inl]
        exact hW x l
      have o2 : ((F * Gm hab Ucol).submatrix (eR hab) id).toBlocks₂₂
          = of fun y y' : Fin b => F (eR hab (Sum.inr y)) (eC hab (Sum.inr y')) := by
        ext y y'
        show (F * Gm hab Ucol) (eR hab (Sum.inr y)) (Sum.inr y') = _
        rw [Matrix.mul_apply]
        simp only [Gm_inr]
        simp
      have hD : (of fun y y' : Fin b => F (eR hab (Sum.inr y)) (eC hab (Sum.inr y'))).det
          = I ^ b := by
        rw [det_of_upperTriangular (by intro y y' hy; exact hD0 y y' hy)]
        simp [hD1]
      rw [o1, o2, hD]
    · intro y l
      show (F * Gm hab Ucol) (eR hab (Sum.inr y)) (Sum.inl l) = _
      rw [Matrix.mul_apply]
      simp only [Gm_inl]
      exact h0 y l
  rw [g1, g2] at hdet
  have := congrArg norm hdet
  rw [norm_mul, norm_mul, norm_det_submatrix_equiv, norm_pow, norm_I, one_pow, mul_one] at this
  exact this

/-! ### Column reduction -/

theorem colred (g : ℕ) (p : ℂ) (v : Fin g → ℂ) (hv : ∀ j, v j ≠ 0) (t : ℤ) :
    (of fun (l a : Fin (g + 1)) =>
        Us p ((Fin.cons I v : Fin (g + 1) → ℂ) l) (t + 2 * ((a : ℕ) : ℤ))).det
      = Us p I t * (∏ j, (v j + (v j)⁻¹)) *
        (of fun (j a : Fin g) => v j ^ (t + 2 * ((a : ℕ) : ℤ) + 1)
          + p * (v j)⁻¹ ^ (t + 2 * ((a : ℕ) : ℤ) + 1)).det := by
  set T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := of fun (l a : Fin (g + 1)) =>
        Us p ((Fin.cons I v : Fin (g + 1) → ℂ) l) (t + 2 * ((a : ℕ) : ℤ)) with hT
  let B : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := of fun l a =>
    Fin.cases (T l 0) (fun a' => T l a'.succ + T l a'.castSucc) a
  have h1 : T.det = B.det := by
    apply det_eq_of_forall_col_eq_smul_add_pred (fun _ => -1)
    · intro i; simp [B]
    · intro i j; simp [B]
  have hs : ∀ (l : Fin (g + 1)) (a : Fin g), T l a.succ + T l a.castSucc =
      Us p ((Fin.cons I v : Fin (g + 1) → ℂ) l) (t + 2 * ((a : ℕ) : ℤ) + 2) +
        Us p ((Fin.cons I v : Fin (g + 1) → ℂ) l) (t + 2 * ((a : ℕ) : ℤ)) := by
    intro l a
    simp only [hT, of_apply, Fin.val_succ, Fin.coe_castSucc]
    congr 2
    push_cast
    ring
  have hB0 : ∀ a : Fin g, B 0 a.succ = 0 := by
    intro a
    simp only [B, of_apply, Fin.cases_succ]
    rw [hs, Fin.cons_zero, Us_add p I I_ne_zero, inv_I]
    ring
  have hB00 : B 0 0 = Us p I t := by
    simp [B, hT]
  have hBs : B.submatrix Fin.succ Fin.succ = of fun (j a : Fin g) => (v j + (v j)⁻¹) *
      (v j ^ (t + 2 * ((a : ℕ) : ℤ) + 1) + p * (v j)⁻¹ ^ (t + 2 * ((a : ℕ) : ℤ) + 1)) := by
    ext j a
    simp only [B, of_apply, submatrix_apply, Fin.cases_succ]
    rw [hs, Fin.cons_succ, Us_add p (v j) (hv j)]
  have hcol : (of fun (j a : Fin g) => (v j + (v j)⁻¹) *
      (v j ^ (t + 2 * ((a : ℕ) : ℤ) + 1) + p * (v j)⁻¹ ^ (t + 2 * ((a : ℕ) : ℤ) + 1))).det
      = (∏ j, (v j + (v j)⁻¹)) * (of fun (j a : Fin g) => v j ^ (t + 2 * ((a : ℕ) : ℤ) + 1)
          + p * (v j)⁻¹ ^ (t + 2 * ((a : ℕ) : ℤ) + 1)).det :=
    det_mul_column (fun j => v j + (v j)⁻¹) (of fun (j a : Fin g) =>
      v j ^ (t + 2 * ((a : ℕ) : ℤ) + 1) + p * (v j)⁻¹ ^ (t + 2 * ((a : ℕ) : ℤ) + 1))
  rw [h1, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, hB00,
    Fin.succAbove_zero, hBs, hcol]
  · simp only [Fin.val_zero, pow_zero, one_mul]
    ring
  · intro a _
    rw [hB0]
    ring

/-! ### The main computation -/

/-- The matrix `[U_l(t + 2a)]`. -/
noncomputable def Tc {g : ℕ} (p : ℂ) (V : Fin (g + 1) → ℂ) (t : ℤ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun l a => Us p (V l) (t + 2 * ((a : ℕ) : ℤ))

/-- The matrix `W` of the first rows of `F · G`. -/
noncomputable def Wm {g : ℕ} (T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun x l => -(if (x : ℕ) = 0 then T l 0 else 0) - I * T l (Fin.rev x)

theorem norm_det_Wm {g : ℕ} (hg : 1 ≤ g) (T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    ‖(Wm T).det‖ = ‖T.det‖ := by
  have hne : (0 : Fin (g + 1)) ≠ Fin.last g := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  obtain ⟨W0, hW0⟩ : ∃ W0 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ,
      W0 = (-I) • (Tᵀ.submatrix Fin.revPerm (Equiv.refl _)) := ⟨_, rfl⟩
  have hW0a : ∀ x l, W0 x l = -I * T l (Fin.rev x) := by
    intro x l
    rw [hW0]
    simp
  have e : Wm T = updateRow W0 0 (W0 0 + (-I) • W0 (Fin.last g)) := by
    ext x l
    by_cases hx : x = 0
    · subst hx
      rw [updateRow_self, Pi.add_apply, Pi.smul_apply, hW0a, hW0a, Fin.rev_zero, Fin.rev_last]
      simp only [Wm, of_apply, Fin.val_zero, if_true, Fin.rev_zero, smul_eq_mul]
      linear_combination (-(T l 0)) * I_sq
    · have hx' : (x : ℕ) ≠ 0 := fun h => hx (Fin.ext h)
      rw [updateRow_ne hx, hW0a]
      simp only [Wm, of_apply, if_neg hx']
      ring
  rw [e, det_updateRow_add_smul_self _ hne, hW0, det_smul, norm_mul, norm_pow, norm_neg, norm_I,
    one_pow, one_mul, norm_det_submatrix_equiv, det_transpose]

theorem main (g n : ℕ) (hg : 1 ≤ g) (hn : g + 2 ≤ n) (w v : Fin g → ℂ)
    (hw0 : ∀ j, eval (w j) (symP (g + 1)) = 0) (hw1 : ∀ j, 1 < ‖w j‖)
    (hv : ∀ j, v j ^ 2 = w j) :
    ‖chiI (g + 1) n‖ * ‖(of fun (j a : Fin g) => v j ^ bExp (g + 1) n a
        + (piS (g + 1) n : ℂ) * (v j)⁻¹ ^ bExp (g + 1) n a).det‖
      = ‖(of fun (j a : Fin g) => v j ^ (n + (g + 1) - 1 + 2 * ((a : ℕ) + 1))
        + (piS (g + 1) n : ℂ) * (v j)⁻¹ ^ (n + (g + 1) - 1 + 2 * ((a : ℕ) + 1))).det‖ := by
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = (piS (g + 1) n : ℂ) := ⟨_, rfl⟩
  rw [← hp]
  have hpp : p * p = 1 := by
    rw [hp]
    exact_mod_cast piS_sq (g + 1) n
  have hv0 : ∀ j, v j ≠ 0 := by
    intro j h0
    have := hw1 j
    rw [← hv j, h0] at this
    norm_num at this
  have hvQ : ∀ j, v j ^ (2 * g + 2) + v j ^ (2 * g) + I * v j ^ (4 * g + 2) + I = 0 := by
    intro j
    have h := hw0 j
    unfold symP at h
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X] at h
    have e1 : g + 1 - 1 = g := rfl
    have e2 : 2 * (g + 1) - 1 = 2 * g + 1 := by omega
    rw [e1, e2, ← hv j, ← pow_mul, ← pow_mul, ← pow_mul] at h
    linear_combination h
  obtain ⟨V, hV⟩ : ∃ V : Fin (g + 1) → ℂ, V = Fin.cons I v := ⟨_, rfl⟩
  have hV0 : ∀ l, V l ≠ 0 := by
    intro l
    refine Fin.cases ?_ ?_ l
    · rw [hV, Fin.cons_zero]; exact I_ne_zero
    · intro j; rw [hV, Fin.cons_succ]; exact hv0 j
  have hVQ : ∀ l, V l ^ (2 * g + 2) + V l ^ (2 * g) + I * V l ^ (4 * g + 2) + I = 0 := by
    intro l
    refine Fin.cases ?_ ?_ l
    · rw [hV, Fin.cons_zero]; exact hQ_I g
    · intro j; rw [hV, Fin.cons_succ]; exact hvQ j
  have hab : (g + 1) + ((n + (g + 1)) / 2 - (g + 1)) = (n + (g + 1)) / 2 := by omega
  have hmv := fun l => Fc_mulVec g n hn (Us p (V l))
    (fun m => by rw [← hp]; exact Us_neg _ _ hpp m) (Us_sol g _ _ (hV0 l) (hVQ l))
  have key : ∀ (l : Fin (g + 1)) (x y : ℤ), x = y → Us p (V l) x = Us p (V l) y := by
    rintro l x y rfl; rfl
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = ((n + g : ℕ) : ℤ) + 1 - 2 * (((n + (g + 1)) / 2 : ℕ) : ℤ) :=
    ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r1 : ℤ, r1 = ((n + g : ℕ) : ℤ) + 1 := ⟨_, rfl⟩
  have hblock := block_det hab (Fc g n)
    (fun l j => Us p (V l) (((n + g : ℕ) : ℤ) - 1 - 2 * ((j : ℕ) : ℤ)))
    (Wm (Tc p V r1))
    (by
      intro x l
      have h := hmv l (eR hab (Sum.inl x))
      rw [eR_inl] at h
      rw [h]
      simp only [Wm, Tc, of_apply, if_pos x.2]
      have := x.2
      congr 1
      · congr 1
        split_ifs with hx
        · apply key
          simp only [Fin.val_zero]
          omega
        · rfl
      · congr 1
        apply key
        rw [Fin.val_rev]
        omega)
    (by
      intro y l
      have h := hmv l (eR hab (Sum.inr y))
      rw [eR_inr] at h
      rw [if_neg (by omega), if_neg (by omega)] at h
      simpa using h)
    (by
      intro y y' hyy
      have := y.2
      have := y'.2
      have hlt : (y' : ℕ) < y := hyy
      rw [Fc_apply g n (by omega), eR_inr, eC_inr]
      unfold bN
      split_ifs <;> first | (exfalso; omega) | simp)
    (by
      intro y
      have := y.2
      rw [Fc_apply g n (by omega), eR_inr, eC_inr]
      unfold bN
      split_ifs <;> first | (exfalso; omega) | simp)
  have hU : (of fun (x l : Fin (g + 1)) =>
      Us p (V l) (((n + g : ℕ) : ℤ) - 1 - 2 * (((eC hab (Sum.inl x) : Fin _) : ℕ) : ℤ)))
      = (Tc p V β)ᵀ := by
    ext x l
    simp only [of_apply, transpose_apply, Tc]
    apply key
    rw [eC_inl]
    have := x.2
    omega
  rw [hU, det_transpose, norm_det_Wm hg] at hblock
  subst hV
  unfold Tc at hblock
  rw [colred g p v hv0 β, colred g p v hv0 r1] at hblock
  have n1 : ‖Us p I β‖ = 2 := by
    rw [hp]
    exact norm_Us_I g n β (by omega)
  have n2 : ‖Us p I r1‖ = 2 := by
    rw [hp]
    exact norm_Us_I g n r1 (by omega)
  have hP : (∏ j, (v j + (v j)⁻¹)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j _ h
    have h2 : v j * (v j + (v j)⁻¹) = v j ^ 2 + 1 := by
      rw [mul_add, mul_inv_cancel₀ (hv0 j)]; ring
    rw [h, mul_zero, hv j] at h2
    have hw : w j = -1 := by linear_combination -h2
    have := hw1 j
    rw [hw] at this
    norm_num at this
  have hR1 : (of fun (j a : Fin g) => v j ^ (β + 2 * ((a : ℕ) : ℤ) + 1)
      + p * (v j)⁻¹ ^ (β + 2 * ((a : ℕ) : ℤ) + 1))
      = of fun (j a : Fin g) => v j ^ bExp (g + 1) n a + p * (v j)⁻¹ ^ bExp (g + 1) n a := by
    ext j a
    simp only [of_apply]
    have e : β + 2 * ((a : ℕ) : ℤ) + 1 = ((bExp (g + 1) n a : ℕ) : ℤ) := by
      unfold bExp
      split_ifs <;> push_cast <;> omega
    rw [e, zpow_natCast, zpow_natCast]
  have hR2 : (of fun (j a : Fin g) => v j ^ (r1 + 2 * ((a : ℕ) : ℤ) + 1)
      + p * (v j)⁻¹ ^ (r1 + 2 * ((a : ℕ) : ℤ) + 1))
      = of fun (j a : Fin g) => v j ^ (n + (g + 1) - 1 + 2 * ((a : ℕ) + 1))
        + p * (v j)⁻¹ ^ (n + (g + 1) - 1 + 2 * ((a : ℕ) + 1)) := by
    ext j a
    simp only [of_apply]
    have e : r1 + 2 * ((a : ℕ) : ℤ) + 1 = ((n + (g + 1) - 1 + 2 * ((a : ℕ) + 1) : ℕ) : ℤ) := by
      omega
    rw [e, zpow_natCast, zpow_natCast]
  rw [hR1, hR2, norm_mul, norm_mul, norm_mul, norm_mul, n1, n2, ← chiI_eq] at hblock
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 hP))
  linear_combination hblock

end LDet

theorem sChi_eq (h n : ℕ) : (sChi h n : ℝ) = ‖chiI h n‖ ^ 2 := by
  unfold sChi chiI
  have h1 : ((Zsqrtd.norm (evG (chi h n))).natAbs : ℤ) = Zsqrtd.norm (evG (chi h n)) :=
    Int.natAbs_of_nonneg (GaussianInt.norm_nonneg _)
  have h2 : (((Zsqrtd.norm (evG (chi h n))).natAbs : ℕ) : ℝ)
      = ((Zsqrtd.norm (evG (chi h n)) : ℤ) : ℝ) := by
    rw [← h1]; simp
  rw [h2, GaussianInt.intCast_real_norm, toComplex_evG, Complex.normSq_eq_norm_sq]

theorem det_formula (h n : ℕ) (hh : 2 ≤ h) (hn : h + 1 ≤ n) (w v : Fin (h - 1) → ℂ)
    (hw : symP h = C Complex.I * (X + 1) * ∏ j, ((X - C (w j)) * (X - C (w j)⁻¹)))
    (hinj : Function.Injective w) (hw1 : ∀ j, 1 < ‖w j‖) (hv : ∀ j, v j ^ 2 = w j) :
    ‖chiI h n‖ * ‖(vMat h n v (bExp h n)).det‖
      = ‖(vMat h n v (fun a => n + h - 1 + 2 * (a + 1))).det‖ := by
  obtain ⟨g, rfl⟩ : ∃ g, h = g + 1 := ⟨h - 1, by omega⟩
  have hw0 : ∀ j, eval (w j) (symP (g + 1)) = 0 := by
    intro j
    rw [hw, eval_mul, eval_prod]
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  exact LDet.main g n (by omega) (by omega) w v hw0 hw1 hv

end QPillow
