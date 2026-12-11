/-
Tong's divisibility conjecture for Aztec pillows, from the product formula:
if `m + 3 ∣ n + 3` then `#AP_m ∣ #AP_n`.
-/
import Mathebeweise.Pillow.Propp

open Polynomial Finset

namespace Pillow

/-- The product formula at `t = 1`. -/
lemma pow_eq_prod (n : ℕ) (hn : 1 ≤ n) :
    (numTilings n : ℂ) ^ (n + 3) = ∏ T ∈ triples (n + 3), (1 + SS (n + 3) T) := by
  have hpf := congrArg (Polynomial.eval (1 : ℂ)) (product_formula n hn)
  simp only [eval_pow, eval_prod, eval_add, eval_one, eval_mul, eval_C, eval_X, one_pow, mul_one,
    eval_map] at hpf
  have hZ : eval₂ (Int.castRingHom ℂ) 1 (Zpoly n) = (numTilings n : ℂ) := by
    have := congrArg (Int.castRingHom ℂ) (eval_one_Zpoly n)
    rw [← Polynomial.eval₂_at_one] at this
    simpa using this
  rw [hZ] at hpf
  exact hpf

/-- Embedding of `ℤ/M` into `ℤ/(dM)`: `a ↦ d a + r`. -/
def emb (d r : ℕ) (T : Finset ℕ) : Finset ℕ := T.image fun a => d * a + r

private lemma emb_fun_inj (d r : ℕ) (hd : 0 < d) : Function.Injective fun a : ℕ => d * a + r := by
  intro a b h
  have h' : d * a = d * b := by simpa using h
  exact Nat.eq_of_mul_eq_mul_left hd h'

private lemma zeta_pow_scale (d M : ℕ) (hd : 0 < d) : zeta (d * M) ^ d = zeta M := by
  rw [zeta, zeta, ← Complex.exp_nat_mul]
  congr 1
  have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

private lemma zeta_pow_self (N : ℕ) : zeta N ^ N = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · simp
  · exact (Complex.isPrimitiveRoot_exp N h.ne').pow_eq_one

private lemma zeta_ne_zero' (N : ℕ) : zeta N ≠ 0 := Complex.exp_ne_zero _

private lemma Ssum_emb (d M r : ℕ) (hd : 0 < d) (T : Finset ℕ) :
    Ssum (d * M) (emb d r T) = zeta (d * M) ^ r * Ssum M T := by
  unfold Ssum emb
  rw [sum_image (fun a _ b _ h => emb_fun_inj d r hd h), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_add, pow_mul, zeta_pow_scale d M hd, mul_comm]

private lemma Ssum'_emb (d M r : ℕ) (hd : 0 < d) (T : Finset ℕ) :
    Ssum' (d * M) (emb d r T) = (zeta (d * M))⁻¹ ^ r * Ssum' M T := by
  unfold Ssum' emb
  rw [sum_image (fun a _ b _ h => emb_fun_inj d r hd h), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [pow_add, pow_mul, inv_pow, zeta_pow_scale d M hd, mul_comm, inv_pow, inv_pow]

private lemma SS_emb (d M r : ℕ) (hd : 0 < d) (T : Finset ℕ) :
    SS (d * M) (emb d r T) = SS M T := by
  unfold SS
  rw [Ssum_emb d M r hd, Ssum'_emb d M r hd]
  have h : zeta (d * M) ^ r * (zeta (d * M))⁻¹ ^ r = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (zeta_ne_zero' _), one_pow]
  calc zeta (d * M) ^ r * Ssum M T * ((zeta (d * M))⁻¹ ^ r * Ssum' M T)
      = (zeta (d * M) ^ r * (zeta (d * M))⁻¹ ^ r) * (Ssum M T * Ssum' M T) := by ring
    _ = Ssum M T * Ssum' M T := by rw [h, one_mul]

private lemma emb_mem (d M r : ℕ) (hd : 0 < d) (hr : r < d) (T : Finset ℕ) (hT : T ∈ triples M) :
    emb d r T ∈ triples (d * M) := by
  unfold triples at hT ⊢
  rw [mem_powersetCard] at hT ⊢
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    have ha' := mem_range.mp (hT.1 ha)
    rw [mem_range]
    calc d * a + r < d * a + d := by omega
      _ = d * (a + 1) := by ring
      _ ≤ d * M := Nat.mul_le_mul_left d ha'
  · unfold emb
    rw [card_image_of_injective _ (emb_fun_inj d r hd), hT.2]

private lemma emb_injOn (d M : ℕ) (hd : 0 < d) :
    Set.InjOn (fun p : ℕ × Finset ℕ => emb d p.1 p.2)
      ((range d ×ˢ triples M : Finset (ℕ × Finset ℕ)) : Set (ℕ × Finset ℕ)) := by
  rintro ⟨r, T⟩ hp ⟨r', T'⟩ hp' h
  rw [mem_coe, mem_product] at hp hp'
  simp only at hp hp' h
  have hr := mem_range.mp hp.1
  have hr' := mem_range.mp hp'.1
  have hcard : T.card = 3 := (mem_powersetCard.mp hp.2).2
  have hne : T.Nonempty := by
    rw [← card_pos, hcard]; norm_num
  obtain ⟨a, ha⟩ := hne
  have hmem : d * a + r ∈ emb d r' T' := by
    rw [← h]; exact mem_image_of_mem _ ha
  obtain ⟨a', _, ha'⟩ := mem_image.mp hmem
  have hrr : r = r' := by
    have e := congrArg (· % d) ha'
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at e
    exact e.symm
  subst hrr
  have : T = T' := Finset.image_injective (emb_fun_inj d r hd) h
  rw [this]

private lemma isIntegral_factor (N : ℕ) (hN : 0 < N) (T : Finset ℕ) :
    IsIntegral ℤ (1 + SS N T) := by
  have hz : IsIntegral ℤ (zeta N) :=
    IsIntegral.of_pow hN (by rw [zeta_pow_self]; exact isIntegral_one)
  have hz' : IsIntegral ℤ (zeta N)⁻¹ :=
    IsIntegral.of_pow hN (by rw [inv_pow, zeta_pow_self, inv_one]; exact isIntegral_one)
  refine isIntegral_one.add (IsIntegral.mul ?_ ?_)
  · exact IsIntegral.sum _ fun a _ => hz.pow a
  · exact IsIntegral.sum _ fun a _ => hz'.pow a

private lemma key (M d a b : ℕ) (hM : 0 < M) (hd : 0 < d)
    (ha : (a : ℂ) ^ M = ∏ T ∈ triples M, (1 + SS M T))
    (hb : (b : ℂ) ^ (d * M) = ∏ T ∈ triples (d * M), (1 + SS (d * M) T)) : a ∣ b := by
  classical
  have hN : 0 < d * M := Nat.mul_pos hd hM
  set U : Finset (Finset ℕ) :=
    (range d ×ˢ triples M).image (fun p : ℕ × Finset ℕ => emb d p.1 p.2) with hU
  have hsub : U ⊆ triples (d * M) := by
    intro S hS
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hS
    rw [mem_product] at hp
    exact emb_mem d M p.1 hd (mem_range.mp hp.1) p.2 hp.2
  have hUprod : ∏ S ∈ U, (1 + SS (d * M) S) = (a : ℂ) ^ (d * M) := by
    rw [hU, prod_image (emb_injOn d M hd), prod_product]
    have : ∀ r ∈ range d, ∏ T ∈ triples M, (1 + SS (d * M) (emb d r T)) = (a : ℂ) ^ M := by
      intro r _
      rw [ha]
      exact prod_congr rfl fun T _ => by rw [SS_emb d M r hd]
    rw [prod_congr rfl this, prod_const, card_range, ← pow_mul, mul_comm]
  set R : ℂ := ∏ S ∈ triples (d * M) \ U, (1 + SS (d * M) S) with hR
  have hRint : IsIntegral ℤ R := IsIntegral.prod _ fun S _ => isIntegral_factor _ hN S
  have hsplit : (b : ℂ) ^ (d * M) = R * (a : ℂ) ^ (d * M) := by
    rw [hb, ← hUprod, hR, prod_sdiff hsub]
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have : (b : ℂ) ^ (d * M) = 0 := by
      rw [hsplit]; simp [hN.ne']
    have hb0 : (b : ℂ) = 0 := pow_eq_zero_iff hN.ne' |>.mp this
    have : b = 0 := by exact_mod_cast hb0
    rw [this]
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  set q : ℚ := (b : ℚ) / a with hq
  have hqC : ((q : ℚ) : ℂ) ^ (d * M) = R := by
    rw [hq]; push_cast
    rw [div_pow, hsplit, mul_div_assoc, div_self (pow_ne_zero _ haC), mul_one]
  have hqint : IsIntegral ℤ ((q : ℚ) : ℂ) := IsIntegral.of_pow hN (by rw [hqC]; exact hRint)
  have hqint' : IsIntegral ℤ q :=
    isIntegral_algebraMap_iff.mp (show IsIntegral ℤ (algebraMap ℚ ℂ q) from hqint)
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint'
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hbk : (b : ℚ) = (k : ℚ) * a := by
    have : (k : ℚ) = (b : ℚ) / a := by rw [← hq, ← hk]; rfl
    rw [this, div_mul_cancel₀ _ haQ]
  have hZ : (b : ℤ) = k * (a : ℤ) := by exact_mod_cast hbk
  exact Int.natCast_dvd_natCast.mp ⟨k, by rw [hZ, mul_comm]⟩

/-- **Tong's divisibility conjecture**: if `m + 3` divides `n + 3`, then the number of domino
tilings of the Aztec pillow of order `m` divides that of order `n`. -/
theorem tong (m n : ℕ) (h : (m + 3) ∣ (n + 3)) : numTilings m ∣ numTilings n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [numTilings_zero]; exact one_dvd _
  obtain ⟨d, hd⟩ := h
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h0
    · omega
    · exact h0
  have hn : 1 ≤ n := by
    have : m + 3 ≤ (m + 3) * d := Nat.le_mul_of_pos_right _ hd0
    omega
  have ha := pow_eq_prod m hm
  have hb := pow_eq_prod n hn
  have hd' : n + 3 = d * (m + 3) := by rw [hd, mul_comm]
  rw [hd'] at hb
  exact key (m + 3) d _ _ (by omega) hd0 ha hb

end Pillow
