/-
Module A: explicit kernel vectors (Section 4 of Beweis.md).
-/
import Mathebeweise.Pillow.Common

namespace Pillow

open Finset

/-! ### The cubic of Lemma 4.1, for three nonzero numbers `x, y, z` (later `ζ^a, ζ^b, ζ^c`) -/

/-- `ρ = −S / (xyz · S')`. -/
noncomputable def rhoA (x y z : ℂ) : ℂ := -(x + y + z) / (x * y * z * (x⁻¹ + y⁻¹ + z⁻¹))

/-- `Θ = μ S² / (xyz · S')`. -/
noncomputable def thetaA (x y z μ : ℂ) : ℂ :=
  μ * (x + y + z) ^ 2 / (x * y * z * (x⁻¹ + y⁻¹ + z⁻¹))

section Alg
variable {x y z μ : ℂ}

theorem algA_ne (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hμ : μ ^ 2 * ((x + y + z) * (x⁻¹ + y⁻¹ + z⁻¹)) = 1) :
    μ ≠ 0 ∧ rhoA x y z ≠ 0 ∧ thetaA x y z μ ≠ 0 := by
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hS : x + y + z ≠ 0 := by intro h; rw [h] at hμ; simp at hμ
  have hS' : x⁻¹ + y⁻¹ + z⁻¹ ≠ 0 := by intro h; rw [h] at hμ; simp at hμ
  have hD : x * y * z * (x⁻¹ + y⁻¹ + z⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) hS'
  refine ⟨hμ0, ?_, ?_⟩
  · exact div_ne_zero (neg_ne_zero.mpr hS) hD
  · exact div_ne_zero (mul_ne_zero hμ0 (pow_ne_zero _ hS)) hD

theorem cubic_factor (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hμ : μ ^ 2 * ((x + y + z) * (x⁻¹ + y⁻¹ + z⁻¹)) = 1) (w : ℂ) :
    w ^ 3 + thetaA x y z μ / μ * w ^ 2 + thetaA x y z μ / μ * w + thetaA x y z μ ^ 2
      = (w - rhoA x y z * x) * (w - rhoA x y z * y) * (w - rhoA x y z * z) := by
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hS' : x⁻¹ + y⁻¹ + z⁻¹ ≠ 0 := by intro h; rw [h] at hμ; simp at hμ
  have hD0 : x * y * z * (x⁻¹ + y⁻¹ + z⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) hS'
  have hD : x * y + y * z + z * x = x * y * z * (x⁻¹ + y⁻¹ + z⁻¹) := by
    field_simp; ring
  have hP : x * y * z = μ ^ 2 * (x + y + z) * (x * y * z * (x⁻¹ + y⁻¹ + z⁻¹)) := by
    linear_combination (-(x * y * z)) * hμ
  unfold thetaA rhoA
  obtain ⟨D, hDdef⟩ : ∃ D, D = x * y * z * (x⁻¹ + y⁻¹ + z⁻¹) := ⟨_, rfl⟩
  rw [← hDdef] at hD0 hD hP ⊢
  have : (w - -(x + y + z) / D * x) * (w - -(x + y + z) / D * y) * (w - -(x + y + z) / D * z)
      = w ^ 3 - (-(x + y + z) / D) * (x + y + z) * w ^ 2
        + (-(x + y + z) / D) ^ 2 * (x * y + y * z + z * x) * w
        - (-(x + y + z) / D) ^ 3 * (x * y * z) := by ring
  rw [this, hD, hP]
  field_simp
  ring

end Alg

/-! ### The sequence `G` of Lemma 4.2 -/

/-- `G(M) = Σ_j d_j w_j^M`. -/
noncomputable def Gf (w1 w2 w3 : ℂ) (M : ℤ) : ℂ :=
  (w2 - w3) * w1 ^ M + (w3 - w1) * w2 ^ M + (w1 - w2) * w3 ^ M

theorem zpow_rec {μ Θ w : ℂ} (hw : w ≠ 0)
    (h : μ * Θ⁻¹ * w ^ 3 + w ^ 2 + w + μ * Θ = 0) (M : ℤ) :
    μ * Θ⁻¹ * w ^ (M + 2) + w ^ (M + 1) + w ^ M + μ * Θ * w ^ (M - 1) = 0 := by
  have e2 : w ^ (M + 2) = w ^ (M - 1) * w ^ 3 := by
    rw [← zpow_natCast w 3, ← zpow_add₀ hw]; congr 1; push_cast; ring
  have e1 : w ^ (M + 1) = w ^ (M - 1) * w ^ 2 := by
    rw [← zpow_natCast w 2, ← zpow_add₀ hw]; congr 1; push_cast; ring
  have e0 : w ^ M = w ^ (M - 1) * w := by
    rw [← zpow_add_one₀ hw]; congr 1; ring
  rw [e2, e1, e0]
  linear_combination w ^ (M - 1) * h

/-- The function `F` of Section 4 (on all of `ℤ²`). -/
noncomputable def phiF (n : ℕ) (Θ w1 w2 w3 : ℂ) (c : Cell) : ℂ :=
  Θ ^ c.2 * Gf w1 w2 w3 ((c.1 - 3 * c.2 + n + 6) / 2)

theorem mem_region {n : ℕ} {c : Cell} : c ∈ region n ↔
    -(n : ℤ) ≤ c.1 + c.2 ∧ c.1 + c.2 ≤ n ∧ -((n : ℤ) + 1) ≤ c.1 - 3 * c.2 + 2 ∧
      c.1 - 3 * c.2 + 2 ≤ n + 1 := by
  simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

/-- Theorem 4.3: `F` restricted to the pillow is a kernel function. -/
theorem isKer_phiF (n : ℕ) {μ Θ w1 w2 w3 : ℂ} (hΘ : Θ ≠ 0)
    (hrec : ∀ M : ℤ, μ * Θ⁻¹ * Gf w1 w2 w3 (M + 2) + Gf w1 w2 w3 (M + 1) + Gf w1 w2 w3 M
      + μ * Θ * Gf w1 w2 w3 (M - 1) = 0)
    (h0 : Gf w1 w2 w3 0 = 0) (h1 : Gf w1 w2 w3 1 = 0)
    (hN : Gf w1 w2 w3 ((n : ℤ) + 3) = 0) (hN1 : Gf w1 w2 w3 ((n : ℤ) + 4) = 0) :
    IsKer n μ (phiF n Θ w1 w2 w3) := by
  have key : ∀ x y : ℤ, -(n : ℤ) ≤ x + y → x + y ≤ n → (x + y - n) % 2 = 0 →
      -((n : ℤ) + 4) ≤ x - 3 * y + 2 → x - 3 * y + 2 ≤ n + 4 →
      ext0 n (phiF n Θ w1 w2 w3) (x, y)
        = Θ ^ y * Gf w1 w2 w3 ((x - 3 * y + n + 6) / 2) := by
    intro x y a1 a2 a3 a4 a5
    unfold ext0
    split_ifs with hreg
    · rfl
    · rw [mem_region] at hreg
      simp only at hreg
      have hk : (x - 3 * y + n + 6) / 2 = 0 ∨ (x - 3 * y + n + 6) / 2 = 1 ∨
          (x - 3 * y + n + 6) / 2 = (n : ℤ) + 3 ∨ (x - 3 * y + n + 6) / 2 = (n : ℤ) + 4 := by
        omega
      rcases hk with h | h | h | h <;> rw [h] <;> simp [h0, h1, hN, hN1]
  intro q hq
  obtain ⟨x, y⟩ := q
  rw [Qcells, Finset.mem_filter, mem_region] at hq
  simp only [lvl] at hq
  obtain ⟨⟨b1, b2, b3, b4⟩, b5⟩ := hq
  rw [key (x + 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
    key (x - 1) y (by omega) (by omega) (by omega) (by omega) (by omega),
    key x (y + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
    key x (y - 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
  obtain ⟨M, hM⟩ : ∃ M, M = (x - 3 * y + n + 5) / 2 := ⟨_, rfl⟩
  have e1 : (x + 1 - 3 * y + n + 6) / 2 = M + 1 := by omega
  have e2 : (x - 1 - 3 * y + n + 6) / 2 = M := by omega
  have e3 : (x - 3 * (y + 1) + n + 6) / 2 = M - 1 := by omega
  have e4 : (x - 3 * (y - 1) + n + 6) / 2 = M + 2 := by omega
  rw [e1, e2, e3, e4, zpow_add_one₀ hΘ, zpow_sub_one₀ hΘ]
  linear_combination Θ ^ y * hrec M

/-- Kernel vector in terms of `x = ζ^a`, `y = ζ^b`, `z = ζ^c`. -/
theorem exists_kernel_aux (n : ℕ) (hn : 1 ≤ n) {x y z μ : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxN : x ^ (n + 3) = 1) (hyN : y ^ (n + 3) = 1) (hzN : z ^ (n + 3) = 1)
    (hμ : μ ^ 2 * ((x + y + z) * (x⁻¹ + y⁻¹ + z⁻¹)) = 1) :
    ∃ φ : Cell → ℂ, IsKer n μ φ ∧ (∃ c ∈ Pcells n, φ c ≠ 0) ∧
      ∀ c : Cell, φ (c.1 + 3, c.2 + 1) = thetaA x y z μ * φ c := by
  obtain ⟨hμ0, hρ, hΘ⟩ := algA_ne hx hy hz hμ
  have hcub := cubic_factor hx hy hz hμ
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = rhoA x y z := ⟨_, rfl⟩
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ, Θ = thetaA x y z μ := ⟨_, rfl⟩
  rw [← hρdef] at hρ hcub
  rw [← hΘdef] at hΘ hcub ⊢
  have hroot : ∀ w, (w - ρ * x) * (w - ρ * y) * (w - ρ * z) = 0 →
      μ * Θ⁻¹ * w ^ 3 + w ^ 2 + w + μ * Θ = 0 := by
    intro w hw
    have h1 := hcub w
    rw [hw] at h1
    have h2 : μ * Θ⁻¹ * w ^ 3 + w ^ 2 + w + μ * Θ
        = μ * Θ⁻¹ * (w ^ 3 + Θ / μ * w ^ 2 + Θ / μ * w + Θ ^ 2) := by
      field_simp
    rw [h2, h1, mul_zero]
  have hw1 : ρ * x ≠ 0 := mul_ne_zero hρ hx
  have hw2 : ρ * y ≠ 0 := mul_ne_zero hρ hy
  have hw3 : ρ * z ≠ 0 := mul_ne_zero hρ hz
  have r1 := zpow_rec hw1 (hroot (ρ * x) (by simp))
  have r2 := zpow_rec hw2 (hroot (ρ * y) (by simp))
  have r3 := zpow_rec hw3 (hroot (ρ * z) (by simp))
  have hrec : ∀ M : ℤ, μ * Θ⁻¹ * Gf (ρ * x) (ρ * y) (ρ * z) (M + 2)
      + Gf (ρ * x) (ρ * y) (ρ * z) (M + 1) + Gf (ρ * x) (ρ * y) (ρ * z) M
      + μ * Θ * Gf (ρ * x) (ρ * y) (ρ * z) (M - 1) = 0 := by
    intro M
    unfold Gf
    linear_combination (ρ * y - ρ * z) * r1 M + (ρ * z - ρ * x) * r2 M + (ρ * x - ρ * y) * r3 M
  have h0 : Gf (ρ * x) (ρ * y) (ρ * z) 0 = 0 := by
    unfold Gf; simp only [zpow_zero]; ring
  have h1 : Gf (ρ * x) (ρ * y) (ρ * z) 1 = 0 := by
    unfold Gf; simp only [zpow_one]; ring
  have hcast : ((n : ℤ) + 3) = ((n + 3 : ℕ) : ℤ) := by push_cast; ring
  have p1 : (ρ * x) ^ (n + 3) = ρ ^ (n + 3) := by rw [mul_pow, hxN, mul_one]
  have p2 : (ρ * y) ^ (n + 3) = ρ ^ (n + 3) := by rw [mul_pow, hyN, mul_one]
  have p3 : (ρ * z) ^ (n + 3) = ρ ^ (n + 3) := by rw [mul_pow, hzN, mul_one]
  have hN : Gf (ρ * x) (ρ * y) (ρ * z) ((n : ℤ) + 3) = 0 := by
    unfold Gf; rw [hcast]; simp only [zpow_natCast]; rw [p1, p2, p3]; ring
  have hN1 : Gf (ρ * x) (ρ * y) (ρ * z) ((n : ℤ) + 4) = 0 := by
    have : ((n : ℤ) + 4) = ((n + 3 : ℕ) : ℤ) + 1 := by push_cast; ring
    unfold Gf
    rw [this, zpow_add_one₀ hw1, zpow_add_one₀ hw2, zpow_add_one₀ hw3]
    simp only [zpow_natCast]
    rw [p1, p2, p3]; ring
  refine ⟨phiF n Θ (ρ * x) (ρ * y) (ρ * z), isKer_phiF n hΘ hrec h0 h1 hN hN1, ?_, ?_⟩
  · refine ⟨(-(n : ℤ) + 1, 1), ?_, ?_⟩
    · rw [Pcells, Finset.mem_filter, mem_region]
      simp only [lvl]
      omega
    · show Θ ^ (1 : ℤ) * Gf (ρ * x) (ρ * y) (ρ * z) ((-(n : ℤ) + 1 - 3 * 1 + n + 6) / 2) ≠ 0
      have : (-(n : ℤ) + 1 - 3 * 1 + n + 6) / 2 = 2 := by omega
      rw [this]
      have hG : Gf (ρ * x) (ρ * y) (ρ * z) 2 = -(ρ ^ 3 * ((x - y) * (y - z) * (z - x))) := by
        unfold Gf; simp only [zpow_two]; ring
      rw [hG]
      refine mul_ne_zero (zpow_ne_zero _ hΘ) (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hρ) ?_))
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hyz))
        (sub_ne_zero.mpr (Ne.symm hxz))
  · intro c
    show Θ ^ (c.2 + 1) * Gf (ρ * x) (ρ * y) (ρ * z) ((c.1 + 3 - 3 * (c.2 + 1) + n + 6) / 2)
      = Θ * (Θ ^ c.2 * Gf (ρ * x) (ρ * y) (ρ * z) ((c.1 - 3 * c.2 + n + 6) / 2))
    have : c.1 + 3 - 3 * (c.2 + 1) + n + 6 = c.1 - 3 * c.2 + n + 6 := by ring
    rw [this, zpow_add_one₀ hΘ]
    ring

/-! ### Roots of unity and triples -/

theorem zeta_prim {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (zeta N) N :=
  Complex.isPrimitiveRoot_exp N hN

theorem zeta_ne_zero (N : ℕ) : zeta N ≠ 0 := Complex.exp_ne_zero _

theorem zeta_pow_mod {N : ℕ} (hN : N ≠ 0) (k : ℕ) : zeta N ^ (k % N) = zeta N ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k N]
  rw [pow_add, pow_mul, (zeta_prim hN).pow_eq_one, one_pow, mul_one]

theorem triple_cases {N : ℕ} {T : Finset ℕ} (hT : T ∈ triples N) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a < N ∧ b < N ∧ c < N ∧ T = {a, b, c} := by
  rw [triples, mem_powersetCard] at hT
  obtain ⟨hsub, hcard⟩ := hT
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hcard
  refine ⟨a, b, c, hab, hac, hbc, ?_, ?_, ?_, rfl⟩ <;> exact mem_range.mp (hsub (by simp))

/-- `ρ = −S / (ζ^σ S')`. -/
noncomputable def rhoT (N : ℕ) (T : Finset ℕ) : ℂ :=
  -Ssum N T / (zeta N ^ (∑ a ∈ T, a) * Ssum' N T)

section Triple
variable {N a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem Ssum_triple : Ssum N {a, b, c} = zeta N ^ a + zeta N ^ b + zeta N ^ c := by
  simp [Ssum, sum_insert, hab, hac, hbc, add_assoc]

theorem Ssum'_triple :
    Ssum' N {a, b, c} = (zeta N ^ a)⁻¹ + (zeta N ^ b)⁻¹ + (zeta N ^ c)⁻¹ := by
  simp [Ssum', sum_insert, hab, hac, hbc, add_assoc]

theorem sigma_triple :
    zeta N ^ (∑ t ∈ ({a, b, c} : Finset ℕ), t) = zeta N ^ a * zeta N ^ b * zeta N ^ c := by
  have : ∑ t ∈ ({a, b, c} : Finset ℕ), t = a + b + c := by
    simp [sum_insert, hab, hac, hbc, add_assoc]
  rw [this, pow_add, pow_add]

theorem SS_triple : SS N {a, b, c} = (zeta N ^ a + zeta N ^ b + zeta N ^ c)
    * ((zeta N ^ a)⁻¹ + (zeta N ^ b)⁻¹ + (zeta N ^ c)⁻¹) := by
  rw [SS, Ssum_triple hab hac hbc, Ssum'_triple hab hac hbc]

theorem Theta_triple (μ : ℂ) :
    Theta N {a, b, c} μ = thetaA (zeta N ^ a) (zeta N ^ b) (zeta N ^ c) μ := by
  rw [Theta, thetaA, Ssum_triple hab hac hbc, Ssum'_triple hab hac hbc,
    sigma_triple hab hac hbc]

theorem rhoT_triple :
    rhoT N {a, b, c} = rhoA (zeta N ^ a) (zeta N ^ b) (zeta N ^ c) := by
  rw [rhoT, rhoA, Ssum_triple hab hac hbc, Ssum'_triple hab hac hbc,
    sigma_triple hab hac hbc]

end Triple

/-! ### Interface theorems -/

theorem exists_kernel (n : ℕ) (hn : 1 ≤ n) (T : Finset ℕ) (hT : T ∈ triples (n + 3))
    (μ : ℂ) (hμ : μ ^ 2 * SS (n + 3) T = 1) :
    ∃ φ : Cell → ℂ, IsKer n μ φ ∧ (∃ c ∈ Pcells n, φ c ≠ 0) ∧
      ∀ c ∈ Pcells n, (c.1 + 3, c.2 + 1) ∈ Pcells n →
        φ (c.1 + 3, c.2 + 1) = Theta (n + 3) T μ * φ c := by
  have hN0 : n + 3 ≠ 0 := by omega
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, rfl⟩ := triple_cases hT
  have hpr := zeta_prim hN0
  have hz0 := zeta_ne_zero (n + 3)
  have hone : ∀ k : ℕ, (zeta (n + 3) ^ k) ^ (n + 3) = 1 := by
    intro k; rw [← pow_mul, mul_comm, pow_mul, hpr.pow_eq_one, one_pow]
  rw [SS_triple hab hac hbc] at hμ
  rw [Theta_triple hab hac hbc]
  obtain ⟨φ, h1, h2, h3⟩ := exists_kernel_aux n hn (pow_ne_zero a hz0) (pow_ne_zero b hz0)
    (pow_ne_zero c hz0) (fun h => hab (hpr.pow_inj ha hb h)) (fun h => hac (hpr.pow_inj ha hc h))
    (fun h => hbc (hpr.pow_inj hb hc h)) (hone a) (hone b) (hone c) hμ
  exact ⟨φ, h1, h2, fun c _ _ => h3 c⟩

theorem rot_injOn {N r : ℕ} {T : Finset ℕ} (hT : T ⊆ range N) :
    Set.InjOn (fun a => (a + r) % N) T := by
  intro a ha b hb h
  have ha' := mem_range.mp (hT ha)
  have hb' := mem_range.mp (hT hb)
  have h' : a + r ≡ b + r [MOD N] := h
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' r h') ha' hb'

theorem Theta_rot (N : ℕ) (hN : 3 ≤ N) (T : Finset ℕ) (hT : T ∈ triples N) (r : ℕ) (μ : ℂ) :
    Theta N (rot N r T) μ = Theta N T μ := by
  have hN0 : N ≠ 0 := by omega
  rw [triples, mem_powersetCard] at hT
  obtain ⟨hsub, hcard⟩ := hT
  have hz0 := zeta_ne_zero N
  have hu : zeta N ^ r ≠ 0 := pow_ne_zero _ hz0
  have hinj := rot_injOn (r := r) hsub
  have hS : Ssum N (rot N r T) = zeta N ^ r * Ssum N T := by
    rw [Ssum, rot, sum_image hinj, Ssum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [zeta_pow_mod hN0, pow_add, mul_comm]
  have hS' : Ssum' N (rot N r T) = (zeta N ^ r)⁻¹ * Ssum' N T := by
    rw [Ssum', rot, sum_image hinj, Ssum', mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [inv_pow, inv_pow, zeta_pow_mod hN0, pow_add, mul_inv, mul_comm]
  have hσ : zeta N ^ (∑ a ∈ rot N r T, a) = zeta N ^ (∑ a ∈ T, a) * (zeta N ^ r) ^ 3 := by
    rw [rot, sum_image hinj, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← hcard,
      ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [zeta_pow_mod hN0, pow_add]
  rw [Theta, Theta, hS, hS', hσ]
  have hσ0 : zeta N ^ (∑ a ∈ T, a) ≠ 0 := pow_ne_zero _ hz0
  by_cases h0 : Ssum' N T = 0
  · simp [h0]
  · field_simp

theorem rhoT_ne {N : ℕ} {T : Finset ℕ} (hT : T ∈ triples N) {μ : ℂ}
    (hμ : μ ^ 2 * SS N T = 1) : rhoT N T ≠ 0 := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, rfl⟩ := triple_cases hT
  have hz0 := zeta_ne_zero N
  rw [SS_triple hab hac hbc] at hμ
  rw [rhoT_triple hab hac hbc]
  exact (algA_ne (pow_ne_zero a hz0) (pow_ne_zero b hz0) (pow_ne_zero c hz0) hμ).2.1

theorem root_iff {N : ℕ} {T : Finset ℕ} (hT : T ∈ triples N) {μ : ℂ}
    (hμ : μ ^ 2 * SS N T = 1) (w : ℂ) :
    w ^ 3 + Theta N T μ / μ * w ^ 2 + Theta N T μ / μ * w + Theta N T μ ^ 2 = 0 ↔
      ∃ t ∈ T, w = rhoT N T * zeta N ^ t := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc, rfl⟩ := triple_cases hT
  have hz0 := zeta_ne_zero N
  rw [SS_triple hab hac hbc] at hμ
  rw [Theta_triple hab hac hbc, rhoT_triple hab hac hbc,
    cubic_factor (pow_ne_zero a hz0) (pow_ne_zero b hz0) (pow_ne_zero c hz0) hμ]
  simp [mul_eq_zero, sub_eq_zero, or_assoc]

theorem Theta_inj (N : ℕ) (hN : 3 ≤ N) (T T' : Finset ℕ) (hT : T ∈ triples N)
    (hT' : T' ∈ triples N) (μ : ℂ) (hμ : μ ^ 2 * SS N T = 1) (hμ' : μ ^ 2 * SS N T' = 1)
    (h : Theta N T μ = Theta N T' μ) : ∃ r, r < N ∧ T' = rot N r T := by
  have hN0 : N ≠ 0 := by omega
  have hpr := zeta_prim hN0
  have hρ' := rhoT_ne hT' hμ'
  have key : ∀ t ∈ T, ∃ t' ∈ T', rhoT N T * zeta N ^ t = rhoT N T' * zeta N ^ t' := by
    intro t ht
    have h1 := (root_iff hT hμ (rhoT N T * zeta N ^ t)).mpr ⟨t, ht, rfl⟩
    rw [h] at h1
    exact (root_iff hT' hμ' _).mp h1
  have hT2 := hT
  have hT2' := hT'
  rw [triples, mem_powersetCard] at hT2 hT2'
  obtain ⟨hsub, hcard⟩ := hT2
  obtain ⟨hsub', hcard'⟩ := hT2'
  obtain ⟨t0, ht0⟩ : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨t0', ht0', e0⟩ := key t0 ht0
  have ht0N : t0 < N := mem_range.mp (hsub ht0)
  have hr : rhoT N T = rhoT N T' * zeta N ^ ((t0' + (N - t0)) % N) := by
    rw [zeta_pow_mod hN0, pow_add]
    have h1 : zeta N ^ (N - t0) * zeta N ^ t0 = 1 := by
      rw [← pow_add, Nat.sub_add_cancel ht0N.le, hpr.pow_eq_one]
    calc rhoT N T = rhoT N T * zeta N ^ t0 * zeta N ^ (N - t0) := by
          rw [mul_assoc, mul_comm (zeta N ^ t0), h1, mul_one]
      _ = _ := by rw [e0, mul_assoc]
  refine ⟨(t0' + (N - t0)) % N, Nat.mod_lt _ (by omega), ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro u hu
    rw [rot, mem_image] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    obtain ⟨t', ht', e⟩ := key t ht
    rw [hr, mul_assoc, ← pow_add] at e
    have e' := mul_left_cancel₀ hρ' e
    have : (t + (t0' + (N - t0)) % N) % N = t' := by
      refine hpr.pow_inj (Nat.mod_lt _ (by omega)) (mem_range.mp (hsub' ht')) ?_
      rw [zeta_pow_mod hN0, add_comm]; exact e'
    rw [this]; exact ht'
  · rw [rot, card_image_of_injOn (rot_injOn hsub), hcard, hcard']

end Pillow
