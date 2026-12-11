/-
Module XB: the rings `Ak = ℂ[X]/(X - μ₀)^k` are self-injective; small facts about them.
-/
import Mathebeweise.QPillow.XDefs

open Polynomial

namespace QPillow

namespace XBaer

theorem dvd_of_pow_mul (μ₀ : ℂ) (k j : ℕ) (hj : j ≤ k) (P : ℂ[X])
    (h : (X - C μ₀) ^ k ∣ (X - C μ₀) ^ (k - j) * P) : (X - C μ₀) ^ j ∣ P := by
  have e : (X - C μ₀) ^ k = (X - C μ₀) ^ (k - j) * (X - C μ₀) ^ j := by
    rw [← pow_add]; congr 1; omega
  rw [e] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_sub_C_ne_zero μ₀))).1 h

theorem mk_eq_zero {μ₀ : ℂ} {k : ℕ} {P : ℂ[X]} :
    Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) P = 0 ↔ (X - C μ₀) ^ k ∣ P := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- An element killed by `x^(k-j)` is a multiple of `x^j`. -/
theorem exists_mul_of_pow_mul_eq_zero (μ₀ : ℂ) (k j : ℕ) (hj : j ≤ k) (a : Ak μ₀ k)
    (h : Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((X - C μ₀) ^ (k - j)) * a = 0) :
    ∃ b : Ak μ₀ k, a = Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((X - C μ₀) ^ j) * b := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [← map_mul, mk_eq_zero] at h
  obtain ⟨Q, rfl⟩ := dvd_of_pow_mul μ₀ k j hj P h
  exact ⟨Ideal.Quotient.mk _ Q, by rw [map_mul]⟩

theorem baer (μ₀ : ℂ) (k : ℕ) : Module.Baer (Ak μ₀ k) (Ak μ₀ k) := by
  intro I g
  have hsurj : Function.Surjective (Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k})) :=
    Ideal.Quotient.mk_surjective
  obtain ⟨d, hd⟩ : ∃ d, I.comap (Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k})) = Ideal.span {d} :=
    (IsPrincipalIdealRing.principal _).principal
  have hk : (X - C μ₀) ^ k ∈ I.comap (Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k})) := by
    rw [Ideal.mem_comap, mk_eq_zero.2 dvd_rfl]; exact I.zero_mem
  rw [hd, Ideal.mem_span_singleton] at hk
  obtain ⟨j, hj, hass⟩ := (dvd_prime_pow (prime_X_sub_C μ₀) k).1 hk
  have hI : I = Ideal.span {Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((X - C μ₀) ^ j)} := by
    rw [← Ideal.map_comap_of_surjective _ hsurj I, hd, Ideal.span_singleton_eq_span_singleton.2 hass,
      Ideal.map_span, Set.image_singleton]
  have ht : Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((X - C μ₀) ^ j) ∈ I := by
    rw [hI]; exact Ideal.mem_span_singleton_self _
  have hz : Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((X - C μ₀) ^ (k - j)) *
      g ⟨_, ht⟩ = 0 := by
    have e : Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((X - C μ₀) ^ (k - j)) •
        (⟨_, ht⟩ : I) = 0 := by
      apply Subtype.ext
      change Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((X - C μ₀) ^ (k - j)) *
        Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((X - C μ₀) ^ j) = 0
      rw [← map_mul, mk_eq_zero, ← pow_add]
      exact dvd_of_eq (by congr 1; omega)
    rw [← smul_eq_mul, ← map_smul, e, map_zero]
  obtain ⟨b, hb⟩ := exists_mul_of_pow_mul_eq_zero μ₀ k j hj _ hz
  refine ⟨LinearMap.toSpanSingleton (Ak μ₀ k) (Ak μ₀ k) b, fun x mem => ?_⟩
  have mem' := mem
  rw [hI, Ideal.mem_span_singleton'] at mem'
  obtain ⟨c, rfl⟩ := mem'
  have e : (⟨_, mem⟩ : I) = c • (⟨_, ht⟩ : I) := Subtype.ext rfl
  rw [e, map_smul, hb, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

end XBaer

/-- Extension property: `Ak` is injective as a module over itself. -/
theorem Ak_extension (μ₀ : ℂ) (k : ℕ) {Y : Type} [AddCommGroup Y] [Module (Ak μ₀ k) Y]
    (S : Submodule (Ak μ₀ k) Y) (g : S →ₗ[Ak μ₀ k] Ak μ₀ k) :
    ∃ g' : Y →ₗ[Ak μ₀ k] Ak μ₀ k, ∀ x : S, g' x = g x := by
  obtain ⟨g', hg'⟩ := (XBaer.baer μ₀ k).extension_property S.subtype S.injective_subtype g
  exact ⟨g', fun x => by rw [← hg']; rfl⟩

/-- If `p` has multiplicity `v` at `μ₀`, `p̄ · y = 0` and `(X - μ₀)^(k - v) · f = 0` in `Ak`
(`v ≤ k`), then `y · f = 0`. -/
theorem Ak_mul_eq_zero (μ₀ : ℂ) (k : ℕ) (p : ℂ[X]) (hp : p ≠ 0) (hv : p.rootMultiplicity μ₀ ≤ k)
    (y f : Ak μ₀ k)
    (hy : Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) p * y = 0)
    (hf : Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k})
        ((X - C μ₀) ^ (k - p.rootMultiplicity μ₀)) * f = 0) :
    y * f = 0 := by
  obtain ⟨u, hpu, hu⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp μ₀
  have hcop : IsCoprime ((X - C μ₀) ^ k) u :=
    ((irreducible_X_sub_C μ₀).coprime_iff_not_dvd.2 hu).pow_left
  obtain ⟨s, t, hst⟩ := hcop
  have h1 : Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) t *
      Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) u = 1 := by
    have := congrArg (Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k})) hst
    rw [map_add, map_mul, map_mul, XBaer.mk_eq_zero.2 dvd_rfl, mul_zero, zero_add, map_one] at this
    exact this
  have h2 : Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k})
      ((X - C μ₀) ^ (k - (k - p.rootMultiplicity μ₀))) * y = 0 := by
    have e : k - (k - p.rootMultiplicity μ₀) = p.rootMultiplicity μ₀ := by omega
    rw [e]
    rw [hpu, map_mul] at hy
    calc _ = Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) t *
          (Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) ((X - C μ₀) ^ p.rootMultiplicity μ₀) *
            Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}) u * y) := by
          linear_combination (exp := 1)
            -(Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k})
              ((X - C μ₀) ^ p.rootMultiplicity μ₀) * y) * h1
      _ = 0 := by rw [hy, mul_zero]
  obtain ⟨b, rfl⟩ := XBaer.exists_mul_of_pow_mul_eq_zero μ₀ k (k - p.rootMultiplicity μ₀)
    (Nat.sub_le _ _) y h2
  rw [mul_right_comm, hf, zero_mul]

end QPillow
