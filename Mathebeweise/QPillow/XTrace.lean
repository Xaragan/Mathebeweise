/-
Module XT: the dimension formula (Lemma 5.1 of `pillow/q-Kissen-Hanusa-exakt.md`, both eigenvalues).

Proof: induction on the dimension of a submodule `W` stable under `R`, `T`, `T'`.  If `(T - 1) W ≠ W`
pass to `(T - 1) W` (with `τ₁` replaced by `-τ₁`), likewise for `-T`; if `T - 1` and `T + 1` are both
bijective on `W`, then `T - T'` is injective on `W` and anticommutes with `R`.
-/
import Mathlib

namespace QPillow

namespace XTrace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Eigenspace, as a kernel. -/
def eig (f : V →ₗ[ℂ] V) (c : ℂ) : Submodule ℂ V := LinearMap.ker (f - c • LinearMap.id)

theorem mem_eig {f : V →ₗ[ℂ] V} {c : ℂ} {v : V} : v ∈ eig f c ↔ f v = c • v := by
  simp [eig, sub_eq_zero]

theorem ker_sub_id (T : V →ₗ[ℂ] V) : LinearMap.ker (T - LinearMap.id) = eig T 1 := by
  ext v; simp [mem_eig, sub_eq_zero]

theorem ker_neg_sub_id (T : V →ₗ[ℂ] V) : LinearMap.ker (-T - LinearMap.id) = eig T (-1) := by
  ext v
  rw [LinearMap.mem_ker, mem_eig, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.id_apply,
    neg_one_smul]
  constructor <;> intro h <;> linear_combination (norm := module) (-1 : ℂ) • h

/-- Rank-nullity on a submodule. -/
theorem finrank_map_add [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) (W : Submodule ℂ V) :
    Module.finrank ℂ (W.map f) + Module.finrank ℂ ↥(W ⊓ LinearMap.ker f) = Module.finrank ℂ W := by
  have h := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h]; congr 1
  rw [← Submodule.finrank_map_subtype_eq W, Submodule.map_comap_subtype]

theorem inf_ker_eq_bot [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) (W : Submodule ℂ V) (h : W.map f = W) :
    W ⊓ LinearMap.ker f = ⊥ := by
  have := finrank_map_add f W
  rw [h] at this
  exact Submodule.finrank_eq_zero.1 (by omega)

/-- An `R`-stable subspace splits into the two eigenspaces of the involution `R`. -/
theorem finrank_split [FiniteDimensional ℂ V] (R : V →ₗ[ℂ] V) (RR : ∀ v, R (R v) = v) (U : Submodule ℂ V)
    (hU : ∀ v ∈ U, R v ∈ U) :
    Module.finrank ℂ ↥(U ⊓ eig R 1) + Module.finrank ℂ ↥(U ⊓ eig R (-1)) = Module.finrank ℂ U := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ eig R 1) (U ⊓ eig R (-1))
  have h1 : (U ⊓ eig R 1) ⊓ (U ⊓ eig R (-1)) = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    rw [SetLike.mem_coe, mem_eig] at h1 h2
    rw [Submodule.mem_bot]
    have : (2 : ℂ) • v = 0 := by linear_combination (norm := module) h2 - h1
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have h2 : (U ⊓ eig R 1) ⊔ (U ⊓ eig R (-1)) = U := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    intro v hv
    have e : v = (1 / 2 : ℂ) • (v + R v) + (1 / 2 : ℂ) • (v - R v) := by module
    rw [e]
    refine Submodule.add_mem_sup
      ⟨U.smul_mem _ (U.add_mem hv (hU v hv)), mem_eig.2 ?_⟩
      ⟨U.smul_mem _ (U.sub_mem hv (hU v hv)), mem_eig.2 ?_⟩
    · rw [map_smul, map_add, RR]; module
    · rw [map_smul, map_sub, RR]; module
  rw [h1, h2, finrank_bot, add_zero] at h
  exact h.symm

/-- The hypotheses, relative to a submodule `W`. -/
structure Data (R T T' : V →ₗ[ℂ] V) (W : Submodule ℂ V) (τ₁ τ₂ : ℤ) : Prop where
  RR : ∀ v, R (R v) = v
  T'T : ∀ v, T' (T v) = v
  TT' : ∀ v, T (T' v) = v
  RT : ∀ v, R (T v) = T' (R v)
  h1 : τ₁ = 1 ∨ τ₁ = -1
  h2 : τ₂ = 1 ∨ τ₂ = -1
  RW : ∀ v ∈ W, R v ∈ W
  TW : ∀ v ∈ W, T v ∈ W
  T'W : ∀ v ∈ W, T' v ∈ W
  p1 : ∀ v ∈ W, ∃ w ∈ W, R v - (τ₁ : ℂ) • v = T w - w
  p2 : ∀ v ∈ W, ∃ w ∈ W, R v - (τ₂ : ℂ) • v = T w + w

/-- The claim, relative to a submodule `W`. -/
def Formula (R T : V →ₗ[ℂ] V) (W : Submodule ℂ V) (τ₁ τ₂ : ℤ) : Prop :=
  (Module.finrank ℂ ↥(W ⊓ eig R 1) : ℤ) - Module.finrank ℂ ↥(W ⊓ eig R (-1))
    = τ₁ * Module.finrank ℂ ↥(W ⊓ eig T 1 ⊓ eig R (τ₁ : ℂ))
      + τ₂ * Module.finrank ℂ ↥(W ⊓ eig T (-1) ⊓ eig R (τ₂ : ℂ))

variable {R T T' : V →ₗ[ℂ] V} {W : Submodule ℂ V} {τ₁ τ₂ : ℤ}

theorem Data.RT' (d : Data R T T' W τ₁ τ₂) (v : V) : R (T' v) = T (R v) := by
  rw [← d.TT' (R (T' v)), ← d.RT, d.TT']

theorem Data.neg (d : Data R T T' W τ₁ τ₂) : Data R (-T) (-T') W τ₂ τ₁ where
  RR := d.RR
  T'T := fun v => by simp [d.T'T]
  TT' := fun v => by simp [d.TT']
  RT := fun v => by simp [d.RT]
  h1 := d.h2
  h2 := d.h1
  RW := d.RW
  TW := fun v hv => by simpa using W.neg_mem (d.TW v hv)
  T'W := fun v hv => by simpa using W.neg_mem (d.T'W v hv)
  p1 := fun v hv => by
    obtain ⟨w, hw, e⟩ := d.p2 v hv
    exact ⟨-w, W.neg_mem hw, by rw [e, LinearMap.neg_apply, map_neg, neg_neg, sub_neg_eq_add]⟩
  p2 := fun v hv => by
    obtain ⟨w, hw, e⟩ := d.p1 v hv
    exact ⟨-w, W.neg_mem hw, by rw [e, LinearMap.neg_apply, map_neg, neg_neg, sub_eq_add_neg]⟩

theorem Formula.of_neg (h : Formula R (-T) W τ₂ τ₁) : Formula R T W τ₁ τ₂ := by
  have e1 : eig (-T) 1 = eig T (-1) := by rw [← ker_neg_sub_id, eig, one_smul]
  have e2 : eig (-T) (-1) = eig T 1 := by
    ext v; simp [mem_eig]
  unfold Formula at h ⊢
  rw [e1, e2] at h
  rw [h, add_comm]

theorem Data.map_le (d : Data R T T' W τ₁ τ₂) : W.map (T - LinearMap.id) ≤ W := by
  rintro _ ⟨w, hw, rfl⟩
  exact W.sub_mem (d.TW w hw) hw

theorem Data.map (d : Data R T T' W τ₁ τ₂) :
    Data R T T' (W.map (T - LinearMap.id)) (-τ₁) τ₂ where
  RR := d.RR
  T'T := d.T'T
  TT' := d.TT'
  RT := d.RT
  h1 := by rcases d.h1 with h | h <;> simp [h]
  h2 := d.h2
  RW := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨-(T' (R w)), W.neg_mem (d.T'W _ (d.RW _ hw)), ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_neg, map_sub, d.TT', d.RT]
    abel
  TW := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨T w, d.TW _ hw, by simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]⟩
  T'W := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨T' w, d.T'W _ hw, by
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, d.TT', d.T'T]⟩
  p1 := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, e⟩ := d.p1 v hv
    have eR : R v = (τ₁ : ℂ) • v + T u - u := by linear_combination (norm := module) e
    refine ⟨(T - LinearMap.id : V →ₗ[ℂ] V) (T' ((τ₁ : ℂ) • v - u)),
      ⟨_, d.T'W _ (W.sub_mem (W.smul_mem _ hv) hu), rfl⟩, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, map_smul, d.RT, d.TT', eR, map_add,
      d.T'T, Int.cast_neg]
    module
  p2 := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, e⟩ := d.p2 v hv
    have eR : R v = (τ₂ : ℂ) • v + T u + u := by linear_combination (norm := module) e
    refine ⟨(T - LinearMap.id : V →ₗ[ℂ] V) (T' (-((τ₂ : ℂ) • v) - u)),
      ⟨_, d.T'W _ (W.sub_mem (W.neg_mem (W.smul_mem _ hv)) hu), rfl⟩, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, map_smul, d.RT, d.TT', eR, map_add,
      d.T'T, map_neg]
    module

theorem Data.eig_le_map (d : Data R T T' W τ₁ τ₂) :
    W ⊓ eig R (-(τ₁ : ℂ)) ≤ W.map (T - LinearMap.id) := by
  rintro v ⟨hv, hR⟩
  rw [SetLike.mem_coe, mem_eig] at hR
  obtain ⟨u, hu, e⟩ := d.p1 v hv
  rcases d.h1 with h | h
  · subst h
    simp only [Int.cast_one] at e hR
    refine ⟨(-1 / 2 : ℂ) • u, W.smul_mem _ hu, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul]
    linear_combination (norm := module) (1 / 2 : ℂ) • e - (1 / 2 : ℂ) • hR
  · subst h
    simp only [Int.cast_neg, Int.cast_one] at e hR
    refine ⟨(1 / 2 : ℂ) • u, W.smul_mem _ hu, ?_⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul]
    linear_combination (norm := module) (-1 / 2 : ℂ) • e + (1 / 2 : ℂ) • hR

theorem eigT_le_map (T : V →ₗ[ℂ] V) (W : Submodule ℂ V) :
    W ⊓ eig T (-1) ≤ W.map (T - LinearMap.id) := by
  rintro v ⟨hv, hT⟩
  rw [SetLike.mem_coe, mem_eig] at hT
  refine ⟨(-1 / 2 : ℂ) • v, W.smul_mem _ hv, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_smul, hT]
  module

theorem Data.kerT_stable (d : Data R T T' W τ₁ τ₂) :
    ∀ v ∈ W ⊓ eig T 1, R v ∈ W ⊓ eig T 1 := by
  rintro v ⟨hv, hT⟩
  rw [SetLike.mem_coe, mem_eig, one_smul] at hT
  refine ⟨d.RW v hv, ?_⟩
  rw [SetLike.mem_coe, mem_eig, one_smul, ← d.RT']
  have : T' v = v := by rw [← hT, d.T'T, hT]
  rw [this]

/-- The induction step: from `(T - 1) W` to `W`. -/
theorem step [FiniteDimensional ℂ V] (d : Data R T T' W τ₁ τ₂)
    (hF : Formula R T (W.map (T - LinearMap.id)) (-τ₁) τ₂) : Formula R T W τ₁ τ₂ := by
  have hle := d.map_le
  have d' := d.map
  have A1 := finrank_split R d.RR W d.RW
  have A2 := finrank_split R d.RR _ d'.RW
  have B := finrank_map_add (T - LinearMap.id) W
  rw [ker_sub_id] at B
  have C := finrank_split R d.RR _ d.kerT_stable
  have E : W.map (T - LinearMap.id) ⊓ eig T (-1) ⊓ eig R (τ₂ : ℂ)
      = W ⊓ eig T (-1) ⊓ eig R (τ₂ : ℂ) :=
    le_antisymm (inf_le_inf_right _ (inf_le_inf_right _ hle))
      (inf_le_inf_right _ (le_inf (eigT_le_map T W) inf_le_right))
  have F : ∀ c : ℂ, W ⊓ eig R c ≤ W.map (T - LinearMap.id) →
      (W.map (T - LinearMap.id) ⊓ eig R c = W ⊓ eig R c ∧
       W.map (T - LinearMap.id) ⊓ eig T 1 ⊓ eig R c = W ⊓ eig T 1 ⊓ eig R c) := by
    intro c F0
    refine ⟨le_antisymm (inf_le_inf_right _ hle) (le_inf F0 inf_le_right),
      le_antisymm (inf_le_inf_right _ (inf_le_inf_right _ hle)) ?_⟩
    rintro v ⟨⟨hW, hT⟩, hR⟩
    exact ⟨⟨F0 ⟨hW, hR⟩, hT⟩, hR⟩
  unfold Formula at hF ⊢
  rw [E] at hF
  have F0 := d.eig_le_map
  rcases d.h1 with h | h
  · subst h
    simp only [Int.cast_one] at F0
    rw [show ((-1 : ℤ) : ℂ) = -1 by simp] at hF
    rw [show ((1 : ℤ) : ℂ) = 1 by simp]
    obtain ⟨F1, F2⟩ := F _ F0
    rw [F1] at A2 hF
    rw [F2] at hF
    linarith
  · subst h
    simp only [Int.cast_neg, Int.cast_one, neg_neg] at F0
    rw [show ((- -1 : ℤ) : ℂ) = 1 by simp] at hF
    rw [show ((-1 : ℤ) : ℂ) = -1 by simp]
    obtain ⟨F1, F2⟩ := F _ F0
    rw [F1] at A2 hF
    rw [F2] at hF
    linarith

/-- The base case: `T - 1` and `T + 1` are bijective on `W`. -/
theorem base [FiniteDimensional ℂ V] (d : Data R T T' W τ₁ τ₂) (hA : W.map (T - LinearMap.id) = W)
    (hB : W.map (-T - LinearMap.id) = W) : Formula R T W τ₁ τ₂ := by
  have kA := inf_ker_eq_bot _ _ hA
  have kB := inf_ker_eq_bot _ _ hB
  rw [ker_sub_id] at kA
  rw [ker_neg_sub_id] at kB
  have inj : ∀ v ∈ W, (T - T') v = 0 → v = 0 := by
    intro v hv h0
    rw [LinearMap.sub_apply, sub_eq_zero] at h0
    have hx : T v + v ∈ W ⊓ eig T 1 := by
      refine ⟨W.add_mem (d.TW v hv) hv, ?_⟩
      rw [SetLike.mem_coe, mem_eig, map_add, one_smul]
      nth_rewrite 1 [h0]
      rw [d.TT', add_comm]
    rw [kA, Submodule.mem_bot] at hx
    have hv' : v ∈ W ⊓ eig T (-1) := by
      refine ⟨hv, ?_⟩
      rw [SetLike.mem_coe, mem_eig, neg_one_smul]
      exact eq_neg_of_add_eq_zero_left hx
    rwa [kB, Submodule.mem_bot] at hv'
  have key : ∀ c : ℂ, Module.finrank ℂ ↥(W ⊓ eig R c) ≤ Module.finrank ℂ ↥(W ⊓ eig R (-c)) := by
    intro c
    have h := finrank_map_add (T - T') (W ⊓ eig R c)
    have hk : (W ⊓ eig R c) ⊓ LinearMap.ker (T - T') = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨⟨hv, _⟩, h0⟩
      exact (Submodule.mem_bot ℂ).2 (inj v hv h0)
    rw [hk, finrank_bot, add_zero] at h
    rw [← h]
    apply Submodule.finrank_mono
    rintro _ ⟨v, ⟨hv, hR⟩, rfl⟩
    rw [SetLike.mem_coe, mem_eig] at hR
    refine ⟨W.sub_mem (d.TW v hv) (d.T'W v hv), ?_⟩
    rw [SetLike.mem_coe, mem_eig]
    simp only [LinearMap.sub_apply, map_sub, d.RT, d.RT', hR, map_smul]
    module
  have k1 := key 1
  have k2 := key (-1)
  rw [neg_neg] at k2
  unfold Formula
  rw [kA, kB, bot_inf_eq, bot_inf_eq, finrank_bot]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  omega

theorem main [FiniteDimensional ℂ V] : ∀ (n : ℕ) (R T T' : V →ₗ[ℂ] V) (W : Submodule ℂ V) (τ₁ τ₂ : ℤ),
    Data R T T' W τ₁ τ₂ → Module.finrank ℂ W = n → Formula R T W τ₁ τ₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro R T T' W τ₁ τ₂ d hn
    by_cases hA : W.map (T - LinearMap.id) = W
    · by_cases hB : W.map (-T - LinearMap.id) = W
      · exact base d hA hB
      · have dn := d.neg
        have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne dn.map_le hB)
        rw [hn] at lt
        exact Formula.of_neg (step dn (ih _ lt R (-T) (-T') _ (-τ₂) τ₁ dn.map rfl))
    · have lt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne d.map_le hA)
      rw [hn] at lt
      exact step d (ih _ lt R T T' _ (-τ₁) τ₂ d.map rfl)

end XTrace

/-- Lemma 5.1 for the eigenvalues `1` and `-1` together, in terms of dimensions. -/
theorem dim_formula {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R T T' : V →ₗ[ℂ] V) (hR : R ∘ₗ R = LinearMap.id)
    (hT : T' ∘ₗ T = LinearMap.id) (hT' : T ∘ₗ T' = LinearMap.id)
    (hRT : R ∘ₗ T ∘ₗ R = T')
    (τ₁ τ₂ : ℤ) (h1 : τ₁ = 1 ∨ τ₁ = -1) (h2 : τ₂ = 1 ∨ τ₂ = -1)
    (p1 : ∀ v, ∃ w, R v - (τ₁ : ℂ) • v = T w - w)
    (p2 : ∀ v, ∃ w, R v - (τ₂ : ℂ) • v = T w + w) :
    (Module.finrank ℂ (LinearMap.ker (R - LinearMap.id)) : ℤ)
        - Module.finrank ℂ (LinearMap.ker (R + LinearMap.id))
      = τ₁ * Module.finrank ℂ
            ↥(LinearMap.ker (T - LinearMap.id) ⊓ LinearMap.ker (R - (τ₁ : ℂ) • LinearMap.id))
        + τ₂ * Module.finrank ℂ
            ↥(LinearMap.ker (T + LinearMap.id) ⊓ LinearMap.ker (R - (τ₂ : ℂ) • LinearMap.id)) := by
  have RR : ∀ v, R (R v) = v := fun v => LinearMap.congr_fun hR v
  have d : XTrace.Data R T T' ⊤ τ₁ τ₂ :=
    { RR := RR
      T'T := fun v => LinearMap.congr_fun hT v
      TT' := fun v => LinearMap.congr_fun hT' v
      RT := fun v => by
        have := LinearMap.congr_fun hRT (R v)
        simp only [LinearMap.comp_apply, RR] at this
        exact this
      h1 := h1
      h2 := h2
      RW := fun _ _ => Submodule.mem_top
      TW := fun _ _ => Submodule.mem_top
      T'W := fun _ _ => Submodule.mem_top
      p1 := fun v _ => let ⟨w, hw⟩ := p1 v; ⟨w, Submodule.mem_top, hw⟩
      p2 := fun v _ => let ⟨w, hw⟩ := p2 v; ⟨w, Submodule.mem_top, hw⟩ }
  have h := XTrace.main _ R T T' ⊤ τ₁ τ₂ d rfl
  unfold XTrace.Formula at h
  have e1 : LinearMap.ker (R - LinearMap.id) = ⊤ ⊓ XTrace.eig R 1 := by
    rw [top_inf_eq, XTrace.ker_sub_id]
  have e2 : LinearMap.ker (R + LinearMap.id) = ⊤ ⊓ XTrace.eig R (-1) := by
    ext v; simp [XTrace.mem_eig, add_eq_zero_iff_eq_neg]
  have e3 : LinearMap.ker (T - LinearMap.id) ⊓ LinearMap.ker (R - (τ₁ : ℂ) • LinearMap.id)
      = ⊤ ⊓ XTrace.eig T 1 ⊓ XTrace.eig R (τ₁ : ℂ) := by
    rw [top_inf_eq, XTrace.ker_sub_id]; rfl
  have e4 : LinearMap.ker (T + LinearMap.id) ⊓ LinearMap.ker (R - (τ₂ : ℂ) • LinearMap.id)
      = ⊤ ⊓ XTrace.eig T (-1) ⊓ XTrace.eig R (τ₂ : ℂ) := by
    ext v; simp [XTrace.mem_eig, add_eq_zero_iff_eq_neg, sub_eq_zero]
  rw [e1, e2, e3, e4]
  exact h

end QPillow
