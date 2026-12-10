import Mathebeweise.A403080.Defs
import Mathebeweise.A403080.Core.Scan
import Mathebeweise.A403080.Core.Build
import Mathebeweise.A403080.Core.Count

/-!
# Kern: Zählung der Partnerfunktionen mit maximal vielen Diagonalkanten
-/

namespace A403080

open _root_.A403080.Core

/-- Blaupause §5: verschiedene Parameter liefern verschiedene Matchings. -/
theorem Core.build_injective (n : ℕ) : Function.Injective (build (n := n)) := by
  intro p q hpq
  have hR : ∀ v, InR q v → InR p v := by
    intro v hv
    by_contra hn
    have hd := ((build_spec p).2 v).2 hn
    rw [hpq] at hd
    exact ((build_spec q).2 v).1 hd hv
  funext t
  obtain ⟨px1, px2, py1, py2, -, -, pa, pc, pla, plc⟩ := hub_facts p t
  obtain ⟨qx1, qx2, qy1, qy2, -, -, qa, qc, qla, qlc⟩ := hub_facts q t
  have bp := band_bounds p t
  have bq := band_bounds q t
  -- xcell
  have hx : xcell q t = xcell p t := by
    obtain ⟨t', h⟩ := (inR_iff p _).1 (hR _ ((inR_iff q _).2 ⟨t, Or.inl rfl⟩))
    obtain ⟨x1, x2, y1, y2, -, -, a, c, la, lc⟩ := hub_facts p t'
    have b' := band_bounds p t'
    have ht : t'.val = t.val → t' = t := fun h => Fin.ext h
    rcases h with h | h | h | h
    · have : t' = t := ht (by rw [h, x1] at qx1; omega)
      rw [h, this]
    · exfalso; rw [h, y2] at qx2; omega
    · exfalso; rw [h, la] at qx1; split_ifs at qx1 <;> omega
    · exfalso; rw [h, lc] at qx1; split_ifs at qx1 <;> omega
  have hy : ycell q t = ycell p t := by
    obtain ⟨t', h⟩ := (inR_iff p _).1 (hR _ ((inR_iff q _).2 ⟨t, Or.inr (Or.inl rfl)⟩))
    obtain ⟨x1, x2, y1, y2, -, -, a, c, la, lc⟩ := hub_facts p t'
    have b' := band_bounds p t'
    have ht : t'.val = t.val → t' = t := fun h => Fin.ext h
    rcases h with h | h | h | h
    · exfalso; rw [h, x2] at qy2; omega
    · have : t' = t := ht (by rw [h, y1] at qy1; omega)
      rw [h, this]
    · exfalso; rw [h, la] at qy1; split_ifs at qy1 <;> omega
    · exfalso; rw [h, lc] at qy1; split_ifs at qy1 <;> omega
  have hX : bX p t = bX q t := by rw [← px2, ← qx2, hx]
  have hY : bY p t = bY q t := by rw [← py2, ← qy2, hy]
  have hpx : px p t = px q t := by
    rw [← (build_hub p t).1, ← (build_hub q t).1, hx, hpq]
  have hB : bB p t = bB q t := by
    rw [hpx, qla] at pla
    cases h1 : bB p t <;> cases h2 : bB q t <;> simp [h1, h2] at pla <;> rfl
  unfold bX at hX
  unfold bY at hY
  unfold bB at hB
  apply Prod.ext hB
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- Blaupause §2–§5: jedes Matching mit `4n(n-1)` diagonal gepaarten Zellen ist `build p`. -/
theorem Core.build_surj {n : ℕ} {σ : Cell n → Cell n} (hσ : IsMatchFn σ)
    (hc : Set.ncard {v : Cell n | DiagAdj v (σ v)} = 4 * (n * (n - 1))) :
    ∃ p : Param n, build p = σ := by
  choose x y hx using struct hσ hc
  let p : Param n := fun t =>
    (decide (ln (σ (x t)) = 4 * t.val + 1),
      ⟨(⟨pos (x t) / 2, by
          have h := hx t; have := pos_lt (y t); unfold hlen; omega⟩,
        ⟨pos (y t) / 2, by
          have h := hx t; have := pos_lt (y t); unfold hlen; omega⟩), by
        have h := hx t; change pos (x t) / 2 ≤ pos (y t) / 2; omega⟩)
  have hX : ∀ t, bX p t = pos (x t) := by
    intro t; have h := hx t
    change 2 * (pos (x t) / 2) = pos (x t); omega
  have hY : ∀ t, bY p t = pos (y t) := by
    intro t; have h := hx t
    change 2 * (pos (y t) / 2) + 1 = pos (y t); omega
  have hB : ∀ t, bB p t = decide (ln (σ (x t)) = 4 * t.val + 1) := fun t => rfl
  have hxc : ∀ t, xcell p t = x t := by
    intro t
    obtain ⟨x1, x2, -⟩ := hub_facts p t
    exact cell_ext (by rw [x1, (hx t).1]) (by rw [x2, hX])
  have hyc : ∀ t, ycell p t = y t := by
    intro t
    obtain ⟨-, -, y1, y2, -⟩ := hub_facts p t
    exact cell_ext (by rw [y1, (hx t).2.1]) (by rw [y2, hY])
  have hpx : ∀ t, px p t = σ (x t) := by
    intro t
    obtain ⟨l1, l2, -, -, -, g1, g2, e1, e2, hl⟩ := hx t
    unfold px
    rw [hB t, hxc t]
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left (by simp [h1])]
      exact toMinus_unique g1 (by omega) e1
    · rw [ite_eq_right (by simp [h1])]
      exact toPlus_unique g1 (by omega) e1
  have hpy : ∀ t, py p t = σ (y t) := by
    intro t
    obtain ⟨l1, l2, -, -, -, g1, g2, e1, e2, hl⟩ := hx t
    unfold py
    rw [hB t, hyc t]
    rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left (by simp [h1])]
      exact toPlus_unique g2 (by omega) e2
    · rw [ite_eq_right (by simp [h1])]
      exact toMinus_unique g2 (by omega) e2
  refine ⟨p, (matchFn_ext' hσ (build_spec p).1 ?_ (by rw [hc, build_card])).symm⟩
  intro v hg
  have hin : InR p v := by
    by_contra hn
    exact grid_not_diag hg (((build_spec p).2 v).2 hn)
  obtain ⟨t, h⟩ := (inR_iff p v).1 hin
  obtain ⟨b1, b2, b3, b4⟩ := build_hub p t
  rcases h with h | h | h | h
  · rw [h, b1, hpx, hxc]
  · rw [h, b2, hpy, hyc]
  · rw [h, b3, hpx, hxc, hσ.1]
  · rw [h, b4, hpy, hyc, hσ.1]

theorem core (n : ℕ) :
    Set.ncard {σ : Cell n → Cell n |
      IsMatchFn σ ∧ Set.ncard {v : Cell n | DiagAdj v (σ v)} = 4 * (n * (n - 1))} =
    target n := by
  have h : {σ : Cell n → Cell n |
      IsMatchFn σ ∧ Set.ncard {v : Cell n | DiagAdj v (σ v)} = 4 * (n * (n - 1))} =
      Set.range (build (n := n)) := by
    ext σ
    constructor
    · rintro ⟨h1, h2⟩
      exact Core.build_surj h1 h2
    · rintro ⟨p, rfl⟩
      exact ⟨(build_spec p).1, build_card p⟩
  rw [h, Set.ncard_range_of_injective (Core.build_injective n), Nat.card_eq_fintype_card,
    card_param]

end A403080
