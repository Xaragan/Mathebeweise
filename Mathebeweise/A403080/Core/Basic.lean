import Mathebeweise.A403080.Defs

/-!
# Kern, Teil 1: Linien, Positionen, Eindeutigkeit (Blaupause §1 und §4, Folgerung 1)

Wir rechnen mit natürlichen Koordinaten. Die Linie einer Zelle `(i, j)` ist
`ln = j + 2n - i ∈ [1, 4n-1]` (verschobener Index `d + N`), die Position ist `min i j`.

* ungerade Linie: `ln` ungerade,
* "Nabenlinie" (Mittellinie eines Bandes): `ln % 4 = 2`,
* übrige gerade Linien: `ln % 4 = 0`.
-/

namespace A403080.Core

variable {n : ℕ}

/-- Verschobener Linienindex `j - i + 2n`. -/
def ln (v : Cell n) : ℕ := v.2.val + 2 * n - v.1.val

/-- Position auf der Linie. -/
def pos (v : Cell n) : ℕ := min v.1.val v.2.val

theorem cell_ext {v w : Cell n} (h1 : ln v = ln w) (h2 : pos v = pos w) : v = w := by
  unfold ln pos at *
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem pos_lt (v : Cell n) : pos v < ln v ∧ pos v + ln v < 4 * n := by
  unfold ln pos; omega

theorem diag_ln_pos {v w : Cell n} (h : DiagAdj v w) :
    ln w = ln v ∧ (pos w = pos v + 1 ∨ pos w + 1 = pos v) := by
  unfold DiagAdj at h; unfold ln pos; omega

theorem grid_ln {v w : Cell n} (h : GridAdj v w) : ln w = ln v + 1 ∨ ln w + 1 = ln v := by
  unfold GridAdj at h; unfold ln; omega

theorem grid_not_diag {v w : Cell n} (h : GridAdj v w) : ¬ DiagAdj v w := by
  unfold GridAdj DiagAdj at *; omega

theorem adj_cases {σ : Cell n → Cell n} (hσ : IsMatchFn σ) (v : Cell n) :
    GridAdj v (σ v) ∨ DiagAdj v (σ v) := hσ.2 v

theorem grid_partner {σ : Cell n → Cell n} (hσ : IsMatchFn σ) {v : Cell n}
    (h : GridAdj v (σ v)) : GridAdj (σ v) (σ (σ v)) := by
  rw [hσ.1 v]; exact h.symm

theorem diag_partner {σ : Cell n → Cell n} (hσ : IsMatchFn σ) {v : Cell n}
    (h : DiagAdj v (σ v)) : DiagAdj (σ v) (σ (σ v)) := by
  rw [hσ.1 v]; exact h.symm

theorem matchFn_injective {σ : Cell n → Cell n} (hσ : IsMatchFn σ) : Function.Injective σ := by
  intro a b h
  rw [← hσ.1 a, ← hσ.1 b, h]

/-- Blaupause §4, Folgerung 1: `σ` ist durch seine Gitterkanten bestimmt. -/
theorem matchFn_ext {σ τ : Cell n → Cell n} (hσ : IsMatchFn σ) (hτ : IsMatchFn τ)
    (h1 : ∀ v, GridAdj v (σ v) → τ v = σ v) (h2 : ∀ v, GridAdj v (τ v) → σ v = τ v) :
    σ = τ := by
  have key : ∀ m : ℕ, ∀ v : Cell n, v.1.val = m → σ v = τ v := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv
      rcases adj_cases hσ v with hg | hd
      · exact (h1 v hg).symm
      rcases adj_cases hτ v with hg' | hd'
      · exact h2 v hg'
      -- beide diagonal
      by_cases hup : (σ v).1.val = v.1.val + 1
      · by_cases hup' : (τ v).1.val = v.1.val + 1
        · unfold DiagAdj at hd hd'
          apply Prod.ext <;> apply Fin.ext <;> omega
        · -- τ v ist unten
          exfalso
          have hw : (τ v).1.val < m := by unfold DiagAdj at hd'; omega
          have e := ih _ hw (τ v) rfl
          rw [hτ.1 v] at e
          have e2 : σ v = τ v := by rw [← hσ.1 (τ v), e]
          rw [e2] at hup; exact hup' hup
      · by_cases hup' : (τ v).1.val = v.1.val + 1
        · exfalso
          have hw : (σ v).1.val < m := by unfold DiagAdj at hd; omega
          have e := ih _ hw (σ v) rfl
          rw [hσ.1 v] at e
          have e2 : τ v = σ v := by rw [← hτ.1 (σ v), ← e]
          rw [e2] at hup'; exact hup hup'
        · unfold DiagAdj at hd hd'
          apply Prod.ext <;> apply Fin.ext <;> omega
  funext v
  exact key _ v rfl

/-- Variante: Es genügt, dass die Gitterkanten von `τ` auch Kanten von `σ` sind, wenn beide
gleich viele diagonal gepaarte Zellen haben. -/
theorem matchFn_ext' {σ τ : Cell n → Cell n} (hσ : IsMatchFn σ) (hτ : IsMatchFn τ)
    (h : ∀ v, GridAdj v (τ v) → σ v = τ v)
    (hc : Set.ncard {v : Cell n | DiagAdj v (σ v)} = Set.ncard {v : Cell n | DiagAdj v (τ v)}) :
    σ = τ := by
  classical
  apply matchFn_ext hσ hτ _ h
  -- Diagonalzellen von σ ⊆ Diagonalzellen von τ, gleiche Anzahl ⇒ gleich
  have hsub : {v : Cell n | DiagAdj v (σ v)} ⊆ {v : Cell n | DiagAdj v (τ v)} := by
    intro v hv
    rcases adj_cases hτ v with hg | hd
    · have := h v hg
      change DiagAdj v (σ v) at hv; rw [this] at hv
      exact absurd hv (grid_not_diag hg)
    · exact hd
  have heq : {v : Cell n | DiagAdj v (σ v)} = {v : Cell n | DiagAdj v (τ v)} :=
    Set.eq_of_subset_of_ncard_le hsub hc.ge (Set.toFinite _)
  intro v hg
  have hnd : ¬ DiagAdj v (τ v) := by
    intro hd
    have : v ∈ {v : Cell n | DiagAdj v (σ v)} := by rw [heq]; exact hd
    exact grid_not_diag hg this
  rcases adj_cases hτ v with hg' | hd'
  · exact (h v hg').symm
  · exact absurd hd' hnd

end A403080.Core
