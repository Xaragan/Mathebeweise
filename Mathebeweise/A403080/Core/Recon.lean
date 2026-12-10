import Mathebeweise.A403080.Core.Basic

/-!
# Kern, Teil 2: Rekonstruktion eines Matchings aus Gitterkanten (Blaupause §4, Umkehrung)

Gegeben eine Menge `R` gittergepaarter Zellen mit Partnerfunktion `γ` und eine
Paritätsfunktion `par` (Parität der Anzahl der Nicht-`R`-Zellen unterhalb auf der Linie),
die die Abschnittsbedingung erfüllt. Dann ist die durch Regel (U) definierte Funktion
ein Matching, dessen diagonal gepaarte Zellen genau die Zellen außerhalb von `R` sind.
-/

namespace A403080.Core

variable {n : ℕ}

/-- Zelle mit Koordinaten `(a, b)`, falls auf dem Brett; sonst Rückfallwert `v`. -/
def mk (v : Cell n) (a b : ℕ) : Cell n :=
  if h : a < 2 * n ∧ b < 2 * n then (⟨a, h.1⟩, ⟨b, h.2⟩) else v

theorem mk_val {v : Cell n} {a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) :
    (mk v a b).1.val = a ∧ (mk v a b).2.val = b := by
  unfold mk
  rw [dite_eq_left_of_eq_true (eq_true ⟨ha, hb⟩)]
  exact ⟨rfl, rfl⟩

/-- Diagonalnachbar oben rechts `(i+1, j+1)`. -/
def up (v : Cell n) : Cell n := mk v (v.1.val + 1) (v.2.val + 1)

/-- Diagonalnachbar unten links `(i-1, j-1)`. -/
def dn (v : Cell n) : Cell n := mk v (v.1.val - 1) (v.2.val - 1)

/-- Die aus `R`, `γ`, `par` nach Regel (U) gebaute Partnerfunktion. -/
def recon (R : Cell n → Prop) [DecidablePred R] (γ : Cell n → Cell n) (par : Cell n → Bool) :
    Cell n → Cell n :=
  fun v => if R v then γ v else if par v = true then dn v else up v

/-- Blaupause §4 (Umkehrung): Erfüllen `R`, `γ`, `par` die Abschnittsbedingung, so ist
`recon` ein Matching, und diagonal gepaart sind genau die Zellen außerhalb von `R`. -/
theorem reconstruct (R : Cell n → Prop) [DecidablePred R] (γ : Cell n → Cell n)
    (par : Cell n → Bool)
    (hγR : ∀ v, R v → R (γ v)) (hγγ : ∀ v, R v → γ (γ v) = v)
    (hγadj : ∀ v, R v → GridAdj v (γ v))
    (h0 : ∀ v, pos v = 0 → par v = false)
    (hstepR : ∀ v w : Cell n, w.1.val = v.1.val + 1 → w.2.val = v.2.val + 1 → R v →
      par w = par v)
    (hstepN : ∀ v w : Cell n, w.1.val = v.1.val + 1 → w.2.val = v.2.val + 1 → ¬ R v →
      par w = !par v)
    (hR : ∀ v, R v → par v = false)
    (hlast : ∀ v : Cell n, (v.1.val + 1 = 2 * n ∨ v.2.val + 1 = 2 * n) → ¬ R v → par v = true) :
    IsMatchFn (recon R γ par) ∧ ∀ v, DiagAdj v (recon R γ par v) ↔ ¬ R v := by
  have dn_val : ∀ v : Cell n, (dn v).1.val = v.1.val - 1 ∧ (dn v).2.val = v.2.val - 1 :=
    fun v => mk_val (by omega) (by omega)
  have eR : ∀ v, R v → recon R γ par v = γ v := fun v hv => ite_eq_left hv
  have keyN : ∀ v, ¬ R v →
      DiagAdj v (recon R γ par v) ∧ recon R γ par (recon R γ par v) = v := by
    intro v hv
    cases hpv : par v with
    | false =>
      have hnl : ¬ (v.1.val + 1 = 2 * n ∨ v.2.val + 1 = 2 * n) := fun h => by
        have := hlast v h hv; rw [hpv] at this; cases this
      obtain ⟨u1, u2⟩ : (up v).1.val = v.1.val + 1 ∧ (up v).2.val = v.2.val + 1 :=
        mk_val (by omega) (by omega)
      have hw : par (up v) = true := by rw [hstepN v (up v) u1 u2 hv, hpv]; rfl
      have hRw : ¬ R (up v) := fun h => by have := hR _ h; rw [hw] at this; cases this
      have e1 : recon R γ par v = up v := by simp [recon, hv, hpv]
      have e2 : recon R γ par (up v) = dn (up v) := by simp [recon, hRw, hw]
      rw [e1, e2]
      obtain ⟨d1, d2⟩ := dn_val (up v)
      refine ⟨?_, ?_⟩
      · unfold DiagAdj; omega
      · apply Prod.ext <;> apply Fin.ext <;> omega
    | true =>
      have hp0 : pos v ≠ 0 := fun h => by have := h0 v h; rw [hpv] at this; cases this
      unfold pos at hp0
      obtain ⟨d1, d2⟩ := dn_val v
      have s1 : v.1.val = (dn v).1.val + 1 := by omega
      have s2 : v.2.val = (dn v).2.val + 1 := by omega
      have hRw : ¬ R (dn v) := fun h => by
        have := hstepR (dn v) v s1 s2 h; rw [hR _ h, hpv] at this; cases this
      have hw : par (dn v) = false := by
        have := hstepN (dn v) v s1 s2 hRw
        rw [hpv] at this
        cases h : par (dn v)
        · rfl
        · rw [h] at this; cases this
      have e1 : recon R γ par v = dn v := by simp [recon, hv, hpv]
      have e2 : recon R γ par (dn v) = up (dn v) := by simp [recon, hRw, hw]
      rw [e1, e2]
      obtain ⟨u1, u2⟩ : (up (dn v)).1.val = (dn v).1.val + 1 ∧
          (up (dn v)).2.val = (dn v).2.val + 1 := mk_val (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · unfold DiagAdj; omega
      · apply Prod.ext <;> apply Fin.ext <;> omega
  refine ⟨⟨fun v => ?_, fun v => ?_⟩, fun v => ⟨fun h hv => ?_, fun hv => (keyN v hv).1⟩⟩
  · by_cases hv : R v
    · rw [eR v hv, eR _ (hγR v hv), hγγ v hv]
    · exact (keyN v hv).2
  · by_cases hv : R v
    · rw [eR v hv]; exact Or.inl (hγadj v hv)
    · exact Or.inr (keyN v hv).1
  · rw [eR v hv] at h
    exact grid_not_diag (hγadj v hv) h

end A403080.Core
