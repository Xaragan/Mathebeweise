import Mathlib

/-!
# OEIS A403080: Definitionen

Das Brett hat `2n × 2n` Zellen `(i, j)`. Zwei Zellen sind benachbart, wenn sie
waagerecht oder senkrecht nebeneinander liegen (Gitterkante) oder wenn sie sich
um `(1, 1)` unterscheiden (Diagonalkante).

Vermutung (OEIS A403080, Dawid Ryłko, 2. Dezember 2026): Die Anzahl der perfekten
Matchings mit genau `2n(n-1)` Diagonalkanten ist `n!²` für gerades `n` und
`(n-1)!·(n+1)!` für ungerades `n`.
-/

namespace A403080

/-- Die Zellen des `2n × 2n`-Bretts: `(Zeile, Spalte)`. -/
abbrev Cell (n : ℕ) := Fin (2 * n) × Fin (2 * n)

variable {n : ℕ}

/-- Gitterkante: gleiche Zeile und Nachbarspalte, oder gleiche Spalte und Nachbarzeile. -/
def GridAdj (a b : Cell n) : Prop :=
  (a.1 = b.1 ∧ (a.2.val + 1 = b.2.val ∨ b.2.val + 1 = a.2.val)) ∨
  (a.2 = b.2 ∧ (a.1.val + 1 = b.1.val ∨ b.1.val + 1 = a.1.val))

/-- Diagonalkante: von `(i, j)` nach `(i+1, j+1)` (in beiden Richtungen gelesen). -/
def DiagAdj (a b : Cell n) : Prop :=
  (a.1.val + 1 = b.1.val ∧ a.2.val + 1 = b.2.val) ∨
  (b.1.val + 1 = a.1.val ∧ b.2.val + 1 = a.2.val)

theorem GridAdj.symm {a b : Cell n} (h : GridAdj a b) : GridAdj b a := by
  unfold GridAdj at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

theorem DiagAdj.symm {a b : Cell n} (h : DiagAdj a b) : DiagAdj b a := by
  unfold DiagAdj at *
  exact h.symm

theorem not_gridAdj_self (a : Cell n) : ¬ GridAdj a a := by
  unfold GridAdj
  omega

theorem not_diagAdj_self (a : Cell n) : ¬ DiagAdj a a := by
  unfold DiagAdj
  omega

/-- Der Graph: `2n × 2n`-Gitter plus Diagonalkanten `(i, j) – (i+1, j+1)`. -/
def G (n : ℕ) : SimpleGraph (Cell n) where
  Adj a b := GridAdj a b ∨ DiagAdj a b
  symm := by
    constructor
    intro a b h
    rcases h with h | h
    · exact Or.inl (GridAdj.symm h)
    · exact Or.inr (DiagAdj.symm h)
  loopless := by
    constructor
    intro a h
    rcases h with h | h
    · exact not_gridAdj_self a h
    · exact not_diagAdj_self a h

/-- Die Diagonalkanten eines Teilgraphen. -/
def diagEdgeSet (M : (G n).Subgraph) : Set (Sym2 (Cell n)) :=
  {e | e ∈ M.edgeSet ∧ ∃ a b, e = s(a, b) ∧ DiagAdj a b}

/-- Der vermutete Wert. -/
def target (n : ℕ) : ℕ :=
  if Even n then n.factorial ^ 2 else (n - 1).factorial * (n + 1).factorial

/-- Ein perfektes Matching als Funktion: jede Zelle wird auf ihren Partner abgebildet. -/
def IsMatchFn (σ : Cell n → Cell n) : Prop :=
  (∀ v, σ (σ v) = v) ∧ ∀ v, (G n).Adj v (σ v)

end A403080
