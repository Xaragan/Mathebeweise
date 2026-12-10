import Mathlib

/-! Rauchtest: prüft, dass Lean und Mathlib funktionieren. -/

open Finset

/-- Die Summe der ersten `n` ungeraden Zahlen ist `n²`. -/
theorem summe_ungerade (n : ℕ) : ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

/-- Es gibt unendlich viele Primzahlen (aus Mathlib). -/
theorem unendlich_viele_primzahlen (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime :=
  Nat.exists_infinite_primes n

/-- Mathlibs Formulierung der Riemannschen Vermutung ist vorhanden. -/
example : Prop := RiemannHypothesis

#print axioms summe_ungerade
#print axioms unendlich_viele_primzahlen
