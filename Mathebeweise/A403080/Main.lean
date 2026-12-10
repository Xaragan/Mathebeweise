import Mathebeweise.A403080.Bridge
import Mathebeweise.A403080.Core

/-!
# OEIS A403080: Hauptsatz
-/

namespace A403080

/-- **Vermutung aus OEIS A403080.** Im `2n × 2n`-Gitter mit Diagonalkanten
`(i, j) – (i+1, j+1)` ist die Anzahl der perfekten Matchings mit genau
`2n(n-1)` Diagonalkanten gleich `n!²` für gerades `n` und `(n-1)!·(n+1)!`
für ungerades `n`. -/
theorem A403080_conjecture (n : ℕ) :
    Set.ncard {M : (G n).Subgraph |
      M.IsPerfectMatching ∧ (diagEdgeSet M).ncard = 2 * (n * (n - 1))} =
    if Even n then n.factorial ^ 2 else (n - 1).factorial * (n + 1).factorial := by
  rw [bridge]
  have h : 2 * (2 * (n * (n - 1))) = 4 * (n * (n - 1)) := by ring
  rw [h]
  exact core n

end A403080

#print axioms A403080.A403080_conjecture
