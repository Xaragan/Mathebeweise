import Mathebeweise.A403080.Defs

/-!
# Kern, Teil 4: Parametertyp (Blaupause §5)

Das Band mit Nabenlinie `4t+2` (`t < n`) hat halbe Länge `hlen n t = min (2t+1) (2n-2t-1)`.
Ein Bandparameter besteht aus einem Bit (welche der beiden entfernten Positionen der
Nabenlinie zur Linie `4t+1` gepaart ist) und einem Paar `x' ≤ y' < h`; die entfernten
Positionen sind `2x'` und `2y'+1`.
-/

namespace A403080.Core

/-- Halbe Länge der Nabenlinie `4t+2`. -/
def hlen (n t : ℕ) : ℕ := min (2 * t + 1) (2 * n - 2 * t - 1)

/-- Parameter eines Bandes der halben Länge `h`. -/
abbrev Band (h : ℕ) := Bool × {p : Fin h × Fin h // p.1.val ≤ p.2.val}

/-- Parameter eines Matchings: ein Bandparameter pro Nabenlinie. -/
abbrev Param (n : ℕ) := (t : Fin n) → Band (hlen n t)

end A403080.Core
