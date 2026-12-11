/-
Aztec pillow: definitions and the statement of Propp's conjecture.
The proof on paper is in `pillow/Beweis.md`; the Lean proof is in the other files of this folder.
-/
import Mathlib

namespace Pillow

/-- A cell is a unit square, named by its lower left corner. -/
abbrev Cell := ℤ × ℤ

/-- The Aztec pillow of order `n` (Lemma 2.1 of `Beweis.md`):
cells with `|x + y| ≤ n` and `|x - 3y + 2| ≤ n + 1`. -/
def region (n : ℕ) : Finset Cell :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) (n + 1))).filter
    fun c => |c.1 + c.2| ≤ n ∧ |c.1 - 3 * c.2 + 2| ≤ n + 1

/-- A domino: its lower left cell and whether it is vertical. -/
abbrev Domino := Cell × Bool

/-- The two cells of a domino. -/
def Domino.cells (d : Domino) : Finset Cell :=
  {d.1, if d.2 then (d.1.1, d.1.2 + 1) else (d.1.1 + 1, d.1.2)}

/-- A tiling: dominoes inside the region covering every cell exactly once. -/
def IsTiling (n : ℕ) (T : Finset Domino) : Prop :=
  (∀ d ∈ T, d.cells ⊆ region n) ∧
  ∀ c ∈ region n, (T.filter fun d => c ∈ d.cells).card = 1

instance (n : ℕ) (T : Finset Domino) : Decidable (IsTiling n T) := by
  unfold IsTiling; infer_instance

/-- All tilings of the pillow of order `n`. -/
def tilings (n : ℕ) : Finset (Finset Domino) :=
  ((region n ×ˢ (Finset.univ : Finset Bool)).powerset).filter (IsTiling n)

/-- Number of domino tilings (OEIS A112833). -/
def numTilings (n : ℕ) : ℕ := (tilings n).card

/-- OEIS A112835, the "small number". -/
def small : ℕ → ℤ
  | 0 => 1 | 1 => 2 | 2 => 5 | 3 => 5 | 4 => 13 | 5 => 16 | 6 => 37 | 7 => 45
  | n + 8 => 2 * small (n + 6) + 2 * small (n + 4) + 2 * small (n + 2) - small n

end Pillow
