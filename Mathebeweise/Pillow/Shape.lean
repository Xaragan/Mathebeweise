/-
The shape of the region `Pillow.region n`, row by row, so that the definition can be compared
with the description of the Aztec pillow ("3-pillow of order n") in the literature
(OEIS A112833): a rotationally symmetric region with a `2 × 2n` central band, stepping up
from this band with steps of 3 horizontal squares to every 1 vertical square on one side
and 1 horizontal square to every 1 vertical square on the other side.
-/
import Mathebeweise.Pillow.Defs

namespace Pillow

/-- Row description. Row `y ≥ 1` consists of the cells `3y - n - 3 ≤ x ≤ n - y`,
row `y ≤ 0` of the cells `-n - y ≤ x ≤ 3y + n - 1`. -/
theorem mem_region_iff_rows (n : ℕ) (x y : ℤ) :
    (x, y) ∈ region n ↔
      (1 ≤ y ∧ 3 * y - n - 3 ≤ x ∧ x ≤ n - y) ∨ (y ≤ 0 ∧ -n - y ≤ x ∧ x ≤ 3 * y + n - 1) := by
  simp only [region, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, abs_le]
  omega

/-- The central band: the two rows `y = 0` and `y = 1` are both `-n ≤ x ≤ n - 1`,
i.e. `2n` cells long. -/
theorem central_band (n : ℕ) (x y : ℤ) (hy : y = 0 ∨ y = 1) :
    (x, y) ∈ region n ↔ -n ≤ x ∧ x ≤ n - 1 := by
  rw [mem_region_iff_rows]; omega

/-- Above the band (row `1 + j`, `j ≥ 0`): the left end has moved `3j` to the right,
the right end `j` to the left. -/
theorem upper_row (n : ℕ) (x j : ℤ) (hj : 0 ≤ j) :
    (x, 1 + j) ∈ region n ↔ -n + 3 * j ≤ x ∧ x ≤ n - 1 - j := by
  rw [mem_region_iff_rows]; omega

/-- Below the band (row `-j`, `j ≥ 0`): the left end has moved `j` to the right,
the right end `3j` to the left. -/
theorem lower_row (n : ℕ) (x j : ℤ) (hj : 0 ≤ j) :
    (x, -j) ∈ region n ↔ -n + j ≤ x ∧ x ≤ n - 1 - 3 * j := by
  rw [mem_region_iff_rows]; omega

/-- The region is symmetric under the half turn about the centre of the band. -/
theorem region_rot (n : ℕ) (x y : ℤ) : (-1 - x, 1 - y) ∈ region n ↔ (x, y) ∈ region n := by
  rw [mem_region_iff_rows, mem_region_iff_rows]; omega

/-- Comparison with Hanusa's definition (arXiv:math/0512060, Introduction): the union of the
unit squares all of whose vertices `(X, Y)` satisfy `|X + Y| ≤ n + 1` and `|3Y - X| ≤ n + 3`.
(The paper prints `<`; with `≤` the central rows have the stated length `2n`.)
Our cell `(x, y)` is Hanusa's unit square with lower left vertex `(x, y - 1)`. -/
theorem mem_region_iff_hanusa (n : ℕ) (x y : ℤ) :
    (x, y) ∈ region n ↔
      ∀ a ∈ ({0, 1} : Finset ℤ), ∀ b ∈ ({0, 1} : Finset ℤ),
        |(x + a) + (y - 1 + b)| ≤ n + 1 ∧ |3 * (y - 1 + b) - (x + a)| ≤ n + 3 := by
  rw [mem_region_iff_rows]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, abs_le]
  omega

/-- The smallest cases, counted by brute force from the definition. -/
theorem numTilings_one : numTilings 1 = 2 := by decide +kernel

end Pillow
