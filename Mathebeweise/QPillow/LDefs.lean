/-
Definitions for the limit theorem (Satz B of `pillow/q-Kissen-Hanusa-exakt.md`).  FROZEN.
-/
import Mathebeweise.QPillow.XDefs

open Polynomial

namespace QPillow

/-- `χ_r(i)` as a complex number (`r = n + h - 1`). -/
noncomputable def chiI (h n : ℕ) : ℂ := aeval Complex.I (chi h n)

/-- The symbol `P(w) = i + w^(h-1) + w^h + i w^(2h-1)`. -/
noncomputable def symP (h : ℕ) : ℂ[X] := C Complex.I + X ^ (h - 1) + X ^ h + C Complex.I * X ^ (2 * h - 1)

/-- The exponents in the reference determinant: `1, 3, 5, …` for `π = 1`, `2, 4, 6, …` for `π = -1`. -/
def bExp (h n : ℕ) (a : ℕ) : ℕ := if (n + h) % 2 = 0 then 2 * a + 1 else 2 * a + 2

/-- The matrix `[v_j^e(a) + π v_j^(-e(a))]`. -/
noncomputable def vMat (h n : ℕ) (v : Fin (h - 1) → ℂ) (e : ℕ → ℕ) :
    Matrix (Fin (h - 1)) (Fin (h - 1)) ℂ :=
  Matrix.of fun j a => v j ^ e a + (piS h n : ℂ) * (v j)⁻¹ ^ e a

end QPillow
