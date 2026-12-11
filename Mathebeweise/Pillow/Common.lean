/-
Shared definitions for the Aztec pillow formalisation.
See `pillow/Beweis.md` and `pillow/LEAN-PLAN.md`.
DO NOT change definitions in this file: all other files rely on them.
-/
import Mathebeweise.Pillow.Defs

open Polynomial

namespace Pillow

/-- Diagonal level `s = x + y`. -/
def lvl (c : Cell) : ℤ := c.1 + c.2
/-- Second coordinate `m = x - 3y + 2`. -/
def mm (c : Cell) : ℤ := c.1 - 3 * c.2 + 2

/-- Cells of colour P: level `≡ n (mod 2)`. -/
def Pcells (n : ℕ) : Finset Cell := (region n).filter fun c => (lvl c - n) % 2 = 0
/-- Cells of colour Q. -/
def Qcells (n : ℕ) : Finset Cell := (region n).filter fun c => (lvl c - n) % 2 = 1

/-- Number of vertical dominoes. -/
def vcount (T : Finset Domino) : ℕ := (T.filter fun d => d.2 = true).card

/-- Generating polynomial of tilings by number of vertical dominoes. -/
noncomputable def Zpoly (n : ℕ) : ℤ[X] := ∑ T ∈ tilings n, X ^ vcount T

/-- Kasteleyn weight: `1` for horizontal neighbours, `i·X` for vertical neighbours. -/
noncomputable def wt (a b : Cell) : ℂ[X] :=
  if b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) then 1
  else if b = (a.1, a.2 + 1) ∨ b = (a.1, a.2 - 1) then C Complex.I * X
  else 0

/-- Plain weight: `1` for horizontal neighbours, `X` for vertical neighbours. -/
noncomputable def wt0 (a b : Cell) : ℤ[X] :=
  if b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) then 1
  else if b = (a.1, a.2 + 1) ∨ b = (a.1, a.2 - 1) then X
  else 0

/-- `φ` extended by zero outside the pillow. -/
noncomputable def ext0 (n : ℕ) (φ : Cell → ℂ) (c : Cell) : ℂ := if c ∈ region n then φ c else 0

/-- `φ` (restricted to the pillow) is in the kernel of the Kasteleyn matrix at `i·t₀ = μ`. -/
def IsKer (n : ℕ) (μ : ℂ) (φ : Cell → ℂ) : Prop :=
  ∀ q ∈ Qcells n,
    ext0 n φ (q.1 + 1, q.2) + ext0 n φ (q.1 - 1, q.2)
      + μ * (ext0 n φ (q.1, q.2 + 1) + ext0 n φ (q.1, q.2 - 1)) = 0

/-- Primitive `N`-th root of unity. -/
noncomputable def zeta (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

/-- `S_T = ∑_{a ∈ T} ζ^a`. -/
noncomputable def Ssum (N : ℕ) (T : Finset ℕ) : ℂ := ∑ a ∈ T, zeta N ^ a
/-- The complex conjugate of `S_T`. -/
noncomputable def Ssum' (N : ℕ) (T : Finset ℕ) : ℂ := ∑ a ∈ T, (zeta N)⁻¹ ^ a
/-- `|S_T|²` as a complex number. -/
noncomputable def SS (N : ℕ) (T : Finset ℕ) : ℂ := Ssum N T * Ssum' N T

/-- The 3-element subsets of `{0, …, N-1}`. -/
def triples (N : ℕ) : Finset (Finset ℕ) := (Finset.range N).powersetCard 3

/-- Rotation by `r`. -/
def rot (N r : ℕ) (T : Finset ℕ) : Finset ℕ := T.image fun a => (a + r) % N
/-- Negation. -/
def neg (N : ℕ) (T : Finset ℕ) : Finset ℕ := T.image fun a => (N - a) % N
/-- `T` is a rotation of `-T`. -/
def IsSym (N : ℕ) (T : Finset ℕ) : Prop := ∃ r, r < N ∧ rot N r (neg N T) = T

/-- The parameter `Θ` of the kernel vector belonging to `T` and `μ`. -/
noncomputable def Theta (N : ℕ) (T : Finset ℕ) (μ : ℂ) : ℂ :=
  μ * Ssum N T ^ 2 / (zeta N ^ (∑ a ∈ T, a) * Ssum' N T)

end Pillow
