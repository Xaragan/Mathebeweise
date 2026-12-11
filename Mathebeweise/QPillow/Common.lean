/-
Odd pillows (`q`-pillows, `q = 2h - 1`): shared definitions.
Paper proof: `pillow/q-Kissen-Beweis.md`.  Build plan: `pillow/LEAN-PLAN-Q.md`.
DO NOT change definitions in this file: all other files rely on them.
-/
import Mathlib

open Polynomial

namespace QPillow

/-- A cell is a unit square, named by its lower left corner. -/
abbrev Cell := ℤ × ℤ

/-- The `q`-pillow of order `n`, `q = 2h - 1`, given row by row:
row `y ≥ 1`: `-n + q (y - 1) ≤ x ≤ n - y`; row `y ≤ 0`: `-n - y ≤ x ≤ n - 1 + q y`.
(`h = 2`: Aztec pillow, `h = 1`: Aztec diamond.) -/
def region (h n : ℕ) : Finset Cell :=
  ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) (n + 1))).filter fun c =>
    (1 ≤ c.2 ∧ -(n : ℤ) + (2 * (h : ℤ) - 1) * (c.2 - 1) ≤ c.1 ∧ c.1 ≤ n - c.2) ∨
    (c.2 ≤ 0 ∧ -(n : ℤ) - c.2 ≤ c.1 ∧ c.1 ≤ n - 1 + (2 * (h : ℤ) - 1) * c.2)

/-- A domino: its lower left cell and whether it is vertical. -/
abbrev Domino := Cell × Bool

/-- The two cells of a domino. -/
def Domino.cells (d : Domino) : Finset Cell :=
  {d.1, if d.2 then (d.1.1, d.1.2 + 1) else (d.1.1 + 1, d.1.2)}

/-- A tiling: dominoes inside the region covering every cell exactly once. -/
def IsTiling (h n : ℕ) (T : Finset Domino) : Prop :=
  (∀ d ∈ T, d.cells ⊆ region h n) ∧
  ∀ c ∈ region h n, (T.filter fun d => c ∈ d.cells).card = 1

instance (h n : ℕ) (T : Finset Domino) : Decidable (IsTiling h n T) := by
  unfold IsTiling; infer_instance

/-- All tilings of the `q`-pillow of order `n`. -/
def tilings (h n : ℕ) : Finset (Finset Domino) :=
  ((region h n ×ˢ (Finset.univ : Finset Bool)).powerset).filter (IsTiling h n)

/-- Number of domino tilings (`h = 2`: A112833, `h = 3`: A112836, `h = 4`: A112839). -/
def numTilings (h n : ℕ) : ℕ := (tilings h n).card

/-- Number of vertical dominoes. -/
def vcount (T : Finset Domino) : ℕ := (T.filter fun d => d.2 = true).card

/-- Generating polynomial of tilings by number of vertical dominoes. -/
noncomputable def Zpoly (h n : ℕ) : ℤ[X] := ∑ T ∈ tilings h n, X ^ vcount T

/-! ### Coordinates and colours -/

/-- Diagonal level `s = x + y`. -/
def lvl (c : Cell) : ℤ := c.1 + c.2
/-- Second coordinate `m = x - q y + h`. -/
def mm (h : ℕ) (c : Cell) : ℤ := c.1 - (2 * (h : ℤ) - 1) * c.2 + h

/-- Cells of colour P: level `≡ n (mod 2)`. -/
def Pcells (h n : ℕ) : Finset Cell := (region h n).filter fun c => (lvl c - n) % 2 = 0
/-- Cells of colour Q. -/
def Qcells (h n : ℕ) : Finset Cell := (region h n).filter fun c => (lvl c - n) % 2 = 1

/-- Rotation by 180 degrees about the centre of the pillow. -/
def rot (c : Cell) : Cell := (-1 - c.1, 1 - c.2)

/-- Upper half (`y ≥ 1`) of the P-cells: one representative per orbit of `rot`. -/
def Pup (h n : ℕ) : Finset Cell := (Pcells h n).filter fun c => 1 ≤ c.2
/-- Upper half of the Q-cells. -/
def Qup (h n : ℕ) : Finset Cell := (Qcells h n).filter fun c => 1 ≤ c.2

/-! ### Weights and matrices over `ℤ[X]` (`X` plays the role of `μ`) -/

/-- Plain weight: `1` for horizontal neighbours, `X` for vertical neighbours. -/
noncomputable def wt0 (a b : Cell) : ℤ[X] :=
  if b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2) then 1
  else if b = (a.1, a.2 + 1) ∨ b = (a.1, a.2 - 1) then X
  else 0

/-- Entry of the matrix on `rot`-symmetric functions. -/
noncomputable def wtP (a b : Cell) : ℤ[X] := wt0 a b + wt0 a (rot b)
/-- Entry of the matrix on `rot`-antisymmetric functions. -/
noncomputable def wtM (a b : Cell) : ℤ[X] := wt0 a b - wt0 a (rot b)

/-- The `j`-th P-site `m = -(n + h - 2) + 2 j`, `j < n + h - 1`. -/
def siteP (h n : ℕ) (j : ℕ) : ℤ := -((n : ℤ) + h - 2) + 2 * j
/-- The `i`-th Q-site `m = -(n + h - 1) + 2 i`, `i < n + h`. -/
def siteQ (h n : ℕ) (i : ℕ) : ℤ := -((n : ℤ) + h - 1) + 2 * i

/-- The cylinder matrix `B(X)`: rows are Q-sites, columns are P-sites,
entry `1` at distance `±1`, entry `X` at distance `±q` (added if both apply, i.e. `q = 1`). -/
noncomputable def Bcyl (h n : ℕ) : Matrix (Fin (n + h - 1 + 1)) (Fin (n + h - 1)) ℤ[X] :=
  Matrix.of fun i j =>
    (if siteQ h n i + 1 = siteP h n j ∨ siteQ h n i - 1 = siteP h n j then 1 else 0) +
    (if siteQ h n i + (2 * (h : ℤ) - 1) = siteP h n j ∨
        siteQ h n i - (2 * (h : ℤ) - 1) = siteP h n j then X else 0)

/-- The maximal minor of `B(X)` obtained by deleting row `a`. -/
noncomputable def cylMinor (h n : ℕ) (a : Fin (n + h - 1 + 1)) : ℤ[X] :=
  ((Bcyl h n).submatrix a.succAbove id).det

/-! ### Kernel functions over a commutative ring `A` with a chosen element `μ` -/

section Ring

variable {A : Type*} [CommRing A]

/-- `φ` extended by zero outside the pillow. -/
def ext0 (h n : ℕ) (φ : Cell → A) (c : Cell) : A := if c ∈ region h n then φ c else 0

/-- The kernel equation (★) at all Q-cells of the pillow. -/
def IsKer (h n : ℕ) (μ : A) (φ : Cell → A) : Prop :=
  ∀ q ∈ Qcells h n,
    ext0 h n φ (q.1 + 1, q.2) + ext0 h n φ (q.1 - 1, q.2)
      + μ * (ext0 h n φ (q.1, q.2 + 1) + ext0 h n φ (q.1, q.2 - 1)) = 0

/-- The kernel of the Kasteleyn matrix over `A`: functions supported on the P-cells
satisfying (★) at all Q-cells. -/
def kerSub (h n : ℕ) (μ : A) : Submodule A (Cell → A) where
  carrier := {φ | (∀ c, c ∉ Pcells h n → φ c = 0) ∧ IsKer h n μ φ}
  add_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun c hc => by simp [h1 c hc, h3 c hc], fun q hq => ?_⟩
    have e1 := h2 q hq
    have e2 := h4 q hq
    simp only [ext0, Pi.add_apply] at e1 e2 ⊢
    split_ifs at e1 e2 ⊢ <;> linear_combination e1 + e2
  zero_mem' := ⟨fun _ _ => rfl, fun q _ => by simp [ext0]⟩
  smul_mem' := by
    rintro a φ ⟨h1, h2⟩
    refine ⟨fun c hc => by simp [h1 c hc], fun q hq => ?_⟩
    have e1 := h2 q hq
    simp only [ext0, Pi.smul_apply, smul_eq_mul] at e1 ⊢
    split_ifs at e1 ⊢ <;> linear_combination a * e1

/-- Composition with the rotation. -/
def rotF (φ : Cell → A) : Cell → A := fun c => φ (rot c)

/-- The strip: `|m| ≤ n + h - 1` (no condition on the level). -/
def inStrip (h n : ℕ) (c : Cell) : Prop := |mm h c| ≤ (n : ℤ) + h - 1

instance (h n : ℕ) (c : Cell) : Decidable (inStrip h n c) := by
  unfold inStrip; infer_instance

/-- `φ` extended by zero outside the strip. -/
def extS (h n : ℕ) (φ : Cell → A) (c : Cell) : A := if inStrip h n c then φ c else 0

/-- Equation (★) at the cell `q`, in the strip. -/
def eqnAt (h n : ℕ) (μ : A) (φ : Cell → A) (q : Cell) : Prop :=
  extS h n φ (q.1 + 1, q.2) + extS h n φ (q.1 - 1, q.2)
    + μ * (extS h n φ (q.1, q.2 + 1) + extS h n φ (q.1, q.2 - 1)) = 0

/-- A forward solution: (★) at all Q-cells of the strip with level `> -n`. -/
def IsFwd (h n : ℕ) (μ : A) (φ : Cell → A) : Prop :=
  ∀ q : Cell, (lvl q - n) % 2 = 1 → inStrip h n q → -(n : ℤ) < lvl q → eqnAt h n μ φ q

end Ring

/-! ### The rings `A = ℂ[X] / (X - μ₀)^k` -/

/-- `ℂ[X] / ((X - μ₀)^k)`. -/
abbrev Ak (μ₀ : ℂ) (k : ℕ) : Type := ℂ[X] ⧸ Ideal.span {(X - C μ₀) ^ k}

/-- The class of `X` in `Ak`. -/
noncomputable def Xbar (μ₀ : ℂ) (k : ℕ) : Ak μ₀ k := Ideal.Quotient.mk _ X

/-- Kernel of a polynomial matrix over `Ak`, as a `ℂ`-vector space. -/
noncomputable def kerA {ι κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ[X]) (μ₀ : ℂ) (k : ℕ) :
    Submodule ℂ (κ → Ak μ₀ k) :=
  (LinearMap.ker (Matrix.mulVecLin
    (M.map (Ideal.Quotient.mk (Ideal.span {(X - C μ₀) ^ k}))))).restrictScalars ℂ

/-- Symmetric part of the kernel over `Ak`. -/
def Eplus (h n : ℕ) (μ₀ : ℂ) (k : ℕ) : Submodule ℂ (Cell → Ak μ₀ k) where
  carrier := {φ | φ ∈ kerSub h n (Xbar μ₀ k) ∧ rotF φ = φ}
  add_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨Submodule.add_mem _ h1 h3, by funext c; simp [rotF, ← congrFun h2 c, ← congrFun h4 c] ⟩
  zero_mem' := ⟨Submodule.zero_mem _, rfl⟩
  smul_mem' := by
    rintro a φ ⟨h1, h2⟩
    refine ⟨?_, by funext c; simp [rotF, ← congrFun h2 c]⟩
    have := Submodule.smul_mem (kerSub h n (Xbar μ₀ k)) (algebraMap ℂ (Ak μ₀ k) a) h1
    simpa [Algebra.algebraMap_eq_smul_one, Pi.smul_def] using this

/-- Antisymmetric part of the kernel over `Ak`. -/
def Eminus (h n : ℕ) (μ₀ : ℂ) (k : ℕ) : Submodule ℂ (Cell → Ak μ₀ k) where
  carrier := {φ | φ ∈ kerSub h n (Xbar μ₀ k) ∧ rotF φ = -φ}
  add_mem' := by
    rintro φ ψ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨Submodule.add_mem _ h1 h3, ?_⟩
    funext c
    have e1 := congrFun h2 c
    have e2 := congrFun h4 c
    simp only [rotF, Pi.neg_apply, Pi.add_apply] at e1 e2 ⊢
    rw [e1, e2]; ring
  zero_mem' := ⟨Submodule.zero_mem _, by funext c; simp [rotF]⟩
  smul_mem' := by
    rintro a φ ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := Submodule.smul_mem (kerSub h n (Xbar μ₀ k)) (algebraMap ℂ (Ak μ₀ k) a) h1
      simpa [Algebra.algebraMap_eq_smul_one, Pi.smul_def] using this
    · funext c
      have e1 := congrFun h2 c
      simp only [rotF, Pi.neg_apply, Pi.smul_apply] at e1 ⊢
      rw [e1]; simp

/-- The matrix on symmetric functions, over `ℂ[X]`, for enumerations `q`, `p` of `Qup`, `Pup`. -/
noncomputable def MpC {m : ℕ} (q p : Fin m → Cell) : Matrix (Fin m) (Fin m) ℂ[X] :=
  Matrix.of fun i j => (wtP (q i) (p j)).map (Int.castRingHom ℂ)

/-- The matrix on antisymmetric functions, over `ℂ[X]`. -/
noncomputable def MmC {m : ℕ} (q p : Fin m → Cell) : Matrix (Fin m) (Fin m) ℂ[X] :=
  Matrix.of fun i j => (wtM (q i) (p j)).map (Int.castRingHom ℂ)

/-- `q` enumerates the finset `S` without repetition. -/
def Enum {ι : Type*} (S : Finset Cell) (q : ι → Cell) : Prop :=
  Function.Injective q ∧ ∀ x, x ∈ S ↔ ∃ i, q i = x

end QPillow
