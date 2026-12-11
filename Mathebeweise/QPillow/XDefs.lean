/-
Definitions for the exact theorem (`pillow/q-Kissen-Hanusa-exakt.md`): the folded square block
`F_r` of the cylinder matrix and its determinant `chi`.  FROZEN: do not change.
Here `r = n + h - 1`, the size of the block is `(n + h) / 2 = ⌈r / 2⌉`, and `π = (-1)^(n + h)`.
-/
import Mathebeweise.QPillow.Sharp

open Polynomial

namespace QPillow

/-- The sign `π = (-1)^(r+1) = (-1)^(n+h)`. -/
def piS (h n : ℕ) : ℤ := (-1) ^ (n + h)

theorem piS_sq (h n : ℕ) : piS h n * piS h n = 1 := by
  unfold piS; rw [← mul_pow]; simp

theorem piS_eq (h n : ℕ) : piS h n = 1 ∨ piS h n = -1 := by
  unfold piS; rcases Nat.even_or_odd (n + h) with e | o
  · left; exact e.neg_one_pow
  · right; exact o.neg_one_pow

/-- The folded block: row `i` is the Q-site with index `r - i` (the sites `m' > 0`, largest first),
column `j` is the P-site with index `r - 1 - j` (the sites `m ≥ 0`, largest first), folded with
its mirror image, the P-site with index `j`; the middle site `m = 0` (only for `r` odd) is not
folded. -/
noncomputable def Fchi (h n : ℕ) : Matrix (Fin ((n + h) / 2)) (Fin ((n + h) / 2)) ℤ[X] :=
  Matrix.of fun i j =>
    if hj : (j : ℕ) < n + h - 1 then
      Bcyl h n ⟨n + h - 1 - i, by omega⟩ ⟨n + h - 1 - 1 - j, by omega⟩ +
        (if 2 * (j : ℕ) + 1 = n + h - 1 then 0
         else C (piS h n) * Bcyl h n ⟨n + h - 1 - i, by omega⟩ ⟨j, hj⟩)
    else 0

/-- `χ_r = det F_r`. -/
noncomputable def chi (h n : ℕ) : ℤ[X] := (Fchi h n).det

/-- `D_π`: the determinant on the `rot`-symmetric functions if `π = 1`, on the antisymmetric
ones if `π = -1`. -/
noncomputable def wtPi (h n : ℕ) (a b : Cell) : ℤ[X] := wt0 a b + C (piS h n) * wt0 a (rot b)

/-- The small number `s = |χ_r(i)|²`. -/
noncomputable def sChi (h n : ℕ) : ℕ := (Zsqrtd.norm (evG (chi h n))).natAbs

/-! ### Strip solutions, the module of relations, pairing (for the duality argument) -/

section Ring

variable {A : Type*} [CommRing A]

/-- P-cell of the strip (any level). -/
def IsPS (h n : ℕ) (c : Cell) : Prop := (lvl c - n) % 2 = 0 ∧ inStrip h n c
/-- Q-cell of the strip (any level). -/
def IsQS (h n : ℕ) (c : Cell) : Prop := (lvl c - n) % 2 = 1 ∧ inStrip h n c

/-- A solution on the whole strip: (★) at every Q-cell of the strip. -/
def IsSol (h n : ℕ) (μ : A) (ψ : Cell → A) : Prop := ∀ q, IsQS h n q → eqnAt h n μ ψ q

/-- The basis vector of a cell, `0` outside the strip. -/
noncomputable def sgl (h n : ℕ) (c : Cell) : Cell →₀ A :=
  if inStrip h n c then Finsupp.single c 1 else 0

/-- The relation `g_d` belonging to the cell `d`. -/
noncomputable def gen (h n : ℕ) (μ : A) (d : Cell) : Cell →₀ A :=
  sgl h n (d.1 + 1, d.2) + sgl h n (d.1 - 1, d.2)
    + μ • (sgl h n (d.1, d.2 + 1) + sgl h n (d.1, d.2 - 1))

/-- The module `G` of relations. -/
noncomputable def Grel (h n : ℕ) (μ : A) : Submodule A (Cell →₀ A) :=
  Submodule.span A {g | ∃ d, IsQS h n d ∧ g = gen h n μ d}

/-- The pairing of a finitely supported `a` with a function. -/
noncomputable def pair (a : Cell →₀ A) (φ : Cell → A) : A := a.sum fun c x => x * φ c

/-- The shift `Θ` on finitely supported functions: `e_c ↦ e_{sh c}`. -/
noncomputable def shS (h : ℕ) : (Cell →₀ A) →ₗ[A] (Cell →₀ A) := Finsupp.lmapDomain A A (Shift.sh h)

/-- The rotation on finitely supported functions: `e_c ↦ e_{rot c}`. -/
noncomputable def rotS : (Cell →₀ A) →ₗ[A] (Cell →₀ A) := Finsupp.lmapDomain A A rot

/-- `a` is supported on P-cells of the strip and `(Θ - ε) a ∈ G`. -/
def IsC1 (h n : ℕ) (μ ε : A) (a : Cell →₀ A) : Prop :=
  (∀ c ∈ a.support, IsPS h n c) ∧ shS h a - ε • a ∈ Grel h n μ

/-- The extension of a kernel function to the whole strip. -/
noncomputable def fullExt (h n : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) (μ : A) (φ : kerSub h n μ)
    (c : Cell) : A :=
  if -(n : ℤ) ≤ lvl c then Shift.fwdExt h n hh hn μ φ c
  else Shift.fwdExt h n hh hn μ (rotK h n hh μ φ) (rot c)

end Ring

/-- The shift `T` on the kernel over `Ak`, as a `ℂ`-linear map. -/
noncomputable def TC (h n : ℕ) (μ₀ : ℂ) (k : ℕ) (hh : 1 ≤ h) (hn : 1 ≤ n) :
    kerSub h n (Xbar μ₀ k) →ₗ[ℂ] kerSub h n (Xbar μ₀ k) :=
  (Shift.T0 h n hh hn (Xbar μ₀ k)).restrictScalars ℂ

/-- `χ(εX)` over `ℂ`. -/
noncomputable def chiC (h n : ℕ) (ε : ℤ) : ℂ[X] :=
  ((chi h n).map (Int.castRingHom ℂ)).comp (C (ε : ℂ) * X)

end QPillow
