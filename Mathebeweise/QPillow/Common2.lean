/-
Shared definitions that need Module G.  DO NOT change.
-/
import Mathebeweise.QPillow.Geom

namespace QPillow

variable {A : Type*} [CommRing A]

/-- The rotation acting on the kernel. -/
def rotK (h n : ℕ) (hh : 1 ≤ h) (μ : A) : kerSub h n μ →ₗ[A] kerSub h n μ where
  toFun φ := ⟨rotF φ.1, rotF_mem_kerSub h n hh μ φ.1 φ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem rotK_apply (h n : ℕ) (hh : 1 ≤ h) (μ : A) (φ : kerSub h n μ) (c : Cell) :
    (rotK h n hh μ φ : Cell → A) c = (φ : Cell → A) (rot c) := rfl

end QPillow
