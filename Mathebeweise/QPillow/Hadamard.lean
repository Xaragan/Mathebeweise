/-
Hadamard's inequality for complex square matrices: the absolute value of the determinant
is at most the product of the Euclidean norms of the rows.
-/
import Mathlib

namespace QPillow

theorem hadamard {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    ‖A.det‖ ≤ ∏ i, Real.sqrt (∑ j, ‖A i j‖ ^ 2) := by
  classical
  let v : Fin r → EuclideanSpace ℂ (Fin r) := fun i => WithLp.toLp 2 (A i)
  have h : Module.finrank ℂ (EuclideanSpace ℂ (Fin r)) = Fintype.card (Fin r) :=
    finrank_euclideanSpace
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis h v
  let e : OrthonormalBasis (Fin r) ℂ (EuclideanSpace ℂ (Fin r)) := EuclideanSpace.basisFun (Fin r) ℂ
  have hA : A.det = e.toBasis.det v := by
    rw [Module.Basis.det_apply, ← Matrix.det_transpose]
    congr 1
  have hmul : e.toBasis.det v = e.toBasis.det b * b.toBasis.det v := by
    rw [Module.Basis.det_apply, Module.Basis.det_apply, Module.Basis.det_apply, ← Matrix.det_mul]
    congr 1
    exact (Module.Basis.toMatrix_mul_toMatrix e.toBasis b.toBasis v).symm
  have h1 : ‖e.toBasis.det b‖ = 1 := e.det_to_matrix_orthonormalBasis b
  rw [hA, hmul, norm_mul, h1, one_mul, InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
  gcongr with i
  calc ‖inner ℂ (b i) (v i)‖ ≤ ‖b i‖ * ‖v i‖ := norm_inner_le_norm _ _
    _ = ‖v i‖ := by rw [b.orthonormal.1 i, one_mul]
    _ = Real.sqrt (∑ j, ‖A i j‖ ^ 2) := by rw [EuclideanSpace.norm_eq]

end QPillow
