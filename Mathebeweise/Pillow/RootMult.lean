/-
Module R: a kernel of dimension g at t₀ gives a root of order ≥ g of the determinant.
-/
import Mathlib

open Polynomial

namespace Pillow

theorem pow_dvd_det_of_kernel {m : ℕ} {ι : Type} [Fintype ι]
    (A : Matrix (Fin m) (Fin m) ℂ[X]) (t₀ : ℂ) (v : ι → Fin m → ℂ)
    (hv : LinearIndependent ℂ v)
    (hker : ∀ k, (A.map (Polynomial.eval t₀)).mulVec (v k) = 0) :
    (X - C t₀) ^ Fintype.card ι ∣ A.det := by
  classical
  have hs := hv.linearIndepOn_id
  -- a basis of `Fin m → ℂ` containing all `v k`; its index type is a set of vectors
  let b := Module.Basis.extend hs
  have : Fintype (hs.extend (Set.subset_univ (Set.range v))) :=
    FiniteDimensional.fintypeBasisIndex b
  have hcard : Fintype.card (hs.extend (Set.subset_univ (Set.range v))) = m := by
    rw [← Module.finrank_eq_card_basis b]; simp
  let e : (hs.extend (Set.subset_univ (Set.range v))) ≃ Fin m := Fintype.equivFinOfCardEq hcard
  let U : Matrix (Fin m) (Fin m) ℂ := fun i j => (e.symm j : Fin m → ℂ) i
  have hU : IsUnit U.det := by
    have hUeq : U = (Pi.basisFun ℂ (Fin m)).toMatrix (b.reindex e) := by
      ext i j
      simp [U, Module.Basis.toMatrix_apply, b]
    rw [hUeq]
    have := Module.Basis.invertibleToMatrix (Pi.basisFun ℂ (Fin m)) (b.reindex e)
    exact Matrix.isUnit_det_of_invertible _
  let emb : ι → Fin m := fun k => e ⟨v k, hs.subset_extend _ ⟨k, rfl⟩⟩
  have hemb : Function.Injective emb := by
    intro k k' h
    have h2 := e.injective h
    exact hv.injective (congrArg Subtype.val h2)
  have hUemb : ∀ k i, U i (emb k) = v k i := by
    intro k i
    simp [U, emb]
  let M : Matrix (Fin m) (Fin m) ℂ[X] := A * U.map C
  have hdet : M.det = A.det * C U.det := by
    have h1 : (U.map C).det = C U.det := (RingHom.map_det C U).symm
    simp only [M, Matrix.det_mul, h1]
  have hcol : ∀ k i, (X - C t₀) ∣ M i (emb k) := by
    intro k i
    rw [dvd_iff_isRoot, IsRoot.def]
    have h1 := congrFun (hker k) i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at h1
    simp only [M, Matrix.mul_apply, Matrix.map_apply, eval_finsetSum, eval_mul, eval_C, hUemb]
    exact h1
  have hM : (X - C t₀) ^ Fintype.card ι ∣ M.det := by
    rw [Matrix.det_apply']
    refine Finset.dvd_sum fun σ _ => Dvd.dvd.mul_left ?_ _
    calc (X - C t₀) ^ Fintype.card ι = ∏ _k : ι, (X - C t₀) := by simp
      _ ∣ ∏ k : ι, M (σ (emb k)) (emb k) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun k _ => hcol k _
      _ = ∏ j ∈ Finset.univ.image emb, M (σ j) j :=
          (Finset.prod_image (f := fun j => M (σ j) j) hemb.injOn).symm
      _ ∣ ∏ j, M (σ j) j := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  rw [hdet] at hM
  exact (IsUnit.dvd_mul_right (hU.map C)).mp hM

end Pillow

