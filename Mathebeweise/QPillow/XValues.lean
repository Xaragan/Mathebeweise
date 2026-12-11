/-
Concrete values of the small number `sChi h n = |χ_r(i)|²` against Hanusa's OEIS tables
(A112835, A112838, A112841, A112844), by kernel computation on a Gaussian-integer model.
-/
import Mathebeweise.QPillow.XDefs

open Polynomial

namespace QPillow

namespace XValues

/-- Laplace expansion along the first row, computable. -/
def detL {R : Type*} [CommRing R] : ∀ k : ℕ, Matrix (Fin k) (Fin k) R → R
  | 0, _ => 1
  | k + 1, M => ∑ j : Fin (k + 1), (-1) ^ (j : ℕ) * M 0 j * detL k (M.submatrix Fin.succ j.succAbove)

theorem det_eq_detL {R : Type*} [CommRing R] : ∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) R),
    M.det = detL k M
  | 0, M => by simp [detL]
  | k + 1, M => by
    rw [Matrix.det_succ_row_zero, detL]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [det_eq_detL k]

/-- The element `i`. -/
def gI : GaussianInt := ⟨0, 1⟩

/-- `Bcyl` evaluated at `i`. -/
def Bg (h n : ℕ) : Matrix (Fin (n + h - 1 + 1)) (Fin (n + h - 1)) GaussianInt :=
  Matrix.of fun i j =>
    (if siteQ h n i + 1 = siteP h n j ∨ siteQ h n i - 1 = siteP h n j then 1 else 0) +
    (if siteQ h n i + (2 * (h : ℤ) - 1) = siteP h n j ∨
        siteQ h n i - (2 * (h : ℤ) - 1) = siteP h n j then gI else 0)

/-- `Fchi` evaluated at `i`. -/
def Fg (h n : ℕ) : Matrix (Fin ((n + h) / 2)) (Fin ((n + h) / 2)) GaussianInt :=
  Matrix.of fun i j =>
    if hj : (j : ℕ) < n + h - 1 then
      Bg h n ⟨n + h - 1 - i, by omega⟩ ⟨n + h - 1 - 1 - j, by omega⟩ +
        (if 2 * (j : ℕ) + 1 = n + h - 1 then 0
         else ((piS h n : ℤ) : GaussianInt) * Bg h n ⟨n + h - 1 - i, by omega⟩ ⟨j, hj⟩)
    else 0

theorem evG_Bcyl (h n : ℕ) (i : Fin (n + h - 1 + 1)) (j : Fin (n + h - 1)) :
    evG (Bcyl h n i j) = Bg h n i j := by
  simp only [Bcyl, Bg, Matrix.of_apply, map_add]
  congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp [evG, gI]

theorem map_Fchi (h n : ℕ) : (Fchi h n).map evG = Fg h n := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, Fchi, Fg, Matrix.of_apply]
  split_ifs with h1 h2
  · simp [evG_Bcyl]
  · simp [evG_Bcyl]
  · simp

/-- The computable model. -/
def sModel (h n : ℕ) : ℕ := (Zsqrtd.norm (detL _ (Fg h n))).natAbs

theorem sChi_eq_sModel (h n : ℕ) : sChi h n = sModel h n := by
  unfold sChi sModel chi
  rw [← det_eq_detL, ← map_Fchi]
  congr 2
  exact (RingHom.map_det (evG : ℤ[X] →+* GaussianInt) (Fchi h n))

end XValues

open XValues

/-! ### `h = 3` (q = 5, A112838) -/

theorem sChi_3_1 : sChi 3 1 = 2 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_3_2 : sChi 3 2 = 5 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_3_3 : sChi 3 3 = 13 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_3_4 : sChi 3 4 = 13 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_3_5 : sChi 3 5 = 29 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_3_6 : sChi 3 6 = 34 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_3_7 : sChi 3 7 = 100 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_3_8 : sChi 3 8 = 130 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_3_9 : sChi 3 9 = 305 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_3_10 : sChi 3 10 = 361 := by rw [sChi_eq_sModel]; decide +kernel

/-! ### `h = 2` (q = 3, A112835) -/

theorem sChi_2_1 : sChi 2 1 = 2 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_2_2 : sChi 2 2 = 5 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_2_3 : sChi 2 3 = 5 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_2_4 : sChi 2 4 = 13 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_2_5 : sChi 2 5 = 16 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_2_6 : sChi 2 6 = 37 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_2_7 : sChi 2 7 = 45 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_2_8 : sChi 2 8 = 109 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_2_9 : sChi 2 9 = 130 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_2_10 : sChi 2 10 = 313 := by rw [sChi_eq_sModel]; decide +kernel

/-! ### `h = 4` (q = 7, A112841) -/

theorem sChi_4_1 : sChi 4 1 = 2 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_4_2 : sChi 4 2 = 5 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_4_3 : sChi 4 3 = 13 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_4_4 : sChi 4 4 = 34 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_4_5 : sChi 4 5 = 34 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_4_6 : sChi 4 6 = 74 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_4_7 : sChi 4 7 = 73 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_4_8 : sChi 4 8 = 193 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_4_9 : sChi 4 9 = 256 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_4_10 : sChi 4 10 = 793 := by rw [sChi_eq_sModel]; decide +kernel

/-! ### `h = 5` (q = 9, A112844) -/

theorem sChi_5_1 : sChi 5 1 = 2 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_5_2 : sChi 5 2 = 5 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_5_3 : sChi 5 3 = 13 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_5_4 : sChi 5 4 = 34 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_5_5 : sChi 5 5 = 89 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_5_6 : sChi 5 6 = 89 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_5_7 : sChi 5 7 = 193 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_5_8 : sChi 5 8 = 185 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_5_9 : sChi 5 9 = 410 := by rw [sChi_eq_sModel]; decide +kernel
theorem sChi_5_10 : sChi 5 10 = 482 := by rw [sChi_eq_sModel]; decide +kernel

end QPillow
