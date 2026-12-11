/-
Module SB: `D₋(X) = ± D₊(-X)` and `D = D₊ D₋` (Section 6 of `pillow/q-Kissen-Beweis.md`).
-/
import Mathebeweise.QPillow.Common2

open Polynomial

namespace QPillow

/-- The sign `(-1)^y` of a cell. -/
noncomputable def sgn (c : Cell) : ℤ[X] := if c.2 % 2 = 0 then 1 else -1

theorem sgn_rot (b : Cell) : sgn (rot b) = -sgn b := by
  unfold sgn rot
  dsimp only
  split_ifs <;> first | omega | simp

theorem sgn_eq (c : Cell) : sgn c = 1 ∨ sgn c = -1 := by
  unfold sgn
  split_ifs <;> simp

theorem wt0_comp (a b : Cell) : (wt0 a b).comp (-X) = sgn a * sgn b * wt0 a b := by
  by_cases h1 : b = (a.1 + 1, a.2) ∨ b = (a.1 - 1, a.2)
  · have hb : b.2 = a.2 := by rcases h1 with h | h <;> rw [h]
    simp only [wt0, h1, ite_true, sgn, hb]
    split_ifs <;> simp
  · by_cases h2 : b = (a.1, a.2 + 1) ∨ b = (a.1, a.2 - 1)
    · have hb : b.2 = a.2 + 1 ∨ b.2 = a.2 - 1 := by
        rcases h2 with h | h <;> rw [h] <;> simp
      simp only [wt0, h1, h2, ite_true, ite_false, sgn]
      split_ifs <;> first | omega | simp
    · simp [wt0, h1, h2]

theorem wtP_comp (a b : Cell) : (wtP a b).comp (-X) = sgn a * (sgn b * wtM a b) := by
  simp only [wtP, wtM, add_comp, wt0_comp, sgn_rot]
  ring

theorem prod_sgn {m : ℕ} (f : Fin m → Cell) :
    (∏ i, sgn (f i)) = 1 ∨ (∏ i, sgn (f i)) = -1 := by
  apply Finset.prod_induction _ (fun x : ℤ[X] => x = 1 ∨ x = -1)
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · exact Or.inl rfl
  · exact fun i _ => sgn_eq _

theorem detM_eq (m : ℕ) (q p : Fin m → Cell) :
    Matrix.det (Matrix.of fun i j => wtM (q i) (p j))
        = (Matrix.det (Matrix.of fun i j => wtP (q i) (p j))).comp (-X) ∨
    Matrix.det (Matrix.of fun i j => wtM (q i) (p j))
        = -(Matrix.det (Matrix.of fun i j => wtP (q i) (p j))).comp (-X) := by
  have e : (Matrix.det (Matrix.of fun i j => wtP (q i) (p j))).comp (-X)
      = (∏ i, sgn (q i)) * ((∏ j, sgn (p j)) *
          Matrix.det (Matrix.of fun i j => wtM (q i) (p j))) := by
    have h0 : (Matrix.det (Matrix.of fun i j => wtP (q i) (p j))).comp (-X)
        = Polynomial.compRingHom (-X) (Matrix.det (Matrix.of fun i j => wtP (q i) (p j))) := rfl
    rw [h0, RingHom.map_det]
    have h1 : (Polynomial.compRingHom (-X : ℤ[X])).mapMatrix
          (Matrix.of fun i j => wtP (q i) (p j))
        = Matrix.of fun i j => (fun i => sgn (q i)) i *
            (Matrix.of fun i j => (fun j => sgn (p j)) j *
              (Matrix.of fun i j => wtM (q i) (p j)) i j) i j := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Polynomial.coe_compRingHom_apply]
      rw [wtP_comp]
    rw [h1, Matrix.det_mul_column, Matrix.det_mul_row]
  rw [e]
  rcases prod_sgn q with h | h <;> rcases prod_sgn p with h' | h' <;> rw [h, h'] <;> simp

/-! ### Enumerations -/

theorem rot_inj : Function.Injective rot := fun a b hab => by
  have := congrArg rot hab
  rwa [rot_rot, rot_rot] at this

theorem enum_full_aux (S : Finset Cell) (hS : ∀ c, rot c ∈ S ↔ c ∈ S)
    (m : ℕ) (p : Fin m → Cell) (hp : Enum (S.filter fun c => 1 ≤ c.2) p) :
    Enum S (Sum.elim p (rot ∘ p)) := by
  obtain ⟨hinj, hmem⟩ := hp
  have hup : ∀ i, 1 ≤ (p i).2 ∧ p i ∈ S := fun i => by
    have := (hmem (p i)).2 ⟨i, rfl⟩
    rw [Finset.mem_filter] at this
    exact ⟨this.2, this.1⟩
  have hrot2 : ∀ c : Cell, (rot c).2 = 1 - c.2 := fun c => rfl
  refine ⟨?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rintro (i | i) (j | j) hij
    · simp only [Sum.elim_inl] at hij
      rw [hinj hij]
    · simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hij
      have h1 := (hup i).1
      have h2 := (hup j).1
      have h3 := hrot2 (p j)
      rw [← hij] at h3
      omega
    · simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hij
      have h1 := (hup i).1
      have h2 := (hup j).1
      have h3 := hrot2 (p i)
      rw [hij] at h3
      omega
    · simp only [Sum.elim_inr, Function.comp_apply] at hij
      rw [hinj (rot_inj hij)]
  · by_cases hx2 : 1 ≤ x.2
    · obtain ⟨i, hi⟩ := (hmem x).1 (Finset.mem_filter.2 ⟨hx, hx2⟩)
      exact ⟨Sum.inl i, hi⟩
    · have h3 := hrot2 x
      obtain ⟨i, hi⟩ := (hmem (rot x)).1
        (Finset.mem_filter.2 ⟨(hS x).2 hx, by omega⟩)
      refine ⟨Sum.inr i, ?_⟩
      simp only [Sum.elim_inr, Function.comp_apply]
      rw [hi, rot_rot]
  · rintro ⟨i | i, rfl⟩
    · exact (hup i).2
    · simp only [Sum.elim_inr, Function.comp_apply]
      exact (hS _).2 (hup i).2

theorem enum_full_Q (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (q : Fin m → Cell) (hq : Enum (Qup h n) q) :
    Enum (Qcells h n) (Sum.elim q (rot ∘ q)) :=
  enum_full_aux (Qcells h n) (rot_mem_Q h n hh) m q hq

theorem enum_full_P (h n : ℕ) (hh : 1 ≤ h) (m : ℕ) (p : Fin m → Cell) (hp : Enum (Pup h n) p) :
    Enum (Pcells h n) (Sum.elim p (rot ∘ p)) :=
  enum_full_aux (Pcells h n) (rot_mem_P h n hh) m p hp

/-! ### Block determinant -/

theorem wt0_rot_left (a b : Cell) : wt0 (rot a) b = wt0 a (rot b) := by
  have e1 : (b = ((rot a).1 + 1, (rot a).2) ∨ b = ((rot a).1 - 1, (rot a).2)) ↔
      (rot b = (a.1 + 1, a.2) ∨ rot b = (a.1 - 1, a.2)) := by
    simp only [rot, Prod.ext_iff]
    omega
  have e2 : (b = ((rot a).1, (rot a).2 + 1) ∨ b = ((rot a).1, (rot a).2 - 1)) ↔
      (rot b = (a.1, a.2 + 1) ∨ rot b = (a.1, a.2 - 1)) := by
    simp only [rot, Prod.ext_iff]
    omega
  unfold wt0
  simp only [e1, e2]

theorem wt0_rot_rot (a b : Cell) : wt0 (rot a) (rot b) = wt0 a b := by
  rw [wt0_rot_left, rot_rot]

theorem det_fromBlocks_symm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ[X]) :
    (Matrix.fromBlocks A B B A).det = (A + B).det * (A - B).det := by
  have key : Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ[X]) 0 (-1) 1 *
      (Matrix.fromBlocks A B B A * Matrix.fromBlocks 1 0 1 1)
      = Matrix.fromBlocks (A + B) B 0 (A - B) := by
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.one_mul,
      Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul]
    congr 1
    · abel
    · abel
  have h := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁] at h
  simpa using h

theorem det_full (m : ℕ) (q p : Fin m → Cell) :
    Matrix.det (Matrix.of fun (i j : Fin m ⊕ Fin m) =>
        wt0 (Sum.elim q (rot ∘ q) i) (Sum.elim p (rot ∘ p) j))
      = Matrix.det (Matrix.of fun i j => wtP (q i) (p j))
        * Matrix.det (Matrix.of fun i j => wtM (q i) (p j)) := by
  have e : (Matrix.of fun (i j : Fin m ⊕ Fin m) =>
        wt0 (Sum.elim q (rot ∘ q) i) (Sum.elim p (rot ∘ p) j))
      = Matrix.fromBlocks (Matrix.of fun i j => wt0 (q i) (p j))
          (Matrix.of fun i j => wt0 (q i) (rot (p j)))
          (Matrix.of fun i j => wt0 (q i) (rot (p j)))
          (Matrix.of fun i j => wt0 (q i) (p j)) := by
    ext (i | i) (j | j) <;>
      simp [wt0_rot_left, rot_rot]
  rw [e, det_fromBlocks_symm]
  rfl


end QPillow
