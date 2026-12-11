/-
Small values of the number of domino tilings of q-pillows, checked against the OEIS
(q = 5: A112836, q = 7: A112839, q = 9: A112842), by a verified counter.
-/
import Mathebeweise.QPillow.Common

namespace QPillow

namespace Small

/-! ### Tilings of an arbitrary finite region -/

/-- A tiling of a finite region `R`. -/
def IsTilingOf (R : Finset Cell) (T : Finset Domino) : Prop :=
  (∀ d ∈ T, d.cells ⊆ R) ∧ ∀ c ∈ R, (T.filter fun d => c ∈ d.cells).card = 1

instance (R : Finset Cell) (T : Finset Domino) : Decidable (IsTilingOf R T) := by
  unfold IsTilingOf; infer_instance

/-- All tilings of a finite region `R`. -/
def tilingsOf (R : Finset Cell) : Finset (Finset Domino) :=
  ((R ×ˢ (Finset.univ : Finset Bool)).powerset).filter (IsTilingOf R)

theorem numTilings_eq (h n : ℕ) : numTilings h n = (tilingsOf (region h n)).card := rfl

theorem Domino.fst_mem_cells (d : Domino) : d.1 ∈ d.cells := by simp [Domino.cells]

theorem mem_tilingsOf {R : Finset Cell} {T : Finset Domino} :
    T ∈ tilingsOf R ↔ IsTilingOf R T := by
  simp only [tilingsOf, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro h d hd
  simp only [Finset.mem_product, Finset.mem_univ, and_true]
  exact h.1 d hd (Domino.fst_mem_cells d)

theorem IsTilingOf.eq_of_mem {R : Finset Cell} {T : Finset Domino} (h : IsTilingOf R T)
    {d e : Domino} (hd : d ∈ T) (he : e ∈ T) {x : Cell} (hxd : x ∈ d.cells)
    (hxe : x ∈ e.cells) : d = e := by
  have hx : x ∈ R := h.1 d hd hxd
  have h1 := h.2 x hx
  exact Finset.card_le_one.1 h1.le d (by simp [hd, hxd]) e (by simp [he, hxe])

theorem IsTilingOf.erase {R : Finset Cell} {T : Finset Domino} (h : IsTilingOf R T)
    {d : Domino} (hd : d ∈ T) : IsTilingOf (R \ d.cells) (T.erase d) := by
  refine ⟨fun e he x hx => ?_, fun x hx => ?_⟩
  · have he' := Finset.mem_erase.1 he
    exact Finset.mem_sdiff.2 ⟨h.1 e he'.2 hx, fun hxd => he'.1 (h.eq_of_mem he'.2 hd hx hxd)⟩
  · have hx' := Finset.mem_sdiff.1 hx
    rw [← h.2 x hx'.1]
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨fun hed => hx'.2 (hed ▸ h2), h1⟩, h2⟩

theorem IsTilingOf.not_mem {R : Finset Cell} {d : Domino} {T : Finset Domino}
    (h : IsTilingOf (R \ d.cells) T) : d ∉ T := fun hd =>
  (Finset.mem_sdiff.1 (h.1 d hd (Domino.fst_mem_cells d))).2 (Domino.fst_mem_cells d)

theorem IsTilingOf.insert {R : Finset Cell} {d : Domino} {T : Finset Domino}
    (hdR : d.cells ⊆ R) (h : IsTilingOf (R \ d.cells) T) : IsTilingOf R (insert d T) := by
  refine ⟨fun e he => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_insert.1 he with rfl | he
    · exact hdR
    · exact (h.1 e he).trans Finset.sdiff_subset
  · by_cases hxd : x ∈ d.cells
    · simp only [Finset.filter_insert, hxd, ite_true]
      have : T.filter (fun e => x ∈ e.cells) = ∅ := by
        apply Finset.filter_eq_empty_iff.2
        intro e he hxe
        exact (Finset.mem_sdiff.1 (h.1 e he hxe)).2 hxd
      rw [this]; rfl
    · simp only [Finset.filter_insert, hxd, ite_false]
      exact h.2 x (Finset.mem_sdiff.2 ⟨hx, hxd⟩)

/-- Tilings containing a given domino correspond to tilings of the rest. -/
theorem card_filter_mem_tilingsOf {R : Finset Cell} {d : Domino} (hdR : d.cells ⊆ R) :
    ((tilingsOf R).filter fun T => d ∈ T).card = (tilingsOf (R \ d.cells)).card := by
  refine Finset.card_bij' (fun T _ => T.erase d) (fun T _ => insert d T) ?_ ?_ ?_ ?_
  · intro T hT
    have hT' := Finset.mem_filter.1 hT
    exact mem_tilingsOf.2 ((mem_tilingsOf.1 hT'.1).erase hT'.2)
  · intro T hT
    exact Finset.mem_filter.2
      ⟨mem_tilingsOf.2 (IsTilingOf.insert hdR (mem_tilingsOf.1 hT)), Finset.mem_insert_self _ _⟩
  · intro T hT
    exact Finset.insert_erase (Finset.mem_filter.1 hT).2
  · intro T hT
    exact Finset.erase_insert (mem_tilingsOf.1 hT).not_mem

theorem card_filter_mem_tilingsOf' {R : Finset Cell} (c : Cell) (b : Bool) :
    ((tilingsOf R).filter fun T => (c, b) ∈ T).card =
      if Domino.cells (c, b) ⊆ R then (tilingsOf (R \ Domino.cells (c, b))).card else 0 := by
  split_ifs with h
  · exact card_filter_mem_tilingsOf h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro T hT hd
    exact h ((mem_tilingsOf.1 hT).1 _ hd)

/-- The recursion: a cell of `R` whose left and lower neighbours are outside `R` is covered
by the horizontal or by the vertical domino starting at this cell. -/
theorem card_tilingsOf_rec {R : Finset Cell} {c : Cell} (hc : c ∈ R)
    (hl : (c.1 - 1, c.2) ∉ R) (hb : (c.1, c.2 - 1) ∉ R) :
    (tilingsOf R).card =
      (if (c.1 + 1, c.2) ∈ R then (tilingsOf (R \ {c, (c.1 + 1, c.2)})).card else 0) +
      (if (c.1, c.2 + 1) ∈ R then (tilingsOf (R \ {c, (c.1, c.2 + 1)})).card else 0) := by
  have key : ∀ T ∈ tilingsOf R, ((c, true) ∈ T ↔ ¬ (c, false) ∈ T) := by
    intro T hT
    have h := mem_tilingsOf.1 hT
    constructor
    · intro h1 h2
      have := h.eq_of_mem h1 h2 (Domino.fst_mem_cells _) (Domino.fst_mem_cells _)
      simp at this
    · intro h2
      have h1 := h.2 c hc
      obtain ⟨d, hd⟩ := Finset.card_pos.1 (by rw [h1]; exact Nat.one_pos)
      obtain ⟨hdT, hcd⟩ := Finset.mem_filter.1 hd
      have hdR : d.1 ∈ R := h.1 d hdT (Domino.fst_mem_cells d)
      obtain ⟨⟨a, b⟩, o⟩ := d
      cases o
      · simp only [Domino.cells, Finset.mem_insert, Finset.mem_singleton, Bool.false_eq_true,
          ite_false] at hcd
        rcases hcd with rfl | rfl
        · exact absurd hdT h2
        · simp at hl; exact absurd hdR hl
      · simp only [Domino.cells, Finset.mem_insert, Finset.mem_singleton, ite_true] at hcd
        rcases hcd with rfl | rfl
        · exact hdT
        · simp at hb; exact absurd hdR hb
  have hsplit := Finset.card_filter_add_card_filter_not (s := tilingsOf R)
    (fun T => (c, false) ∈ T)
  have hcongr : (tilingsOf R).filter (fun T => ¬ (c, false) ∈ T) =
      (tilingsOf R).filter (fun T => (c, true) ∈ T) :=
    Finset.filter_congr fun T hT => (key T hT).symm
  rw [hcongr, card_filter_mem_tilingsOf', card_filter_mem_tilingsOf'] at hsplit
  rw [← hsplit]
  have e1 : Domino.cells (c, false) = {c, (c.1 + 1, c.2)} := by simp [Domino.cells]
  have e2 : Domino.cells (c, true) = {c, (c.1, c.2 + 1)} := by simp [Domino.cells]
  have s1 : ({c, (c.1 + 1, c.2)} : Finset Cell) ⊆ R ↔ (c.1 + 1, c.2) ∈ R := by
    simp [Finset.insert_subset_iff, hc]
  have s2 : ({c, (c.1, c.2 + 1)} : Finset Cell) ⊆ R ↔ (c.1, c.2 + 1) ∈ R := by
    simp [Finset.insert_subset_iff, hc]
  simp only [e1, e2, s1, s2]

theorem card_tilingsOf_empty : (tilingsOf ∅).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨∅, ?_⟩
  ext T
  simp only [mem_tilingsOf, Finset.mem_singleton]
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro d hd
    exact absurd (h.1 d hd (Domino.fst_mem_cells d)) (Finset.notMem_empty _)
  · rintro rfl
    exact ⟨by simp, by simp⟩

/-! ### A counter on lists -/

/-- Reading order: by row, then by column. -/
def lt (c d : Cell) : Prop := c.2 < d.2 ∨ (c.2 = d.2 ∧ c.1 < d.1)

instance : DecidableRel lt := fun _ _ => by unfold lt; infer_instance

/-- Number of tilings of a list of cells sorted in reading order (`k` is fuel). -/
def count : ℕ → List Cell → ℕ
  | _, [] => 1
  | 0, _ :: _ => 0
  | k + 1, c :: rest =>
    (if (c.1 + 1, c.2) ∈ rest then count k (rest.erase (c.1 + 1, c.2)) else 0) +
    (if (c.1, c.2 + 1) ∈ rest then count k (rest.erase (c.1, c.2 + 1)) else 0)

theorem toFinset_cons_sdiff {c h : Cell} {rest : List Cell} (hn : (c :: rest).Nodup) :
    (c :: rest).toFinset \ {c, h} = (rest.erase h).toFinset := by
  have hn' := List.nodup_cons.1 hn
  ext x
  simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, Finset.mem_insert,
    Finset.mem_singleton, hn'.2.mem_erase_iff]
  by_cases hxc : x = c
  · subst hxc; simp [hn'.1]
  · simp [hxc]; tauto

theorem count_eq : ∀ (k : ℕ) (l : List Cell), l.Pairwise lt → l.length ≤ k →
    count k l = (tilingsOf l.toFinset).card := by
  intro k
  induction k with
  | zero =>
    intro l _ hlen
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 hlen)
    simp [count, card_tilingsOf_empty]
  | succ k ih =>
    intro l hp hlen
    cases l with
    | nil => simp [count, card_tilingsOf_empty]
    | cons c rest =>
      have hp' := List.pairwise_cons.1 hp
      have hnd : (c :: rest).Nodup := hp.imp (by
        rintro a b h rfl
        simp [lt] at h)
      have hc : c ∈ (c :: rest).toFinset := by simp
      have hmem : ∀ d : Cell, ¬ lt c d → d ≠ c → d ∉ (c :: rest).toFinset := by
        intro d h1 h2 h3
        rcases List.mem_cons.1 (List.mem_toFinset.1 h3) with h | h
        · exact h2 h
        · exact h1 (hp'.1 d h)
      have hl : (c.1 - 1, c.2) ∉ (c :: rest).toFinset := by
        apply hmem
        · simp only [lt]; omega
        · intro h; have := congrArg Prod.fst h; simp at this
      have hb : (c.1, c.2 - 1) ∉ (c :: rest).toFinset := by
        apply hmem
        · simp only [lt]; omega
        · intro h; have := congrArg Prod.snd h; simp at this
      have hstep : ∀ h : Cell, h ≠ c →
          (if h ∈ rest then count k (rest.erase h) else 0) =
          (if h ∈ (c :: rest).toFinset then
            (tilingsOf ((c :: rest).toFinset \ {c, h})).card else 0) := by
        intro h hne
        have : h ∈ (c :: rest).toFinset ↔ h ∈ rest := by simp [hne]
        simp only [this]
        split_ifs with hm
        · rw [toFinset_cons_sdiff hnd, ih _ (hp'.2.sublist List.erase_sublist)
            (le_trans List.length_erase_le (Nat.le_of_succ_le_succ hlen))]
        · rfl
      have h1 : ((c.1 + 1, c.2) : Cell) ≠ c := by
        intro h; have := congrArg Prod.fst h; simp at this
      have h2 : ((c.1, c.2 + 1) : Cell) ≠ c := by
        intro h; have := congrArg Prod.snd h; simp at this
      rw [card_tilingsOf_rec hc hl hb, ← hstep _ h1, ← hstep _ h2]
      rfl

/-! ### The pillow as a list -/

def inRegion (h n : ℕ) (c : Cell) : Bool :=
  decide ((1 ≤ c.2 ∧ -(n : ℤ) + (2 * (h : ℤ) - 1) * (c.2 - 1) ≤ c.1 ∧ c.1 ≤ n - c.2) ∨
    (c.2 ≤ 0 ∧ -(n : ℤ) - c.2 ≤ c.1 ∧ c.1 ≤ n - 1 + (2 * (h : ℤ) - 1) * c.2))

/-- The cells of `region h n` in reading order. -/
def cellList (h n : ℕ) : List Cell :=
  (List.range (2 * n + 2)).flatMap fun (j : ℕ) =>
    ((List.range (2 * n + 1)).map fun (i : ℕ) => (((i : ℤ) - n, (j : ℤ) - n) : Cell)).filter
      (inRegion h n)

theorem mem_cellList (h n : ℕ) (x y : ℤ) :
    (x, y) ∈ cellList h n ↔
      ((-(n : ℤ) ≤ x ∧ x ≤ n) ∧ -(n : ℤ) ≤ y ∧ y ≤ n + 1) ∧ inRegion h n (x, y) = true := by
  unfold cellList
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [List.mem_filter, List.mem_map] at h
    obtain ⟨⟨i, hi, he⟩, hr⟩ := h
    rw [List.mem_range] at hi hj
    rw [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨by omega, hr⟩
  · rintro ⟨hb, hr⟩
    refine ⟨(y + n).toNat, List.mem_range.2 (by omega), List.mem_filter.2
      ⟨List.mem_map.2 ⟨(x + n).toNat, List.mem_range.2 (by omega), ?_⟩, hr⟩⟩
    rw [Prod.mk.injEq]
    constructor <;> omega

theorem toFinset_cellList (h n : ℕ) : (cellList h n).toFinset = region h n := by
  ext ⟨x, y⟩
  rw [List.mem_toFinset, mem_cellList]
  simp only [region, inRegion, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    decide_eq_true_eq]

theorem numTilings_eq_count (h n k : ℕ) (hp : (cellList h n).Pairwise lt)
    (hk : (cellList h n).length ≤ k) : numTilings h n = count k (cellList h n) := by
  rw [count_eq k _ hp hk, toFinset_cellList]; rfl

end Small

open _root_.QPillow.Small

theorem numTilings_3_1 : numTilings 3 1 = 2 := by
  rw [numTilings_eq_count 3 1 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_3_2 : numTilings 3 2 = 5 := by
  rw [numTilings_eq_count 3 2 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_3_3 : numTilings 3 3 = 13 := by
  rw [numTilings_eq_count 3 3 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_3_4 : numTilings 3 4 = 52 := by
  rw [numTilings_eq_count 3 4 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_3_5 : numTilings 3 5 = 261 := by
  rw [numTilings_eq_count 3 5 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_3_6 : numTilings 3 6 = 1666 := by
  rw [numTilings_eq_count 3 6 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_3_7 : numTilings 3 7 = 14400 := by
  rw [numTilings_eq_count 3 7 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_4_4 : numTilings 4 4 = 34 := by
  rw [numTilings_eq_count 4 4 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_4_5 : numTilings 4 5 = 136 := by
  rw [numTilings_eq_count 4 5 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_4_6 : numTilings 4 6 = 666 := by
  rw [numTilings_eq_count 4 6 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_4_7 : numTilings 4 7 = 3577 := by
  rw [numTilings_eq_count 4 7 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_5_5 : numTilings 5 5 = 89 := by
  rw [numTilings_eq_count 5 5 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_5_6 : numTilings 5 6 = 356 := by
  rw [numTilings_eq_count 5 6 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_5_7 : numTilings 5 7 = 1737 := by
  rw [numTilings_eq_count 5 7 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
/-- `h = 2` is the Aztec pillow (A112833). -/
theorem numTilings_2_5 : numTilings 2 5 = 1024 := by
  rw [numTilings_eq_count 2 5 200 (by decide +kernel) (by decide +kernel)]; decide +kernel
theorem numTilings_2_6 : numTilings 2 6 = 13357 := by
  rw [numTilings_eq_count 2 6 200 (by decide +kernel) (by decide +kernel)]; decide +kernel

end QPillow
