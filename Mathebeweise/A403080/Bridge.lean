import Mathebeweise.A403080.Defs

/-!
# Brücke: Teilgraphen ↔ Partnerfunktionen

Perfekte Matchings als `SimpleGraph.Subgraph` (Mathlib) entsprechen genau den
Partnerfunktionen `σ` mit `IsMatchFn σ`. Ein Matching mit `D` Diagonalkanten hat
`2 * D` diagonal gepaarte Zellen.
-/

namespace A403080

variable {n : ℕ}

/-- Die Partnerfunktion eines perfekten Matchings. -/
noncomputable def partner (M : (G n).Subgraph) (hM : M.IsPerfectMatching) (v : Cell n) :
    Cell n :=
  (hM.1 (hM.2 v)).choose

theorem adj_iff_partner (M : (G n).Subgraph) (hM : M.IsPerfectMatching) (v w : Cell n) :
    M.Adj v w ↔ partner M hM v = w := by
  have h := (hM.1 (hM.2 v)).choose_spec
  constructor
  · intro hw
    exact (h.2 w hw).symm
  · rintro rfl
    exact h.1

/-- Die diagonal gepaarten Zellen sind genau die Endpunkte der Diagonalkanten. -/
theorem diag_count (M : (G n).Subgraph) (σ : Cell n → Cell n)
    (h : ∀ v w, M.Adj v w ↔ σ v = w) :
    Set.ncard {v : Cell n | DiagAdj v (σ v)} = 2 * (diagEdgeSet M).ncard := by
  have hinv : ∀ v, σ (σ v) = v := fun v => (h (σ v) v).1 ((h v (σ v)).2 rfl).symm
  obtain ⟨L, hL⟩ : ∃ L : Set (Cell n),
      L = {v | v.1.val + 1 = (σ v).1.val ∧ v.2.val + 1 = (σ v).2.val} := ⟨_, rfl⟩
  have memL : ∀ v, v ∈ L ↔ (v.1.val + 1 = (σ v).1.val ∧ v.2.val + 1 = (σ v).2.val) := by
    intro v; rw [hL]; rfl
  have hS : {v : Cell n | DiagAdj v (σ v)} = L ∪ σ '' L := by
    ext v
    constructor
    · rintro (h1 | h1)
      · exact Or.inl ((memL v).2 h1)
      · exact Or.inr ⟨σ v, (memL _).2 (by rw [hinv]; exact h1), hinv v⟩
    · rintro (h1 | ⟨w, hw, rfl⟩)
      · exact Or.inl ((memL v).1 h1)
      · refine Or.inr ?_
        rw [hinv]
        exact (memL w).1 hw
  have hdisj : Disjoint L (σ '' L) := by
    rw [Set.disjoint_left]
    rintro a ha ⟨w, hw, rfl⟩
    have h1 := (memL _).1 ha
    have h2 := (memL _).1 hw
    rw [hinv] at h1
    omega
  have hE : diagEdgeSet M = (fun v => s(v, σ v)) '' L := by
    ext e
    constructor
    · rintro ⟨he, a, b, rfl, hab⟩
      have hadj : M.Adj a b := SimpleGraph.Subgraph.mem_edgeSet.1 he
      rcases hab with h1 | h1
      · have hσ := (h a b).1 hadj
        refine ⟨a, (memL a).2 (by rw [hσ]; exact h1), ?_⟩
        change s(a, σ a) = s(a, b)
        rw [hσ]
      · have hσ := (h b a).1 hadj.symm
        refine ⟨b, (memL b).2 (by rw [hσ]; exact h1), ?_⟩
        change s(b, σ b) = s(a, b)
        rw [hσ]
        exact Sym2.eq_swap
    · rintro ⟨v, hv, rfl⟩
      exact ⟨SimpleGraph.Subgraph.mem_edgeSet.2 ((h v _).2 rfl), v, σ v, rfl,
        Or.inl ((memL v).1 hv)⟩
  have hinj : Set.InjOn (fun v => s(v, σ v)) L := by
    intro v hv v' hv' heq
    have heq' : s(v, σ v) = s(v', σ v') := heq
    rcases Sym2.eq_iff.1 heq' with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have a := (memL v).1 hv
      have b := (memL v').1 hv'
      rw [h2] at a
      rw [← h1] at b
      omega
  rw [hS, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective L (Function.LeftInverse.injective hinv), hE,
    hinj.ncard_image]
  omega

theorem bridge (n D : ℕ) :
    Set.ncard {M : (G n).Subgraph | M.IsPerfectMatching ∧ (diagEdgeSet M).ncard = D} =
    Set.ncard {σ : Cell n → Cell n |
      IsMatchFn σ ∧ Set.ncard {v : Cell n | DiagAdj v (σ v)} = 2 * D} := by
  refine Set.ncard_congr (fun M hM => partner M hM.1) ?_ ?_ ?_
  · intro M hM
    have hadj := adj_iff_partner M hM.1
    refine ⟨⟨fun v => (hadj _ v).1 ((hadj v _).2 rfl).symm,
      fun v => M.adj_sub ((hadj v _).2 rfl)⟩, ?_⟩
    rw [diag_count M _ hadj, hM.2]
  · intro M M' hM hM' heq
    have heq' : partner M hM.1 = partner M' hM'.1 := heq
    refine SimpleGraph.Subgraph.ext ?_ ?_
    · ext v
      exact ⟨fun _ => hM'.1.2 v, fun _ => hM.1.2 v⟩
    · ext v w
      rw [adj_iff_partner M hM.1, adj_iff_partner M' hM'.1, heq']
  · intro σ hσ
    let M : (G n).Subgraph :=
      { verts := Set.univ
        Adj := fun v w => σ v = w
        adj_sub := by
          intro v w hvw
          subst hvw
          exact hσ.1.2 v
        edge_vert := fun _ => Set.mem_univ _
        symm := ⟨by
          intro v w hvw
          subst hvw
          exact hσ.1.1 v⟩ }
    have hP : M.IsPerfectMatching :=
      ⟨fun v _ => ⟨σ v, rfl, fun w (hw : σ v = w) => Eq.symm hw⟩, fun v => Set.mem_univ v⟩
    have hpart : partner M hP = σ := by
      funext v
      exact (adj_iff_partner M hP v (σ v)).1 rfl
    have hadj : ∀ v w, M.Adj v w ↔ σ v = w := fun v w => Iff.rfl
    refine ⟨M, ⟨hP, ?_⟩, hpart⟩
    have := diag_count M σ hadj
    rw [hσ.2] at this
    omega

#print axioms A403080.bridge

end A403080
