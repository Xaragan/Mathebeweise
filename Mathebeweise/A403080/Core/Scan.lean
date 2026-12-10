import Mathebeweise.A403080.Core.Basic

/-!
# Kern, Teil 3: Struktur eines Matchings mit genau `2n` Gitterkanten (Blaupause §2–§4)
-/

namespace A403080.Core

variable {n : ℕ} {σ : Cell n → Cell n}

/-- Die letzte Zelle einer Linie. -/
theorem exists_last (L : ℕ) (h1 : 1 ≤ L) (h2 : L < 4 * n) :
    ∃ z : Cell n, ln z = L ∧ (z.1.val + 1 = 2 * n ∨ z.2.val + 1 = 2 * n) := by
  by_cases h : L ≤ 2 * n
  · refine ⟨(⟨2 * n - 1, by omega⟩, ⟨L - 1, by omega⟩), ?_, Or.inl ?_⟩
    · change (L - 1) + 2 * n - (2 * n - 1) = L
      omega
    · change (2 * n - 1) + 1 = 2 * n
      omega
  · refine ⟨(⟨4 * n - 1 - L, by omega⟩, ⟨2 * n - 1, by omega⟩), ?_, Or.inr ?_⟩
    · change (2 * n - 1) + 2 * n - (4 * n - 1 - L) = L
      omega
    · change (2 * n - 1) + 1 = 2 * n
      omega

/-- Eine Zelle an Position `0` ist nicht nach unten diagonal gepaart. -/
theorem not_down_of_pos_zero (w : Cell n) (hp : pos w = 0) :
    ¬ ((σ w).1.val + 1 = w.1.val ∧ DiagAdj w (σ w)) := by
  rintro ⟨h1, h2⟩
  unfold pos at hp
  unfold DiagAdj at h2
  omega

theorem scan_aux (hσ : IsMatchFn σ) (a : ℕ) : ∀ k : ℕ, ∀ v : Cell n, pos v = k → a ≤ pos v →
    (∀ w, ln w = ln v → a ≤ pos w → pos w < pos v → DiagAdj w (σ w)) →
    (∀ w, ln w = ln v → pos w = a → ¬ ((σ w).1.val + 1 = w.1.val ∧ DiagAdj w (σ w))) →
    (DiagAdj v (σ v) → ((pos v - a) % 2 = 0 ↔ (σ v).1.val = v.1.val + 1)) ∧
    (GridAdj v (σ v) → (pos v - a) % 2 = 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v hk hav H1 H2
    by_cases hka : pos v = a
    · refine ⟨fun hd => ?_, fun _ => by omega⟩
      have h2 := H2 v rfl hka
      have hup : (σ v).1.val = v.1.val + 1 := by
        by_contra hc
        apply h2
        refine ⟨?_, hd⟩
        unfold DiagAdj at hd
        omega
      exact ⟨fun _ => hup, fun _ => by omega⟩
    · have hv1 : 0 < v.1.val := by unfold pos at hka hav; omega
      have hv2 : 0 < v.2.val := by unfold pos at hka hav; omega
      obtain ⟨w, hw1, hw2⟩ : ∃ w : Cell n, w.1.val = v.1.val - 1 ∧ w.2.val = v.2.val - 1 :=
        ⟨(⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩), rfl, rfl⟩
      have hlw : ln w = ln v := by unfold ln; omega
      have hpw : pos w = pos v - 1 := by unfold pos; omega
      have hdw : DiagAdj w (σ w) := H1 w hlw (by omega) (by omega)
      have IH := ih (pos w) (by omega) w rfl (by omega)
        (fun u hu h1 h2 => H1 u (hu.trans hlw) h1 (by omega))
        (fun u hu h1 => H2 u (hu.trans hlw) h1)
      have IH1 := IH.1 hdw
      have key : (σ w).1.val = w.1.val + 1 → σ w = v := by
        intro h
        unfold DiagAdj at hdw
        apply Prod.ext <;> apply Fin.ext <;> omega
      constructor
      · intro hd
        constructor
        · intro hev
          have hne : σ w ≠ v := by
            intro h
            have := IH1.2 (by rw [h]; omega)
            omega
          have hne2 : σ v ≠ w := fun h => hne (by rw [← h, hσ.1])
          by_contra hc
          apply hne2
          unfold DiagAdj at hd
          apply Prod.ext <;> apply Fin.ext <;> omega
        · intro hup
          by_contra hodd
          have e1 : σ w = v := key (IH1.1 (by omega))
          have e2 : σ v = w := by rw [← e1, hσ.1]
          rw [e2] at hup
          omega
      · intro hg
        by_contra hodd
        have e1 : σ w = v := key (IH1.1 (by omega))
        have e2 : σ v = w := by rw [← e1, hσ.1]
        apply grid_not_diag hg
        rw [e2]
        unfold DiagAdj
        right
        omega

/-- Blaupause §4, Regel (U), in Abschnittsform: Sind ab Position `a` alle Zellen der Linie
unterhalb von `v` diagonal gepaart und ist die Zelle an Position `a` nicht nach unten gepaart,
so gilt: ist `v` diagonal gepaart, dann nach oben genau wenn `pos v - a` gerade ist;
ist `v` gittergepaart, dann ist `pos v - a` gerade. -/
theorem scan (hσ : IsMatchFn σ) (a : ℕ) (v : Cell n) (hav : a ≤ pos v)
    (H1 : ∀ w, ln w = ln v → a ≤ pos w → pos w < pos v → DiagAdj w (σ w))
    (H2 : ∀ w, ln w = ln v → pos w = a → ¬ ((σ w).1.val + 1 = w.1.val ∧ DiagAdj w (σ w))) :
    (DiagAdj v (σ v) → ((pos v - a) % 2 = 0 ↔ (σ v).1.val = v.1.val + 1)) ∧
    (GridAdj v (σ v) → (pos v - a) % 2 = 0) :=
  scan_aux hσ a (pos v) v rfl hav H1 H2

/-- Blaupause §2, (P) für ungerade Linien: jede ungerade Linie enthält eine gittergepaarte
Zelle. -/
theorem odd_line_has_grid (hσ : IsMatchFn σ) (L : ℕ) (hL : L % 2 = 1) (hL2 : L < 4 * n) :
    ∃ v : Cell n, ln v = L ∧ GridAdj v (σ v) := by
  by_contra hno
  have hall : ∀ w : Cell n, ln w = L → DiagAdj w (σ w) := by
    intro w hw
    rcases adj_cases hσ w with h | h
    · exact absurd ⟨w, hw, h⟩ hno
    · exact h
  obtain ⟨z, hz, hlast⟩ := exists_last (n := n) L (by omega) hL2
  have hd := hall z hz
  have S := (scan hσ 0 z (Nat.zero_le _) (fun w hw _ _ => hall w (hw.trans hz))
    (fun w _ hp => not_down_of_pos_zero w hp)).1 hd
  have hup : (σ z).1.val = z.1.val + 1 := S.1 (by unfold ln pos at *; omega)
  unfold DiagAdj at hd
  omega

/-- Blaupause §2, (E): bei genau `4n(n-1)` diagonal gepaarten Zellen enthält jede ungerade
Linie höchstens (also genau) eine gittergepaarte Zelle. -/
theorem odd_line_unique (hσ : IsMatchFn σ)
    (hc : Set.ncard {v : Cell n | DiagAdj v (σ v)} = 4 * (n * (n - 1)))
    {v w : Cell n} (hv : GridAdj v (σ v)) (hw : GridAdj w (σ w)) (hL : ln v = ln w)
    (hodd : ln v % 2 = 1) : v = w := by
  classical
  have hDc : (Finset.univ.filter (fun v : Cell n => DiagAdj v (σ v))).card
      = 4 * (n * (n - 1)) := by
    rw [← hc, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  have hGD : (Finset.univ.filter (fun v : Cell n => GridAdj v (σ v))).card
      + (Finset.univ.filter (fun v : Cell n => DiagAdj v (σ v))).card = (2 * n) * (2 * n) := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Cell n)))
      (fun v => GridAdj v (σ v))
    have e : Finset.univ.filter (fun v : Cell n => ¬ GridAdj v (σ v))
        = Finset.univ.filter (fun v : Cell n => DiagAdj v (σ v)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        rcases adj_cases hσ x with h' | h'
        · exact absurd h' h
        · exact h'
      · intro h h'
        exact grid_not_diag h' h
    rw [e] at h
    rw [h]
    simp [Finset.card_univ, Fintype.card_prod]
  have hG : (Finset.univ.filter (fun v : Cell n => GridAdj v (σ v))).card = 4 * n := by
    rw [hDc] at hGD
    rcases n with _ | m
    · omega
    · simp only [Nat.add_sub_cancel] at hGD
      nlinarith
  have hAB := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun v : Cell n => GridAdj v (σ v))) (fun v => ln v % 2 = 1)
  have hEq : ((Finset.univ.filter (fun v : Cell n => GridAdj v (σ v))).filter
        (fun v => ln v % 2 = 1)).card
      = ((Finset.univ.filter (fun v : Cell n => GridAdj v (σ v))).filter
        (fun v => ¬ ln v % 2 = 1)).card := by
    apply Finset.card_nbij' σ σ
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hx ⊢
      exact ⟨grid_partner hσ hx.1, by have := grid_ln hx.1; omega⟩
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq] at hx ⊢
      exact ⟨grid_partner hσ hx.1, by have := grid_ln hx.1; omega⟩
    · intro x _
      exact hσ.1 x
    · intro x _
      exact hσ.1 x
  have hinj := Finset.injOn_of_surjOn_of_card_le
    (s := (Finset.univ.filter (fun v : Cell n => GridAdj v (σ v))).filter (fun v => ln v % 2 = 1))
    (t := Finset.range (2 * n)) (fun v => ln v / 2)
    (by
      intro x hx
      simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio] at hx ⊢
      have := pos_lt x
      omega)
    (by
      intro k hk
      simp only [Finset.coe_range, Set.mem_Iio] at hk
      obtain ⟨u, hu, hug⟩ := odd_line_has_grid hσ (2 * k + 1) (by omega) (by omega)
      refine ⟨u, ?_, ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq]
        exact ⟨hug, by omega⟩
      · change ln u / 2 = k
        omega)
    (by rw [Finset.card_range]; omega)
  have hvA : v ∈ ((Finset.univ.filter (fun v : Cell n => GridAdj v (σ v))).filter
      (fun v => ln v % 2 = 1)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hv, hodd⟩
  have hwA : w ∈ ((Finset.univ.filter (fun v : Cell n => GridAdj v (σ v))).filter
      (fun v => ln v % 2 = 1)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hw, by omega⟩
  exact hinj hvA hwA (by change ln v / 2 = ln w / 2; rw [hL])

/-- Blaupause §3, (G), erste Hälfte: auf einer geraden Linie liegt nie genau eine
gittergepaarte Zelle. -/
theorem even_line_two (hσ : IsMatchFn σ) {v : Cell n} (hv : GridAdj v (σ v))
    (hev : ln v % 2 = 0) : ∃ w, w ≠ v ∧ ln w = ln v ∧ GridAdj w (σ w) := by
  by_contra hno
  have honly : ∀ w, ln w = ln v → pos w ≠ pos v → DiagAdj w (σ w) := by
    intro w hw hne
    rcases adj_cases hσ w with h | h
    · exact absurd ⟨w, fun e => hne (by rw [e]), hw, h⟩ hno
    · exact h
  have S0 := (scan hσ 0 v (Nat.zero_le _) (fun w hw _ hlt => honly w hw (by omega))
    (fun w _ hp => not_down_of_pos_zero w hp)).2 hv
  have hl1 := pos_lt v
  obtain ⟨z, hz, hlast⟩ := exists_last (n := n) (ln v) (by omega) (by omega)
  by_cases hzv : pos z = pos v
  · unfold ln pos at *; omega
  · have hpz : pos v < pos z := by
      unfold ln pos at *; omega
    have hdz := honly z hz hzv
    have H2' : ∀ w, ln w = ln z → pos w = pos v + 1 →
        ¬ ((σ w).1.val + 1 = w.1.val ∧ DiagAdj w (σ w)) := by
      rintro w hw hp ⟨h1, h2⟩
      have e1 : σ w = v := by
        apply cell_ext
        · rw [(diag_ln_pos h2).1, hw, hz]
        · unfold pos DiagAdj at *; omega
      have e2 : σ v = w := by rw [← e1, hσ.1]
      apply grid_not_diag hv
      rw [e2, ← e1]
      exact h2.symm
    have S := (scan hσ (pos v + 1) z (by omega)
      (fun w hw h1 _ => honly w (hw.trans hz) (by omega)) H2').1 hdz
    have hnu : ¬ (σ z).1.val = z.1.val + 1 := by unfold DiagAdj at hdz; omega
    have hpar : (pos z - (pos v + 1)) % 2 ≠ 0 := fun h => hnu (S.1 h)
    unfold ln pos at *; omega

theorem direction_aux (hσ : IsMatchFn σ)
    (hc : Set.ncard {v : Cell n | DiagAdj v (σ v)} = 4 * (n * (n - 1))) :
    ∀ m : ℕ, ∀ v : Cell n, ln v = m → GridAdj v (σ v) → ln v % 2 = 1 → ln (σ v) % 4 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hm hv hodd
    by_contra hne
    have hgl := grid_ln hv
    have hpl := (pos_lt (σ v)).1
    have hu : GridAdj (σ v) (σ (σ v)) := grid_partner hσ hv
    have h0 : ln (σ v) % 4 = 0 := by omega
    by_cases hm4 : m % 4 = 1
    · have hlu : ln (σ v) + 1 = m := by omega
      obtain ⟨w', hw'ne, hw'l, hw'g⟩ := even_line_two hσ hu (by omega)
      have hsg := grid_partner hσ hw'g
      rcases grid_ln hw'g with h | h
      · have e : σ w' = v := odd_line_unique hσ hc hsg hv (by omega) (by omega)
        apply hw'ne
        rw [← e, hσ.1]
      · have := ih (ln (σ w')) (by omega) (σ w') rfl hsg (by omega)
        rw [hσ.1] at this
        omega
    · have hm3 : m % 4 = 3 := by omega
      have hlu : ln (σ v) = m + 1 := by omega
      obtain ⟨g, hgl', hgg⟩ := odd_line_has_grid hσ (m - 2) (by omega)
        (by have := pos_lt v; omega)
      have hsg2 := ih (m - 2) (by omega) g hgl' hgg (by omega)
      have hsgl : ln (σ g) = m - 1 := by have := grid_ln hgg; omega
      have hgp := grid_partner hσ hgg
      obtain ⟨w', hw'ne, hw'l, hw'g⟩ := even_line_two hσ hgp (by omega)
      have hsg := grid_partner hσ hw'g
      rcases grid_ln hw'g with h | h
      · have e : σ w' = v := odd_line_unique hσ hc hsg hv (by omega) (by omega)
        have e2 : σ v = w' := by rw [← e, hσ.1]
        rw [e2] at hlu
        omega
      · have e : σ w' = g := odd_line_unique hσ hc hsg hgg (by omega) (by omega)
        apply hw'ne
        rw [← e, hσ.1]

/-- Blaupause §3: die Richtungen sind erzwungen. Die gittergepaarte Zelle einer ungeraden
Linie hat ihren Partner auf einer Nabenlinie (`ln % 4 = 2`). -/
theorem direction (hσ : IsMatchFn σ)
    (hc : Set.ncard {v : Cell n | DiagAdj v (σ v)} = 4 * (n * (n - 1)))
    {v : Cell n} (hv : GridAdj v (σ v)) (hodd : ln v % 2 = 1) : ln (σ v) % 4 = 2 :=
  direction_aux hσ hc (ln v) v rfl hv hodd

/-- Die gittergepaarte Zelle einer ungeraden Linie steht an gerader Position. -/
theorem odd_grid_pos_even (hσ : IsMatchFn σ)
    (hc : Set.ncard {v : Cell n | DiagAdj v (σ v)} = 4 * (n * (n - 1)))
    {g : Cell n} (hg : GridAdj g (σ g)) (hodd : ln g % 2 = 1) : pos g % 2 = 0 := by
  have S := (scan hσ 0 g (Nat.zero_le _) (fun w hw _ hlt => by
    rcases adj_cases hσ w with h | h
    · have e : w = g := odd_line_unique hσ hc h hg hw (by omega)
      rw [e] at hlt
      omega
    · exact h) (fun w _ hp => not_down_of_pos_zero w hp)).2 hg
  omega

/-- Zwei gittergepaarte Zellen `x` unter `y` auf einer Linie, die keine weiteren
gittergepaarten Zellen enthält: `x` an gerader, `y` an ungerader Position. -/
theorem hub_pair (hσ : IsMatchFn σ) {x y : Cell n} (hl : ln y = ln x)
    (hx : GridAdj x (σ x)) (hy : GridAdj y (σ y)) (hlt : pos x < pos y)
    (hall : ∀ u, ln u = ln x → GridAdj u (σ u) → u = x ∨ u = y) :
    pos x % 2 = 0 ∧ pos y % 2 = 1 := by
  have hd : ∀ w, ln w = ln x → pos w ≠ pos x → pos w ≠ pos y → DiagAdj w (σ w) := by
    intro w hw h1 h2
    rcases adj_cases hσ w with h | h
    · rcases hall w hw h with e | e
      · exact absurd (by rw [e]) h1
      · exact absurd (by rw [e]) h2
    · exact h
  have S0 := (scan hσ 0 x (Nat.zero_le _) (fun w hw _ h => hd w hw (by omega) (by omega))
    (fun w _ hp => not_down_of_pos_zero w hp)).2 hx
  have H2' : ∀ w, ln w = ln y → pos w = pos x + 1 →
      ¬ ((σ w).1.val + 1 = w.1.val ∧ DiagAdj w (σ w)) := by
    rintro w hw hp ⟨h1, h2⟩
    have e1 : σ w = x := by
      apply cell_ext
      · rw [(diag_ln_pos h2).1, hw, hl]
      · unfold pos DiagAdj at *; omega
    have e2 : σ x = w := by rw [← e1, hσ.1]
    apply grid_not_diag hx
    rw [e2, ← e1]
    exact h2.symm
  have S := (scan hσ (pos x + 1) y (by omega)
    (fun w hw h1 h2 => hd w (hw.trans hl) (by omega) (by omega)) H2').2 hy
  omega

/-- Blaupause §3–§5, Zusammenfassung für ein Band: auf der Nabenlinie `4t+2` liegen zwei
gittergepaarte Zellen `x`, `y` an gerader bzw. ungerader Position, `x` unter `y`; ihre Partner
liegen auf den Linien `4t+1` und `4t+3` (in einer der beiden Zuordnungen) an geraden
Positionen. -/
theorem struct (hσ : IsMatchFn σ)
    (hc : Set.ncard {v : Cell n | DiagAdj v (σ v)} = 4 * (n * (n - 1))) (t : Fin n) :
    ∃ x y : Cell n, ln x = 4 * t.val + 2 ∧ ln y = 4 * t.val + 2 ∧ pos x % 2 = 0 ∧ pos y % 2 = 1 ∧
      pos x < pos y ∧ GridAdj x (σ x) ∧ GridAdj y (σ y) ∧
      pos (σ x) % 2 = 0 ∧ pos (σ y) % 2 = 0 ∧
      ((ln (σ x) = 4 * t.val + 1 ∧ ln (σ y) = 4 * t.val + 3) ∨
       (ln (σ x) = 4 * t.val + 3 ∧ ln (σ y) = 4 * t.val + 1)) := by
  have ht := t.isLt
  obtain ⟨g1, hg1, hgg1⟩ := odd_line_has_grid hσ (4 * t.val + 1) (by omega) (by omega)
  obtain ⟨g3, hg3, hgg3⟩ := odd_line_has_grid hσ (4 * t.val + 3) (by omega) (by omega)
  have hl1 : ln (σ g1) = 4 * t.val + 2 := by
    have := direction hσ hc hgg1 (by omega)
    have := grid_ln hgg1
    omega
  have hl3 : ln (σ g3) = 4 * t.val + 2 := by
    have := direction hσ hc hgg3 (by omega)
    have := grid_ln hgg3
    omega
  have hw1g := grid_partner hσ hgg1
  have hw3g := grid_partner hσ hgg3
  have hp1 : pos g1 % 2 = 0 := odd_grid_pos_even hσ hc hgg1 (by omega)
  have hp3 : pos g3 % 2 = 0 := odd_grid_pos_even hσ hc hgg3 (by omega)
  have hall : ∀ u, ln u = 4 * t.val + 2 → GridAdj u (σ u) → u = σ g1 ∨ u = σ g3 := by
    intro u hu hug
    have hp := grid_partner hσ hug
    rcases grid_ln hug with h | h
    · right
      have e : σ u = g3 := odd_line_unique hσ hc hp hgg3 (by omega) (by omega)
      rw [← e, hσ.1]
    · left
      have e : σ u = g1 := odd_line_unique hσ hc hp hgg1 (by omega) (by omega)
      rw [← e, hσ.1]
  have hposne : pos (σ g1) ≠ pos (σ g3) := by
    intro h
    have e : σ g1 = σ g3 := cell_ext (by omega) h
    have e2 : g1 = g3 := matchFn_injective hσ e
    rw [e2] at hg1
    omega
  rcases Nat.lt_or_gt_of_ne hposne with h | h
  · obtain ⟨px, py⟩ := hub_pair hσ (x := σ g1) (y := σ g3) (by omega) hw1g hw3g h
      (fun u hu hug => hall u (by omega) hug)
    refine ⟨σ g1, σ g3, hl1, hl3, px, py, h, hw1g, hw3g, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩ <;>
      rw [hσ.1] <;> assumption
  · obtain ⟨px, py⟩ := hub_pair hσ (x := σ g3) (y := σ g1) (by omega) hw3g hw1g h
      (fun u hu hug => (hall u (by omega) hug).symm)
    refine ⟨σ g3, σ g1, hl3, hl1, px, py, h, hw3g, hw1g, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;>
      rw [hσ.1] <;> assumption

end A403080.Core
