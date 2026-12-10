import Mathebeweise.A403080.Core.Recon
import Mathebeweise.A403080.Core.Param

/-!
# Kern, Teil 6: das Matching zu einem Parameter (Blaupause §5, Existenz)
-/

namespace A403080.Core

variable {n : ℕ}

/-- Entfernte gerade Position `x` auf der Nabenlinie. -/
def bX (p : Param n) (t : Fin n) : ℕ := 2 * (p t).2.1.1.val
/-- Entfernte ungerade Position `y` auf der Nabenlinie. -/
def bY (p : Param n) (t : Fin n) : ℕ := 2 * (p t).2.1.2.val + 1
/-- Richtungsbit: `true` heißt `x` ist zur Linie `4t+1` gepaart (und `y` zur Linie `4t+3`). -/
def bB (p : Param n) (t : Fin n) : Bool := (p t).1

theorem band_bounds (p : Param n) (t : Fin n) :
    bX p t % 2 = 0 ∧ bY p t % 2 = 1 ∧ bX p t < bY p t ∧ bY p t < 4 * t.val + 2 ∧
    bY p t + (4 * t.val + 2) < 4 * n := by
  have h1 := (p t).2.1.2.isLt
  have h2 := (p t).2.2
  unfold bX bY
  unfold hlen at h1
  omega

/-- Die Zelle an Position `k` der Linie `L`. -/
def cellAt (L k : ℕ) (h : k < L ∧ k + L < 4 * n) : Cell n :=
  (⟨k + (2 * n - L), by omega⟩, ⟨k + (L - 2 * n), by omega⟩)

theorem cellAt_ln_pos (L k : ℕ) (h : k < L ∧ k + L < 4 * n) :
    ln (cellAt (n := n) L k h) = L ∧ pos (cellAt (n := n) L k h) = k := by
  unfold ln pos cellAt
  simp only
  omega

/-- Die untere entfernte Zelle der Nabenlinie `4t+2`. -/
def xcell (p : Param n) (t : Fin n) : Cell n :=
  cellAt (4 * t.val + 2) (bX p t) (by have := band_bounds p t; omega)

/-- Die obere entfernte Zelle der Nabenlinie `4t+2`. -/
def ycell (p : Param n) (t : Fin n) : Cell n :=
  cellAt (4 * t.val + 2) (bY p t) (by have := band_bounds p t; omega)

/-- Gitternachbar auf der Linie `ln - 1` mit gerader Position. -/
def toMinus (v : Cell n) : Cell n :=
  if (min (v.1.val + 1) v.2.val) % 2 = 0 then mk v (v.1.val + 1) v.2.val
  else mk v v.1.val (v.2.val - 1)

/-- Gitternachbar auf der Linie `ln + 1` mit gerader Position. -/
def toPlus (v : Cell n) : Cell n :=
  if (min v.1.val (v.2.val + 1)) % 2 = 0 then mk v v.1.val (v.2.val + 1)
  else mk v (v.1.val - 1) v.2.val

/-- Partner von `xcell`. -/
def px (p : Param n) (t : Fin n) : Cell n :=
  if bB p t = true then toMinus (xcell p t) else toPlus (xcell p t)

/-- Partner von `ycell`. -/
def py (p : Param n) (t : Fin n) : Cell n :=
  if bB p t = true then toPlus (ycell p t) else toMinus (ycell p t)

/-- Index des Bandes (bzw. der Vierergruppe von Linien `4t, …, 4t+3`) einer Zelle. -/
def tIdx (v : Cell n) : Fin n := ⟨ln v / 4, by have := pos_lt v; omega⟩

/-- Die Menge der gittergepaarten Zellen zum Parameter `p`. -/
def InR (p : Param n) (v : Cell n) : Prop :=
  v = xcell p (tIdx v) ∨ v = ycell p (tIdx v) ∨ v = px p (tIdx v) ∨ v = py p (tIdx v)

instance (p : Param n) : DecidablePred (InR p) := fun v => by unfold InR; infer_instance

/-- Gitterpartner. -/
def gamma (p : Param n) (v : Cell n) : Cell n :=
  if v = xcell p (tIdx v) then px p (tIdx v)
  else if v = ycell p (tIdx v) then py p (tIdx v)
  else if v = px p (tIdx v) then xcell p (tIdx v)
  else ycell p (tIdx v)

/-- Indikator: `w` liegt auf der Linie von `v` unterhalb von `v`. -/
def ind (w v : Cell n) : ℕ := if ln w = ln v ∧ pos w < pos v then 1 else 0

/-- Anzahl der `R`-Zellen unterhalb von `v` auf seiner Linie. -/
def rcount (p : Param n) (v : Cell n) : ℕ :=
  ind (xcell p (tIdx v)) v + ind (ycell p (tIdx v)) v + ind (px p (tIdx v)) v +
    ind (py p (tIdx v)) v

/-- Parität der Anzahl der Nicht-`R`-Zellen unterhalb von `v`. -/
def par (p : Param n) (v : Cell n) : Bool := decide ((pos v + rcount p v) % 2 = 1)

/-- Das Matching zum Parameter `p`. -/
def build (p : Param n) : Cell n → Cell n := recon (InR p) (gamma p) (par p)

/-! ### Hilfslemmata -/

theorem mk_eq {v w : Cell n} {a b : ℕ} (h1 : w.1.val = a) (h2 : w.2.val = b) : mk v a b = w := by
  obtain ⟨m1, m2⟩ := mk_val (v := v) (a := a) (b := b) (by omega) (by omega)
  apply Prod.ext <;> apply Fin.ext <;> omega

theorem xcell_val (p : Param n) (t : Fin n) :
    (xcell p t).1.val = bX p t + (2 * n - (4 * t.val + 2)) ∧
    (xcell p t).2.val = bX p t + (4 * t.val + 2 - 2 * n) := ⟨rfl, rfl⟩

theorem ycell_val (p : Param n) (t : Fin n) :
    (ycell p t).1.val = bY p t + (2 * n - (4 * t.val + 2)) ∧
    (ycell p t).2.val = bY p t + (4 * t.val + 2 - 2 * n) := ⟨rfl, rfl⟩

theorem toMinus_spec (v : Cell n)
    (h1 : (min (v.1.val + 1) v.2.val) % 2 = 0 → v.1.val + 1 < 2 * n)
    (h2 : ¬ (min (v.1.val + 1) v.2.val) % 2 = 0 → 1 ≤ v.2.val) :
    GridAdj v (toMinus v) ∧ ln (toMinus v) + 1 = ln v ∧ pos (toMinus v) % 2 = 0 := by
  unfold toMinus
  split_ifs with h
  · obtain ⟨a, b⟩ := mk_val (v := v) (h1 h) v.2.isLt
    unfold GridAdj ln pos
    omega
  · obtain ⟨a, b⟩ := mk_val (v := v) (a := v.1.val) (b := v.2.val - 1) (by omega) (by omega)
    have := h2 h
    unfold GridAdj ln pos
    omega

theorem toPlus_spec (v : Cell n)
    (h1 : (min v.1.val (v.2.val + 1)) % 2 = 0 → v.2.val + 1 < 2 * n)
    (h2 : ¬ (min v.1.val (v.2.val + 1)) % 2 = 0 → 1 ≤ v.1.val) :
    GridAdj v (toPlus v) ∧ ln (toPlus v) = ln v + 1 ∧ pos (toPlus v) % 2 = 0 := by
  unfold toPlus
  split_ifs with h
  · obtain ⟨a, b⟩ := mk_val (v := v) v.1.isLt (h1 h)
    unfold GridAdj ln pos
    omega
  · obtain ⟨a, b⟩ := mk_val (v := v) (a := v.1.val - 1) (b := v.2.val) (by omega) (by omega)
    have := h2 h
    unfold GridAdj ln pos
    omega

/-- Blaupause §5: Lage der vier gittergepaarten Zellen eines Bandes. -/
theorem hub_facts (p : Param n) (t : Fin n) :
    ln (xcell p t) = 4 * t.val + 2 ∧ pos (xcell p t) = bX p t ∧
    ln (ycell p t) = 4 * t.val + 2 ∧ pos (ycell p t) = bY p t ∧
    GridAdj (xcell p t) (px p t) ∧ GridAdj (ycell p t) (py p t) ∧
    pos (px p t) % 2 = 0 ∧ pos (py p t) % 2 = 0 ∧
    ln (px p t) = (if bB p t = true then 4 * t.val + 1 else 4 * t.val + 3) ∧
    ln (py p t) = (if bB p t = true then 4 * t.val + 3 else 4 * t.val + 1) := by
  have hb := band_bounds p t
  obtain ⟨x1, x2⟩ := xcell_val p t
  obtain ⟨y1, y2⟩ := ycell_val p t
  have hxm := toMinus_spec (xcell p t) (by omega) (by omega)
  have hxp := toPlus_spec (xcell p t) (by omega) (by omega)
  have hym := toMinus_spec (ycell p t) (by omega) (by omega)
  have hyp := toPlus_spec (ycell p t) (by omega) (by omega)
  have hxl : ln (xcell p t) = 4 * t.val + 2 ∧ pos (xcell p t) = bX p t := cellAt_ln_pos _ _ _
  have hyl : ln (ycell p t) = 4 * t.val + 2 ∧ pos (ycell p t) = bY p t := cellAt_ln_pos _ _ _
  refine ⟨hxl.1, hxl.2, hyl.1, hyl.2, ?_⟩
  unfold px py
  by_cases hB : bB p t = true
  · rw [ite_eq_left hB, ite_eq_left hB, ite_eq_left hB, ite_eq_left hB]
    exact ⟨hxm.1, hyp.1, hxm.2.2, hyp.2.2, by omega, by omega⟩
  · rw [ite_eq_right hB, ite_eq_right hB, ite_eq_right hB, ite_eq_right hB]
    exact ⟨hxp.1, hym.1, hxp.2.2, hym.2.2, by omega, by omega⟩

/-- Blaupause §5: der Gitternachbar auf der Linie `ln - 1` mit gerader Position ist eindeutig. -/
theorem toMinus_unique {v w : Cell n} (h : GridAdj v w) (hl : ln w + 1 = ln v)
    (hp : pos w % 2 = 0) : toMinus v = w := by
  unfold GridAdj at h; unfold ln at hl; unfold pos at hp; unfold toMinus
  split_ifs with hc <;> apply mk_eq <;> omega

/-- Blaupause §5: der Gitternachbar auf der Linie `ln + 1` mit gerader Position ist eindeutig. -/
theorem toPlus_unique {v w : Cell n} (h : GridAdj v w) (hl : ln w = ln v + 1)
    (hp : pos w % 2 = 0) : toPlus v = w := by
  unfold GridAdj at h; unfold ln at hl; unfold pos at hp; unfold toPlus
  split_ifs with hc <;> apply mk_eq <;> omega

/-- Die Zahlenfakten eines Bandes in einer für `omega` bequemen Form. -/
theorem hub_num (p : Param n) (t : Fin n) :
    ln (xcell p t) = 4 * t.val + 2 ∧ pos (xcell p t) = bX p t ∧
    ln (ycell p t) = 4 * t.val + 2 ∧ pos (ycell p t) = bY p t ∧
    pos (px p t) % 2 = 0 ∧ pos (py p t) % 2 = 0 ∧
    ((ln (px p t) = 4 * t.val + 1 ∧ ln (py p t) = 4 * t.val + 3) ∨
     (ln (px p t) = 4 * t.val + 3 ∧ ln (py p t) = 4 * t.val + 1)) := by
  obtain ⟨h1, h2, h3, h4, -, -, h7, h8, h9, h10⟩ := hub_facts p t
  refine ⟨h1, h2, h3, h4, h7, h8, ?_⟩
  split_ifs at h9 h10
  · exact Or.inl ⟨h9, h10⟩
  · exact Or.inr ⟨h9, h10⟩

theorem tIdx_eq {v : Cell n} {t : Fin n} (h : ln v / 4 = t.val) : tIdx v = t := Fin.ext h

theorem tIdx_hub (p : Param n) (t : Fin n) :
    tIdx (xcell p t) = t ∧ tIdx (ycell p t) = t ∧ tIdx (px p t) = t ∧ tIdx (py p t) = t := by
  have h := hub_num p t
  refine ⟨tIdx_eq ?_, tIdx_eq ?_, tIdx_eq ?_, tIdx_eq ?_⟩ <;> omega

theorem hub_ne (p : Param n) (t : Fin n) :
    xcell p t ≠ ycell p t ∧ xcell p t ≠ px p t ∧ xcell p t ≠ py p t ∧
    ycell p t ≠ px p t ∧ ycell p t ≠ py p t ∧ px p t ≠ py p t := by
  have h := hub_num p t
  have hb := band_bounds p t
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := congrArg pos e; omega
  all_goals (have := congrArg ln e; omega)

theorem inR_hub (p : Param n) (t : Fin n) :
    InR p (xcell p t) ∧ InR p (ycell p t) ∧ InR p (px p t) ∧ InR p (py p t) := by
  obtain ⟨t1, t2, t3, t4⟩ := tIdx_hub p t
  unfold InR
  rw [t1, t2, t3, t4]
  exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr rfl))⟩

theorem inR_exists {p : Param n} {v : Cell n} (h : InR p v) :
    ∃ t, v = xcell p t ∨ v = ycell p t ∨ v = px p t ∨ v = py p t := ⟨tIdx v, h⟩

theorem gamma_hub (p : Param n) (t : Fin n) :
    gamma p (xcell p t) = px p t ∧ gamma p (ycell p t) = py p t ∧
    gamma p (px p t) = xcell p t ∧ gamma p (py p t) = ycell p t := by
  obtain ⟨t1, t2, t3, t4⟩ := tIdx_hub p t
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hub_ne p t
  unfold gamma
  rw [t1, t2, t3, t4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right n1.symm, ite_eq_left rfl]
  · rw [ite_eq_right n2.symm, ite_eq_right n4.symm, ite_eq_left rfl]
  · rw [ite_eq_right n3.symm, ite_eq_right n5.symm, ite_eq_right n6.symm]

theorem ind_step {u v w : Cell n} (hl : ln w = ln v) (hp : pos w = pos v + 1) :
    ind u w = ind u v + (if u = v then 1 else 0) := by
  unfold ind
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, ite_eq_left ⟨hl.symm, by omega⟩, ite_eq_right (by omega)]
  · rw [ite_eq_right huv]
    have hne : ¬ (ln u = ln v ∧ pos u = pos v) := fun h => huv (cell_ext h.1 h.2)
    by_cases h1 : ln u = ln v ∧ pos u < pos v
    · rw [ite_eq_left h1, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]

theorem last_ind {u v : Cell n} (hv : v.1.val + 1 = 2 * n ∨ v.2.val + 1 = 2 * n) (hne : u ≠ v) :
    ind u v = if ln u = ln v then 1 else 0 := by
  unfold ind
  by_cases hl : ln u = ln v
  · have hp : pos u ≠ pos v := fun h => hne (cell_ext hl h)
    have : pos u < pos v := by unfold ln pos at *; omega
    rw [ite_eq_left ⟨hl, this⟩, ite_eq_left hl]
  · rw [ite_eq_right (fun h => hl h.1), ite_eq_right hl]

/-- Die Anzahl der `R`-Zellen, die gleich `v` sind: `1` für `v ∈ R`, sonst `0`. -/
theorem hit_count (p : Param n) (v : Cell n) :
    (if xcell p (tIdx v) = v then 1 else 0) + (if ycell p (tIdx v) = v then 1 else 0) +
      (if px p (tIdx v) = v then 1 else 0) + (if py p (tIdx v) = v then 1 else 0) =
    if InR p v then 1 else 0 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hub_ne p (tIdx v)
  by_cases h : InR p v
  · rw [ite_eq_left h]
    rcases h with h | h | h | h
    · rw [ite_eq_left h.symm, ite_eq_right (fun e => n1 (e.trans h).symm),
        ite_eq_right (fun e => n2 (e.trans h).symm), ite_eq_right (fun e => n3 (e.trans h).symm)]
    · rw [ite_eq_left h.symm, ite_eq_right (fun e => n1 (e.trans h)),
        ite_eq_right (fun e => n4 (e.trans h).symm), ite_eq_right (fun e => n5 (e.trans h).symm)]
    · rw [ite_eq_left h.symm, ite_eq_right (fun e => n2 (e.trans h)),
        ite_eq_right (fun e => n4 (e.trans h)), ite_eq_right (fun e => n6 (e.trans h).symm)]
    · rw [ite_eq_left h.symm, ite_eq_right (fun e => n3 (e.trans h)),
        ite_eq_right (fun e => n5 (e.trans h)), ite_eq_right (fun e => n6 (e.trans h))]
  · rw [ite_eq_right h]
    unfold InR at h
    rw [ite_eq_right (fun e => h (Or.inl e.symm)),
      ite_eq_right (fun e => h (Or.inr (Or.inl e.symm))),
      ite_eq_right (fun e => h (Or.inr (Or.inr (Or.inl e.symm)))),
      ite_eq_right (fun e => h (Or.inr (Or.inr (Or.inr e.symm))))]

theorem rcount_step (p : Param n) {v w : Cell n} (h1 : w.1.val = v.1.val + 1)
    (h2 : w.2.val = v.2.val + 1) :
    pos w = pos v + 1 ∧ rcount p w = rcount p v + (if InR p v then 1 else 0) := by
  have hl : ln w = ln v := by unfold ln; omega
  have hp : pos w = pos v + 1 := by unfold pos; omega
  have ht : tIdx w = tIdx v := tIdx_eq (by rw [hl]; rfl)
  refine ⟨hp, ?_⟩
  rw [← hit_count p v]
  unfold rcount
  rw [ht, ind_step hl hp, ind_step hl hp, ind_step hl hp, ind_step hl hp]
  omega

theorem par_hub (p : Param n) (t : Fin n) :
    par p (xcell p t) = false ∧ par p (ycell p t) = false ∧
    par p (px p t) = false ∧ par p (py p t) = false := by
  obtain ⟨t1, t2, t3, t4⟩ := tIdx_hub p t
  have h := hub_num p t
  have hb := band_bounds p t
  unfold par rcount ind
  rw [t1, t2, t3, t4]
  refine ⟨decide_eq_false ?_, decide_eq_false ?_, decide_eq_false ?_, decide_eq_false ?_⟩
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    omega
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    omega

theorem par_last (p : Param n) (v : Cell n) (hv : v.1.val + 1 = 2 * n ∨ v.2.val + 1 = 2 * n)
    (hR : ¬ InR p v) : par p v = true := by
  have hpl : (pos v + ln v) % 2 = 1 := by unfold ln pos; omega
  have hL : ln v / 4 = (tIdx v).val := rfl
  obtain ⟨h1, -, h3, -, -, -, h7⟩ := hub_num p (tIdx v)
  unfold InR at hR
  unfold par rcount
  rw [last_ind hv (fun e => hR (Or.inl e.symm)),
    last_ind hv (fun e => hR (Or.inr (Or.inl e.symm))),
    last_ind hv (fun e => hR (Or.inr (Or.inr (Or.inl e.symm)))),
    last_ind hv (fun e => hR (Or.inr (Or.inr (Or.inr e.symm))))]
  apply decide_eq_true
  rw [h1, h3]
  rcases h7 with ⟨ha, hc⟩ | ⟨ha, hc⟩ <;> rw [ha, hc] <;> split_ifs <;> omega

/-- Blaupause §4/§5 (Existenz): `build p` ist ein Matching; diagonal gepaart sind genau die
Zellen außerhalb von `InR p`. -/
theorem build_spec (p : Param n) :
    IsMatchFn (build p) ∧ ∀ v, DiagAdj v (build p v) ↔ ¬ InR p v := by
  apply reconstruct (InR p) (gamma p) (par p)
  · intro v hv
    obtain ⟨t, rfl | rfl | rfl | rfl⟩ := inR_exists hv
    · rw [(gamma_hub p t).1]; exact (inR_hub p t).2.2.1
    · rw [(gamma_hub p t).2.1]; exact (inR_hub p t).2.2.2
    · rw [(gamma_hub p t).2.2.1]; exact (inR_hub p t).1
    · rw [(gamma_hub p t).2.2.2]; exact (inR_hub p t).2.1
  · intro v hv
    obtain ⟨t, rfl | rfl | rfl | rfl⟩ := inR_exists hv
    · rw [(gamma_hub p t).1, (gamma_hub p t).2.2.1]
    · rw [(gamma_hub p t).2.1, (gamma_hub p t).2.2.2]
    · rw [(gamma_hub p t).2.2.1, (gamma_hub p t).1]
    · rw [(gamma_hub p t).2.2.2, (gamma_hub p t).2.1]
  · intro v hv
    obtain ⟨t, rfl | rfl | rfl | rfl⟩ := inR_exists hv
    · rw [(gamma_hub p t).1]; exact (hub_facts p t).2.2.2.2.1
    · rw [(gamma_hub p t).2.1]; exact (hub_facts p t).2.2.2.2.2.1
    · rw [(gamma_hub p t).2.2.1]; exact (hub_facts p t).2.2.2.2.1.symm
    · rw [(gamma_hub p t).2.2.2]; exact (hub_facts p t).2.2.2.2.2.1.symm
  · intro v hv
    apply decide_eq_false
    unfold rcount ind
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    omega
  · intro v w h1 h2 hR
    obtain ⟨hp, hc⟩ := rcount_step p h1 h2
    rw [ite_eq_left hR] at hc
    unfold par
    rw [decide_eq_decide, hp, hc]
    omega
  · intro v w h1 h2 hR
    obtain ⟨hp, hc⟩ := rcount_step p h1 h2
    rw [ite_eq_right hR] at hc
    unfold par
    rw [← decide_not, decide_eq_decide, hp, hc]
    omega
  · intro v hv
    obtain ⟨t, rfl | rfl | rfl | rfl⟩ := inR_exists hv
    · exact (par_hub p t).1
    · exact (par_hub p t).2.1
    · exact (par_hub p t).2.2.1
    · exact (par_hub p t).2.2.2
  · exact par_last p

theorem build_of_inR {p : Param n} {v : Cell n} (h : InR p v) : build p v = gamma p v := by
  unfold build recon
  exact ite_eq_left h

/-- `build p` auf den vier gittergepaarten Zellen eines Bandes. -/
theorem build_hub (p : Param n) (t : Fin n) :
    build p (xcell p t) = px p t ∧ build p (ycell p t) = py p t ∧
    build p (px p t) = xcell p t ∧ build p (py p t) = ycell p t := by
  obtain ⟨r1, r2, r3, r4⟩ := inR_hub p t
  rw [build_of_inR r1, build_of_inR r2, build_of_inR r3, build_of_inR r4]
  exact gamma_hub p t

/-- `InR p` besteht genau aus den vier Zellen jedes Bandes. -/
theorem inR_iff (p : Param n) (v : Cell n) :
    InR p v ↔ ∃ t, v = xcell p t ∨ v = ycell p t ∨ v = px p t ∨ v = py p t := by
  refine ⟨inR_exists, ?_⟩
  rintro ⟨t, rfl | rfl | rfl | rfl⟩
  · exact (inR_hub p t).1
  · exact (inR_hub p t).2.1
  · exact (inR_hub p t).2.2.1
  · exact (inR_hub p t).2.2.2

/-- Die vier gittergepaarten Zellen des Bandes `t`, durchnummeriert. -/
def hubCell (p : Param n) (q : Fin n × Fin 4) : Cell n :=
  ![xcell p q.1, ycell p q.1, px p q.1, py p q.1] q.2

theorem hubCell_injective (p : Param n) : Function.Injective (hubCell p) := by
  rintro ⟨t, k⟩ ⟨t', k'⟩ h
  have ht : ∀ (t : Fin n) (k : Fin 4), tIdx (hubCell p (t, k)) = t := by
    intro t k
    obtain ⟨t1, t2, t3, t4⟩ := tIdx_hub p t
    fin_cases k <;> assumption
  have e : t = t' := by rw [← ht t k, ← ht t' k', h]
  subst e
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := hub_ne p t
  fin_cases k <;> fin_cases k' <;> first
    | rfl
    | (exfalso; simp only [hubCell] at h; first
        | exact n1 h | exact n2 h | exact n3 h | exact n4 h | exact n5 h | exact n6 h
        | exact n1 h.symm | exact n2 h.symm | exact n3 h.symm | exact n4 h.symm
        | exact n5 h.symm | exact n6 h.symm)

theorem inR_range (p : Param n) : {v : Cell n | InR p v} = Set.range (hubCell p) := by
  ext v
  rw [Set.mem_ofPred_eq, inR_iff]
  constructor
  · rintro ⟨t, h | h | h | h⟩
    · exact ⟨(t, 0), h.symm⟩
    · exact ⟨(t, 1), h.symm⟩
    · exact ⟨(t, 2), h.symm⟩
    · exact ⟨(t, 3), h.symm⟩
  · rintro ⟨⟨t, k⟩, rfl⟩
    refine ⟨t, ?_⟩
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- Blaupause §2 (rückwärts): `build p` hat genau `4n` gittergepaarte, also `4n(n-1)` diagonal
gepaarte Zellen. -/
theorem build_card (p : Param n) :
    Set.ncard {v : Cell n | DiagAdj v (build p v)} = 4 * (n * (n - 1)) := by
  have hS : {v : Cell n | DiagAdj v (build p v)} = {v : Cell n | InR p v}ᶜ := by
    ext v
    exact (build_spec p).2 v
  rw [hS, Set.ncard_compl, inR_range, Set.ncard_range_of_injective (hubCell_injective p)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  cases n with
  | zero => rfl
  | succ m =>
    have : 2 * (m + 1) * (2 * (m + 1)) = 4 * ((m + 1) * m) + (m + 1) * 4 := by ring
    simp only [Nat.add_sub_cancel]
    omega

end A403080.Core
