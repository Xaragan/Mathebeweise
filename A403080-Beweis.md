# Beweis der Vermutung aus OEIS A403080

Stand: 10.12.2026. Papierbeweis; die Lean-Formalisierung liegt in `Mathebeweise/A403080/`.

## Aussage

Sei `N = 2n`. Das Brett besteht aus den Zellen `(i, j)` mit `0 ≤ i, j < N` (`i` Zeile, `j` Spalte).
Zwei Zellen sind benachbart über

- eine **Gitterkante**: `(i, j) – (i, j+1)` oder `(i, j) – (i+1, j)`,
- eine **Diagonalkante**: `(i, j) – (i+1, j+1)`.

Ein perfektes Matching paart jede Zelle mit genau einer Nachbarzelle. Wir schreiben `σ(v)` für den Partner von `v`.

**Satz.** Die Anzahl der perfekten Matchings mit genau `2n(n−1)` Diagonalkanten ist

- `n!²`, falls `n` gerade ist,
- `(n−1)! · (n+1)!`, falls `n` ungerade ist.

## Beweis

### 1. Linien

Die **Linie** `L_d` besteht aus den Zellen mit `j − i = d`, für `−(N−1) ≤ d ≤ N−1`. Sie hat `N − |d|` Zellen.
Die **Position** einer Zelle auf ihrer Linie ist `k = min(i, j)`, also `k = 0, …, N−|d|−1`.
Eine Diagonalkante verbindet die Positionen `k` und `k+1` derselben Linie. Eine Gitterkante verbindet die Linien `d` und `d ± 1`.

Eine Linie heißt **ungerade**, wenn `d` ungerade ist. Dann ist auch ihre Länge `N − |d|` ungerade. Es gibt genau `N = 2n` ungerade Linien: `d = ±1, ±3, …, ±(N−1)`.

Eine Zelle heißt **diagonal gepaart**, wenn ihre Matching-Kante diagonal ist, sonst **gittergepaart**.

### 2. Genau eine gittergepaarte Zelle pro ungerader Linie

Die diagonal gepaarten Zellen einer Linie werden von `σ` untereinander gepaart, ihre Anzahl ist also gerade. Daher gilt für jede Linie:

> (P) Anzahl der gittergepaarten Zellen auf `L_d` ≡ `N − |d|` (mod 2).

Jede ungerade Linie enthält also mindestens eine gittergepaarte Zelle.

Ein Matching hat `N²/2 = 2n²` Kanten. Bei `2n(n−1)` Diagonalkanten bleiben genau `2n` Gitterkanten. Jede Gitterkante hat genau einen Endpunkt auf einer ungeraden Linie. Es gibt `2n` ungerade Linien und jede braucht mindestens einen solchen Endpunkt, also:

> (E) Jede ungerade Linie enthält **genau eine** gittergepaarte Zelle.

Für ungerades `d` sei `g(d)` diese Zelle und `ε(d) ∈ {+1, −1}` so, dass `σ(g(d))` auf der Linie `d + ε(d)` liegt.

### 3. Die Richtungen sind erzwungen

Sei `e` gerade, `|e| ≤ N−2`. Die gittergepaarten Zellen auf `L_e` sind genau die Partner `σ(g(d))` mit `d = e ± 1` und `d + ε(d) = e`. Das sind höchstens zwei, und nach (P) ist ihre Anzahl gerade (die Länge `N − |e|` ist gerade). Also:

> (G) Auf jeder geraden Linie liegen 0 oder 2 gittergepaarte Zellen: `ε(e−1) = +1 ⇔ ε(e+1) = −1`.

Die Linie `L_{N−1}` besteht aus der einen Zelle `(0, N−1)`. Ihr Partner muss auf `L_{N−2}` liegen, also `ε(N−1) = −1`. Mit (G) folgt absteigend:

- `ε(N−3) = +1` (wegen `e = N−2`),
- `ε(N−5) = −1` (wegen `e = N−4`),
- `ε(N−7) = +1`, und so weiter.

Für ungerades `d > 0` gilt also: `ε(d) = −1`, falls `d ≡ N−1 (mod 4)`, sonst `ε(d) = +1`.
Spiegelbildlich für `d < 0`: `ε(d) = +1`, falls `d ≡ −(N−1) (mod 4)`, sonst `ε(d) = −1`.

Die ungeraden Linien bilden damit **Bänder** aus drei Linien `(e−1, e, e+1)` mit gerader Mittellinie `e`, deren zwei Gitterkanten beide in `L_e` enden:

- rechts: `e = N−2, N−6, N−10, …` mit `e ≥ 2`,
- links: `e = −(N−2), −(N−6), …` mit `e ≤ −2`,
- und genau dann zusätzlich `e = 0`, wenn `n` ungerade ist (dann ist `N−2 ≡ 0 mod 4`).

Alle anderen geraden Linien enthalten keine gittergepaarte Zelle.

### 4. Eine Linie mit Lücken hat höchstens eine Diagonalpaarung

Sei `R` die Menge der gittergepaarten Positionen einer Linie. Für eine diagonal gepaarte Zelle an Position `k` gilt:

> (U) Ihr Partner steht an Position `k+1` genau dann, wenn die Anzahl der Positionen `k' < k` mit `k' ∉ R` gerade ist. Sonst steht er an Position `k−1`.

Beweis durch Induktion nach `k`: Die diagonal gepaarten Zellen an Positionen `< k` sind untereinander gepaart, außer möglicherweise die Zelle an `k−1`, die mit `k` gepaart sein kann. Das ist genau dann der Fall, wenn ihre Anzahl ungerade ist.

Folgerungen:

- `σ` ist durch die Menge der Gitterkanten eindeutig bestimmt.
- Zu gegebenem `R` existiert die Diagonalpaarung genau dann, wenn jeder maximale Abschnitt aufeinanderfolgender Positionen außerhalb von `R` gerade Länge hat.

Umgekehrt liefert jede Menge paarweise disjunkter Gitterkanten, bei der alle Linien diese Abschnittsbedingung erfüllen, genau ein Matching.

### 5. Zählen in einem Band

Betrachte ein Band `(a, e, c)` mit Mittellinie `L_e` der Länge `m = 2h` (Positionen `0, …, m−1`).
Auf `L_e` werden zwei Positionen `x < y` entfernt. Die Abschnittsbedingung auf `L_e` lautet: `x` gerade, `y` ungerade.
Auf den ungeraden Linien `L_a`, `L_c` wird je eine Position entfernt; die Abschnittsbedingung lautet dort: die Position ist gerade.

**Rechtes Band** (`e ≥ 2`, `a = e−1`, `c = e+1`, Position = `i`): `L_a` hat Länge `m+1`, `L_c` hat Länge `m−1`.

- Die Zelle auf `L_a` an Position `p` ist `(p, p+e−1)`. Ihre Nachbarn auf `L_e` stehen an den Positionen `p` (Zelle `(p, p+e)`) und `p−1` (Zelle `(p−1, p+e−1)`).
- Die Zelle auf `L_c` an Position `q` ist `(q, q+e+1)`. Ihre Nachbarn auf `L_e` stehen an den Positionen `q` (Zelle `(q, q+e)`) und `q+1` (Zelle `(q+1, q+e+1)`).

Mit `p`, `q` gerade gibt es zwei Fälle:

1. `L_a` trifft `x = p`, `L_c` trifft `y = q+1`. Bedingung `x < y` heißt `p ≤ q`, mit `p, q ∈ {0, 2, …, m−2}`. Das sind `h(h+1)/2` Möglichkeiten.
2. `L_a` trifft `y = p−1`, `L_c` trifft `x = q`. Bedingung heißt `q ≤ p−2`, mit `p ∈ {2, …, m}`, `q ∈ {0, …, m−2}`. Das sind wieder `h(h+1)/2` Möglichkeiten.

Zusammen `h(h+1)` Möglichkeiten.

**Mittleres Band** (`e = 0`, nur für ungerades `n`, `m = N`, `h = n`): `L_{−1}` und `L_1` haben beide Länge `N−1`.

- Die Zelle auf `L_1` an Position `q` ist `(q, q+1)` mit Nachbarn auf `L_0` an den Positionen `q` und `q+1`.
- Die Zelle auf `L_{−1}` an Position `p` ist `(p+1, p)` mit Nachbarn auf `L_0` an den Positionen `p` und `p+1`.

Eine der beiden trifft die gerade Position (ihre eigene), die andere die ungerade (ihre eigene plus 1). Beide Fälle liefern je `h(h+1)/2`, zusammen `h(h+1) = n(n+1)`.

**Linke Bänder**: Die Spiegelung `(i, j) ↦ (j, i)` erhält den Graphen und bildet `L_d` auf `L_{−d}` ab. Linke Bänder zählen also wie rechte.

### 6. Das Produkt

Die Bänder sind unabhängig voneinander, und die übrigen geraden Linien haben gerade Länge ohne Lücken, also genau eine Diagonalpaarung. Die Gesamtzahl ist das Produkt über alle Bänder.

Rechte Bänder: `e = N−2, N−6, …` hat `m = N − e = 2, 6, 10, …`, also `h = 1, 3, 5, …`.

- **`n` gerade:** rechts `h = 1, 3, …, n−1`, Produkt `∏ h(h+1) = 1·2·3·4·…·(n−1)·n = n!`. Links ebenso. Kein mittleres Band. Gesamt: `n!²`.
- **`n` ungerade:** rechts `h = 1, 3, …, n−2`, Produkt `(n−1)!`. Links ebenso. Mittleres Band: `n(n+1)`. Gesamt: `(n−1)!² · n · (n+1) = (n−1)! · (n+1)!`.

∎

## Maschinelle Prüfung (Lean 4)

Der Satz ist in Lean 4.36.0 mit Mathlib v4.36.0 formalisiert und vollständig bewiesen (Stand 10.12.2026).

- Aussage: `A403080.A403080_conjecture` in `Mathebeweise/A403080/Main.lean`, formuliert mit Mathlibs `SimpleGraph.Subgraph.IsPerfectMatching`.
- Definitionen (Brett, Kanten, Graph): `Mathebeweise/A403080/Defs.lean`.
- `#print axioms` nennt nur `propext`, `Classical.choice`, `Quot.sound`. Kein `sorry`, kein eigenes Axiom, kein `native_decide`.
- `lake env leanchecker Mathebeweise.A403080.Main` läuft fehlerfrei durch.
- Nachbauen: `lake build Mathebeweise.A403080.Main`.

Der Beweis wurde mit KI-Unterstützung (Claude) gefunden und formalisiert. Lean garantiert, dass der Beweis zur formalen Aussage passt. Dass die formale Aussage die OEIS-Vermutung richtig wiedergibt, ist bisher nur von uns selbst geprüft, nicht von Dritten.

## Kontrolle

Die Formel liefert für `n = 0, 1, 2, 3, 4` die Werte `1, 2, 4, 48, 576`. Das stimmt mit den Einträgen `T(n, n(n−1))` der OEIS-Tabelle überein.
