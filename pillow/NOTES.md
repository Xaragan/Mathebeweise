# Aztec Pillow: Arbeitsnotizen

Stand 11.12.2026, ca. 02:00 Uhr.

## Stand

- Ergebnis: `Z_n(t) = ∏_T (1 + t²|S_T|²)`, `T` über 3-Teilmengen von `Z_{n+3}` modulo Drehung. Daraus folgen
  Propps Vermutung und Tongs Teilbarkeit.
- Papierbeweis: `Beweis.md` (vollständig, Befunde der unabhängigen Gegenprüfung eingearbeitet).
- Gegenprüfung: `review/` (eigener Code des Prüfers, Satz 1 exakt bis `n = 13`, kein Fehler in der Sache).
- Erklärseite: `erklaerseite/index.html`, veröffentlicht als Artefakt `16e9b8f8-b175-4b0e-a52f-cfadcebf7b9f`
  (Version `1796949698-67a7`, privat).
- Lean: `Mathebeweise/Pillow/Defs.lean` enthält Definitionen und die Aussage `Pillow.propp` mit `sorry`.
  `numTilings 1 = 2`, `numTilings 2 = 5` per `#eval` bestätigt.
- Nichts committet.

## Lean-Plan

Reihenfolge nach Risiko, das Schwerste zuerst klären.

1. **Kasteleyn für diese Region** (größtes Risiko, nicht in Mathlib). Gebraucht wird nur:
   `det M(t) = c · Σ_τ t^{v(τ)}` mit konstantem `c ≠ 0`. Kern ist die Vorzeichenkonstanz
   `sgn(π) · i^v`. Mögliche Wege: (a) allgemeiner Kasteleyn-Beweis über Zykelüberlagerung zweier Belegungen
   (braucht „Zykel umschließt gerade viele Zellen“), (b) Flip-Zusammenhang der Belegungen dieser Region,
   (c) ein anderer Zugang ohne Vorzeichenargument. Erst auf Papier entscheiden, dann formalisieren.
2. **Kernvektoren** (Abschnitt 4): reine Algebra in `ℂ`, gut machbar.
3. **Unabhängigkeit** (Abschnitt 5): Dreiecksargument plus Vandermonde.
4. **Gradschranke** (Abschnitt 6): kombinatorisch, ähnlich wie bei A403080.
5. **Zusammenbau** (Abschnitt 7): Polynomteilbarkeit in `ℂ[t]`.
6. **Satz 2** (Abschnitt 8): Galois-Argument. In Lean eventuell einfacher über `z_n = l_n · w_n` in `ℤ[i]`
   oder über symmetrische Funktionen statt über Galoistheorie.

Zwischenziel, das für sich schon wertvoll ist: Satz 1 in Lean unter der Annahme von Kasteleyn (als klar
benannte Hypothese), danach Kasteleyn selbst.

## Offen außerhalb von Lean

- Prüfung durch einen Menschen vom Fach (z. B. Propp, Hanusa, Lai, Tong anschreiben). Nur auf Wunsch des Nutzers.
- Literatur: keine Produktformel gefunden; Mednykh–Mednykh (arXiv 1711.00175) zum Kosinusprodukt von `s_n` lesen.

## Lean-Stand 11.12.2026, ca. 03:00 Uhr

Bauplan: `pillow/LEAN-PLAN.md`. Module in `Mathebeweise/Pillow/`, jedes mit eingefrorener Schnittstelle.
Kasteleyn ist gelöst über `det = permanent` einer vorzeichenbehafteten Matrix (Entwicklung Zelle für Zelle,
numerisch geprüft in `check_kast.py`), kein Planaritätsargument nötig.

| Modul | Datei | Stand |
|---|---|---|
| Ka det = permanent | DetPerm.lean | Agent läuft |
| Kb1 Belegungen ↔ Permutationen | TilingPerm.lean | Agent läuft |
| Kb2 Kasteleyn | Kasteleyn.lean | Agent läuft |
| A Kernvektoren | KernelVec.lean | Agent läuft |
| B Unabhängigkeit | Indep.lean | fertig, ohne sorry |
| R Nullstellenordnung, C Zählen | RootMult.lean, Counting.lean | Agent läuft |
| D Gradschranke | Degree.lean | Agent läuft |
| Zusammenbau Produktformel | Main.lean | Agent läuft |
| S, Y, G (für Satz 2) | Small.lean, SymProd.lean, Galois.lean | Agenten laufen |
| Propp | Propp.lean | fertig, hängt nur noch an den Modulen |

Wenn alle Module fertig sind: `lake build Mathebeweise.Pillow.Propp`, dann `#print axioms Pillow.propp`
(erlaubt: propext, Classical.choice, Quot.sound). Danach Root-Datei `Mathebeweise.lean` ergänzen.

## Lean-Stand 11.12.2026, 03:18 Uhr: FERTIG

`lake build` läuft vollständig durch (18304 Jobs), kein `sorry`, kein `axiom`, kein `native_decide`.

- `Pillow.propp : ∀ n, ∃ l : ℕ, (numTilings n : ℤ) = small n * l ^ 2`
- `Pillow.product_formula : 1 ≤ n → (Zpoly n).map _ ^ (n+3) = ∏ T ∈ triples (n+3), (1 + C (SS (n+3) T) * X^2)`
- `#print axioms` für beide: `[propext, Classical.choice, Quot.sound]`.

Rund 3500 Zeilen in `Mathebeweise/Pillow/`. Die Tabelle oben ist überholt: alle Module sind bewiesen.
Nachtrag 11.12.2026: Satz 3 (Tongs Teilbarkeit) ist jetzt auch in Lean: `Pillow.tong : (m+3) ∣ (n+3) → numTilings m ∣ numTilings n`
(`Tong.lean`, gleiche drei Axiome, `lake build` 18306 Jobs). Werte n = 12..20 in `next_values.py`. Nichts committet.

## Sicherheitsnetze 11.12.2026 (nachmittags)

- `SmallValues.lean`: `numTilings 2..7 = 5, 20, 117, 1024, 13357, 259920` als Sätze (verifizierter Zähler, `decide +kernel`).
- `Shape.lean`: Zeilenform, Punktsymmetrie, Vergleich mit Hanusas Definition (`mem_region_iff_hanusa`).
- Unabhängiger Prüfagent (`audit/`): keine Einwände gegen Definitionen, Aussagen, Build-Konfiguration.
- Literatur: Hanusa arXiv:math/0512060 (Conjecture 5.6), Tong arXiv:1406.0669, Lai arXiv:2109.01466 (Problem 29);
  kein Beweis gefunden. OEIS A112833 hat eine b-Datei bis n = 100; Formel verglichen bis n = 22.
- Neubau von null (`rm -rf .lake/build; lake build`): 18310 Jobs, ok. Axiome unverändert.
- `leanchecker` nur modulweise starten (`lake env leanchecker Mathebeweise.Pillow.<Modul>`, je ca. 7 GB, 20 s): so bestehen alle
  18 Pillow-Module. Ohne Argument oder mit mehreren Modulen belegte der Lauf über 100 GB und wurde abgebrochen.

## q-Kissen (Stufenlänge 5, 7): Experiment vom 11.12.2026 abends

Skripte: `qpillow.py` (Region, Anzahl, `Z(t)` für beliebiges ungerades `q`), `qfactors.py` (Faktoren von `Z`),
`qmodes.py` (Kernvektoren numerisch). Die Anzahlen stimmen mit OEIS A112836 (`q = 5`, `n ≤ 12`) und A112839
(`q = 7`, `n ≤ 10`) überein, die Region ist also die von Hanusa.

Befunde (alle nur numerisch bzw. exakt gerechnet, nichts bewiesen):

1. **Keine Produktformel über Einheitswurzeln.** Die Nullstellen von `Z` liegen für `q = 5, 7` nicht in
   Kreisteilungskörpern: die Diskriminanten der Faktoren enthalten große Primzahlen (z. B. 229 bei `q = 5, n = 5`;
   733 bei `n = 8`; 4670464515011 bei `n = 12`). Die Vermutung „`q`-Teilmengen von `Z_{n+q}`“ ist falsch.
2. **Gewichtete Quadratstruktur gilt.** Für `q = 5` (`n ≤ 14`) und `q = 7` (`n ≤ 12`) ist `Z(t) = S(t) · L(t)²`
   mit ganzzahligen Polynomen; `S(1)` ist bis auf Quadratfaktoren Hanusas kleine Zahl (A112838, A112841).
3. **Bauart der Kernvektoren bleibt.** Alle Kernvektoren haben die Form `Θ^y · G((x − q·y + c)/2)` mit `|Θ| = 1`.
   `G` erfüllt eine Rekursion der Ordnung `q` (Polynom `μΘ⁻¹w^q + w^h + w^{h−1} + μΘ`, `h = (q+1)/2`) und muss an
   jedem Rand an `h` aufeinanderfolgenden Stellen verschwinden. Gleichwertig: es gibt Polynome `L, H` vom Grad
   `≤ h − 2` mit `w_j^N = −L(w_j)/H(w_j)` für alle `q` Wurzeln (`N = n + q`). Für `q = 3` sind `L, H` konstant,
   daher „alle `w_j^N` gleich“ und die Einheitswurzeln. Für `q = 5` ist es eine Möbius-Abbildung, keine
   geschlossene Lösung in Sicht.
4. **Woher das Quadrat kommt (Heuristik).** Die Matrix ist reell, die Verschiebung `(x+q, y+1)` wirkt auf dem Kern.
   Nichtreelle `Θ` treten als konjugierte Paare zum selben `μ` auf (Faktor `L²`), `Θ = ±1` gibt `S`.
5. **Hindernis für einen Beweis.** Bei `q = 5, n = 7` hat `v = 1` algebraische Vielfachheit 4, der Kern aber nur
   Dimension 3 (numerisch, SVD). Der Schluss „Kerndimension = Nullstellenordnung“ aus dem Fall `q = 3` trägt also
   nicht allgemein; dort wurde er durch die Gradschranke erzwungen.

## q-Kissen: Beweis der Quadratstruktur (11.12.2026, spät)

Papierbeweis: `q-Kissen-Beweis.md`. Aussage für alle ungeraden `q`: `Z(t) = ± G(it)² S₊(it) S₋(it)` mit
`G = ggT(D₊, D₋)` (Determinanten auf dreh-symmetrischen bzw. -antisymmetrischen Funktionen) und
`S₊S₋ | g(μ)g(−μ)`, `g` = ggT der maximalen Minoren einer `(n+h) × (n+h−1)`-Bandmatrix. Folgerung:
`#AP = a² + b² = l² s`, `l | a`, `l | b`, `s ≤ 4^{n+h−1}` (Hanusa Conj. 6.1, Teile 1 und 3).

Kernidee: Der Kern der Kasteleyn-Matrix über `C[μ]/((μ−μ₀)^k)` trägt eine invertierbare Verschiebung `T`
(Fortsetzung auf den Halbstreifen per Cayley–Hamilton) mit `R T R = T⁻¹`. `T − T⁻¹` vertauscht die beiden
`R`-Eigenräume, sein Kern sind die Zylinderlösungen.

Skripte: `qsym.py`, `qcyl.py`. Gegenprüfung durch unabhängigen Agenten: Ordner `review-q/`.
Offen: Hanusas Grenzwertaussage; ob `a, b` Hanusas Werte sind. Nichts committet.

## q-Kissen: Lean-Formalisierung (11.12.2026, nachts)

Fertig, ohne `sorry`. Ordner `Mathebeweise/QPillow/` (13 Dateien, ca. 4400 Zeilen), Plan `LEAN-PLAN-Q.md`.
Voller `lake build` läuft durch; `Mathebeweise.lean` importiert `QPillow.Hanusa`.

- `QPillow.hanusa (h n) (1 ≤ h) (1 ≤ n)`: es gibt `l s a b c d` mit `numTilings h n = a² + b² = l² s`,
  `l | a`, `l | b`, `s = c² + d²`, `s ≤ 2 · 16^(n+h−1)`. Dabei `q = 2h − 1`.
- `QPillow.core`: `D₊ | D₋ · m_a(X) · m_b(−X)` in `Z[X]` für alle maximalen Minoren der Zylindermatrix.
- Axiome (Datei `audit/AxQ.lean`): nur `propext`, `Classical.choice`, `Quot.sound`.
- Region in Lean gegen `qpillow.cells` verglichen (Zellenzahl `h = 1..4`, `n = 1..12`; Zellenliste `q = 5, n = 7`).

Abweichungen vom Papierbeweis:
- Schranke in Lean `2 · 16^(n+h−1)` statt `4^(n+h−1)`: Spaltensummen statt Hadamard, und der Weg über `Z[i]`
  (`α | ᾱ·c` mit `α = D₊(i)`, `l = ggT(Re α, Im α)`) kostet einen Faktor 2. Das `l` in Lean ist der Inhalt von
  `D₊(i)`, nicht notwendig `|G(i)|`.
- Vier Symmetrie-Aussagen des Gerüsts waren für `h = 0` falsch (vom Geometrie-Agenten gefunden); jetzt mit `1 ≤ h`.
- Lücke im Papierbeweis geschlossen: `g(i) ≠ 0` (Lean: `cyl_nondeg`).

Nichts committet.

## q-Kissen: exakte Formel und Grenzwert (12.12.2026)

Auftrag des Nutzers: alles Offene schließen. Stand:

- Lean neu: `QPillow/Small.lean` (16 Werte von `numTilings` gegen OEIS, `decide +kernel`),
  `QPillow/Hadamard.lean` (Hadamard-Ungleichung), `QPillow/Sharp.lean` (`structure_thm`, `hanusa_sharp` mit
  `s ≤ 4^(n+h−1)`). Alle ohne `sorry`, gebaut.
- **Entdeckung (numerisch, `qchi.py`, `qchi2.py`):** Sei `r = n+h−1`, `B` die Zylindermatrix (`(r+1) × r`),
  `F_r` ihr quadratischer Block auf den `ε`-symmetrischen Vektoren, `ε = (−1)^(r+1)` (Spiegelung `j → r−1−j`),
  `χ_r = det F_r`. Dann:
  - `|χ_r(i)|²` ist **exakt** Hanusas kleine Zahl `s_n` (alle 128 OEIS-Terme A112835/38/41/44, q = 3,5,7,9).
  - `D_π = L · χ_r` mit `π = ε`, `L` gerade, und `|L(i)|` ist exakt Hanusas große Zahl `l_n`
    (q = 3: n ≤ 8, q = 5: n ≤ 11, q = 7: n ≤ 10, q = 9: n ≤ 9; `count/s` Quadrat für q = 5 bis n = 36).
  - `ggT` der Minoren `g` ist an Ausnahmestellen größer als `χ` (Faktor `(1 ± μ)`), `S₊` kleiner. Die glatte,
    richtige Größe ist `χ`.
- **Grenzwert (`qasym.py`, 60 Stellen):** `|χ_r(i)| = |det[w_j^b + ε w_j^(−b)] / det[w_j^c + ε w_j^(−c)]|`,
  `b = r/2+1..r/2+h−1`, `c = 1/2..h−3/2` (ε = +1) bzw. `1..h−1` (ε = −1), `w_j` die `h−1` Wurzeln von
  `i + w^(h−1) + w^h + i w^(2h−1)` mit `|w| > 1`. Daraus `s_{n+2}/s_n → ρ = ∏|w_j|²`
  (2.8900536, 3.0821373, 3.1430107, 3.1690304 für q = 3,5,7,9; Hanusas Tabelle: 2.890053636, 3.0821372, 3.145, 3.18)
  und `s_n²/(s_{n−1}s_{n+1}) → 2` für `n+h` gerade, `→ 1/2` für `n+h` ungerade.
- Beweisidee exakte Formel: `E = Hom_O(C, K/O)`, `C` = freier Modul auf den Streifenzellen modulo Gleichungen;
  `ker(Θ−1 | C)` bettet in den Linkskern von `B(μ,1)` ein, der von einem Vektor fester Spiegel-Parität erzeugt wird;
  also wirkt `R` auf `E/(T−1)E` als Skalar `π`; Spurformel `tr(R | E_(1)) = π · dim ker(T−1)^π = π · ord χ`.
- Papierbeweis: `q-Kissen-Hanusa-exakt.md` (Satz A exakte Formel, Folgerung A, Satz B Grenzwert). Unabhängig
  begutachtet (Ordner `review-exakt/`): kein Fehler, sieben kleine Formulierungslücken eingearbeitet; 262 exakte Fälle
  von Satz A (`q ≤ 15`), 2136 lokale Fälle (Reinheit, Spurformel), Lemma 7.1/7.2, Satz B bis `q = 15`.
- Lean für Satz A: Plan `LEAN-PLAN-X.md`, Dateien `QPillow/XDefs, XTrace, XBaer, XCyl, XDual, XPure, XMain`.
  Lean arbeitet auf endlicher Stufe `A_k` (selbstinjektiv) statt mit `K/O`; Lemma 4.1 dort als `c1_rot`
  („bis auf ein von `χ(εμ)` annulliertes Element“). `XStub.lean` ist eine temporäre Kopie der Schnittstellen.

### Endstand 12.12.2026

- **Alles in Lean bewiesen**, voller `lake build` (18366 Jobs) ohne Fehler, kein `sorry`/`native_decide`/`axiom` in
  `QPillow/`, Axiome überall nur `propext`, `Classical.choice`, `Quot.sound` (`pillow/audit/AxQ.lean`):
  `exact_thm` (Satz A), `hanusa_exact` (`#AP = l²·s`, `s = sChi = |χ_r(i)|²`, `l | a, b`, `s ≤ 4^⌈r/2⌉`),
  `hanusa_limit_even/odd`, `hanusa_growth` (Satz B), `XValues.lean` (40 Werte von `s` gegen A112835/38/41/44,
  darunter `sChi 3 7 = 100`), `Small.lean` (16 Werte von `numTilings`).
- Zuordnung Text ↔ Lean: Abschnitt 9 von `q-Kissen-Hanusa-exakt.md`.
- Grenze der Aussage: Hanusa definiert `l, s, a, b` nicht. Bewiesen ist die Vermutung für `s = |χ_r(i)|²`; dass das
  seine Zahlen sind, ist an allen veröffentlichten Termen geprüft (128 + 109 numerisch, 40 davon in Lean).
  Teil 2 der Vermutung gilt wörtlich für `q ≡ 1 (mod 4)`; für `q ≡ 3 (mod 4)` ist der Grenzwert `1/2`.
- Nichts committet.
