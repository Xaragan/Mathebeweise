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
