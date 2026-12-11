# Entwurf: Wege, das Kissen-Ergebnis bekannt zu machen

Stand: 11.12.2026. Nichts davon ist abgeschickt. Alle Texte sind inhaltliche Vorlagen; schreib sie vor dem Absenden in
deinen eigenen Worten um.

Öffentliches Repository: https://github.com/Xaragan/Mathebeweise

## Wichtig vorab

- Die KI-Hilfe gehört offen in jeden Text. Zeitschriften und arXiv verlangen das, und Fachleute reagieren deutlich
  besser auf eine offene Angabe als auf eine, die sie selbst entdecken.
- OEIS nimmt nach unserer früheren Recherche (Sekundärquelle) keine KI-generierten Einreichungen an. Lies die aktuelle
  Regel im OEIS-Wiki nach, bevor du etwas vorschlägst.
- Ein Lean-Beweis ersetzt keine Begutachtung. Er nimmt Gutachtern aber die Arbeit ab, jeden Schritt zu prüfen: Sie
  müssen nur noch `Defs.lean`, `Shape.lean` und die drei Aussagen lesen.

## Weg A: Fachleute anschreiben (empfohlen als erster Schritt)

Wer das Ergebnis am besten einordnen kann:

- **James Propp** (UMass Lowell): hat das Problem 1999 gestellt und führt eine Liste über den Stand seiner Probleme.
- **Christopher Hanusa** (Queens College, CUNY): hat die Vermutung als Conjecture 5.6 formuliert.
- **Tri Lai** (University of Nebraska–Lincoln): führt Tongs Teilbarkeit als offenes Problem 29 (arXiv:2109.01466).
- **Forest Tong**: hat die Teilbarkeit beobachtet (arXiv:1406.0669).

Die aktuellen Adressen stehen auf ihren Universitätsseiten. Eine kurze Nachricht an einen oder zwei von ihnen reicht.

Inhalt der Nachricht (Englisch):

> Subject: A product formula for domino tilings of Aztec pillows (Lean-verified)
>
> Dear Professor …,
>
> I am a hobbyist, not a professional mathematician. Working with an AI system (Claude, by Anthropic), I obtained a
> closed formula for the number of domino tilings of the Aztec pillow AP_n, which answers Problem 13 of your 1999
> list / proves Conjecture 5.6 of Hanusa's paper, and also proves Forest Tong's divisibility conjecture:
>
> With N = n + 3 and ζ = e^{2πi/N}, the generating function by number of vertical dominoes is
> Z_n(t) = ∏ (1 + t² |ζ^a + ζ^b + ζ^c|²), the product over 3-subsets {a, b, c} of Z_N up to rotation.
>
> The proof (explicit kernel vectors of a Kasteleyn matrix, a degree bound, and a Galois argument for the square
> part) was found and written by the AI under my direction. It is fully formalised in Lean 4 with Mathlib and
> checked by Lean; the statements, the definition of the region and a written proof are at
> https://github.com/Xaragan/Mathebeweise .
>
> I have not found the formula or a proof in the literature, but I may well have missed something. I would be
> grateful if you could tell me whether this is known, and whether the statement in the repository is the
> conjecture you had in mind.
>
> Kind regards,
> David Ihle

## Weg B: arXiv

- Kategorie `math.CO`. Für die erste Einreichung braucht man dort eine Empfehlung (endorsement) von jemandem, der
  schon in `math.CO` veröffentlicht hat. Eine positive Antwort aus Weg A ist der übliche Weg dorthin.
- Grundlage für den Text: `pillow/Proof.md` (englische Übersetzung des Beweises). Für arXiv müsste er nach LaTeX
  übertragen werden; das kann ich übernehmen, wenn du diesen Weg gehst.
- Die KI-Hilfe gehört in die Danksagung oder einen eigenen Absatz; eine KI kann nach den arXiv-Regeln kein Autor sein.

## Weg C: Zeitschrift

Passend wären das *Electronic Journal of Combinatorics* (dort erschienen Hanusas und Tongs Arbeiten; frei zugänglich,
keine Gebühren) oder *Experimental Mathematics*. Üblich ist: erst arXiv, dann einreichen. Lies vorher die Regeln der
Zeitschrift zum Einsatz von KI.

## Weg D: OEIS

Betroffen sind A112833 (Anzahlen), A112834 (`l_n`) und A112835 (`s_n`). Inhaltliche Vorlage für einen Kommentar zu
A112833, sobald es eine zitierbare Quelle gibt (arXiv-Nummer oder Repository-Link):

> a(n) = Product over 3-subsets {a,b,c} of Z_N up to rotation of (1 + |z^a + z^b + z^c|^2), where N = n+3 and
> z = exp(2*Pi*i/N). This proves Propp's conjecture a(n) = A112835(n)*A112834(n)^2 and Tong's conjecture that
> a(m) divides a(n) whenever m+3 divides n+3. Formalized in Lean 4, see link. - [Name], [Datum]

## Weg E: Lean-Gemeinschaft

Im Lean-Zulip (leanprover.zulipchat.com, Kanal „general“ oder „maths“) kann man neue Formalisierungen kurz
vorstellen. Dort sitzen Leute, die `Defs.lean` schnell gegenlesen können.
