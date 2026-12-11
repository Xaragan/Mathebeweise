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

Adresse von James Propp laut seiner Universitätsseite (https://faculty.uml.edu/jpropp/, gelesen am 11.12.2026):
james_propp@uml.edu. Hanusas Queens-College-Seite war nicht erreichbar; seine Adresse bitte dort selbst nachsehen.

Nachricht (Englisch):

> Subject: Aztec pillows: a product formula, with a Lean-verified proof of your Problem 13
>
> Dear Professor Propp,
>
> I am a hobbyist, not a professional mathematician. Working with an AI system (Claude, by Anthropic), I obtained
> a closed formula for the number of domino tilings of the Aztec pillow AP_n. I am writing to ask whether it is
> known, and whether you would be willing to have a look.
>
> Statement. Let N = n + 3 and z = exp(2*pi*i/N). Let Z_n(t) be the sum of t^(number of vertical dominoes) over
> all domino tilings of AP_n. Then Z_n(t) = product of (1 + t^2 |z^a + z^b + z^c|^2), taken over the 3-element
> subsets {a, b, c} of Z/N up to rotation.
>
> Consequences: (1) #AP_n = s_n * l_n^2 with s_n = A112835 (Problem 13 of "Enumeration of Matchings: Problems and
> Progress"; Conjecture 5.6 in Hanusa's paper). (2) Forest Tong's divisibility conjecture: if (m+3) | (n+3), then
> #AP_m | #AP_n (Problem 29 in Tri Lai's 2021 survey).
>
> Proof idea. Z_n(t) is the determinant of a Kasteleyn-type matrix. For every 3-subset there is an explicit kernel
> vector (a geometric progression across rows times a three-term exponential sum along rows), which gives all
> roots with the right multiplicities; a column-by-column count of vertical dominoes bounds the degree.
>
> Verification. The whole argument is formalised in Lean 4 with Mathlib (about 4,000 lines, no sorry, standard
> axioms only), including a proof that the formal region is the one defined in Hanusa's paper and that the tiling
> counts for n = 1..7 agree with A112833. The formula also reproduces the OEIS values for every n I compared
> (up to n = 22).
>
> Everything is public: https://github.com/Xaragan/Mathebeweise
> The README states the three theorems; pillow/Proof.md is the written proof.
>
> Disclosure. The proof was found, written and formalised by the AI under my direction; my own contribution was
> choosing the problem and steering the work. No human expert has checked it yet. I searched the literature and
> found neither the formula nor a proof, but I may well have missed something.
>
> I would be grateful for any comment, in particular whether this is new and whether the formal statement matches
> the conjecture you had in mind.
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
