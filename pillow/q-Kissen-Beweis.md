# Ungerade Kissen: „Quadrat mal kleine Zahl“ für alle ungeraden Stufenlängen

Stand: 11.12.2026. Mit KI-Hilfe (Claude) gefunden. Noch nicht in Lean formalisiert, noch von keinem Menschen geprüft.
Numerisch geprüft für `q = 3, 5, 7, 9` (Skripte am Ende).

## 1. Aussage

Sei `q = 2h − 1` ungerade, `n ≥ 1`. Das `q`-Kissen `AP^q_n` besteht aus den Zellen `(x, y) ∈ Z²` mit

- Zeile `y = 1 + j` (`j ≥ 0`): `−n + qj ≤ x ≤ n − 1 − j`,
- Zeile `y = −j` (`j ≥ 0`): `−n + j ≤ x ≤ n − 1 − qj`.

(`q = 3`: Aztec Pillow, `q = 1`: Aztec-Diamant. Für `q = 5, 7` stimmen die Anzahlen mit OEIS A112836, A112839 überein.)

`Z(t) = Σ_τ t^{v(τ)}` zählt Domino-Belegungen nach der Zahl `v` der senkrechten Dominos.

**Zylinder-Polynom.** Sei `𝔓 = {m : |m| ≤ n + h − 2, m ≡ n + h (2)}` und `𝔔 = {m : |m| ≤ n + h − 1, m ≡ n + h − 1 (2)}`,
also `|𝔓| = n + h − 1`, `|𝔔| = n + h`. Sei `B(μ)` die `𝔔 × 𝔓`-Matrix mit

`B(μ)[m, m ± 1] = 1`, `B(μ)[m, m ± q] = μ` (für `q = 1` addiert: `1 + μ`), sonst `0`.

`g(μ) = g_{n,q}(μ) ∈ Z[μ]` sei der größte gemeinsame Teiler der `n + h` maximalen Minoren von `B(μ)`
(primitiv normiert). Es ist `g(0) = ±1` und `deg g ≤ n + h − 1`.

**Satz.** Sei `M(μ)` die Kasteleyn-Matrix aus Abschnitt 3, `D₊, D₋ ∈ Z[μ]` ihre Determinanten auf den unter der
Drehung um 180° symmetrischen bzw. antisymmetrischen Funktionen (Abschnitt 6), `G = ggT(D₊, D₋)` (primitiv in `Z[μ]`)
und `S_± = D_±/G`. Dann sind `G, S₊, S₋ ∈ Z[μ]` und

1. `Z(t) = ± G(it)² · S₊(it) · S₋(it)` (als Polynome in `t`),
2. `S₋(μ) = ± S₊(−μ)`, `G(−μ) = ± G(μ)`,
3. `S₊(μ) · S₋(μ)` teilt `g(μ) · g(−μ)` in `Z[μ]`; insbesondere `deg(S₊S₋) ≤ 2n + q − 1`.

**Folgerung (Hanusa, Conjecture 6.1, erster und dritter Teil).** Mit `l = |G(i)|`, `a + bi = G(i)·S₊(i)` und
`s = |S₊(i)|²` gilt: `l`, `a`, `b`, `s` sind ganze Zahlen,

> `#AP^q_n = a² + b² = l² · s`, `l | a`, `l | b`, `s` ist Summe zweier Quadrate, `s` teilt `|g(i)|²`,

und `s ≤ 4^{n+h−1}`. Die Zahl `s` wächst also höchstens exponentiell in `n`, während `#AP^q_n` wie
`exp(c·n²)` wächst.

Die Zerlegung dieses Satzes ist nicht immer Hanusas Zerlegung: in den Daten ist `l` für `q = 3, 5, 7` gleich A112834,
A112837, A112840, mit Ausnahmen wie `q = 5, n = 7`, wo hier `l = 24`, `s = 25` herauskommt (OEIS: `l = 12`, `s = 100`).
Die Fortsetzung `q-Kissen-Hanusa-exakt.md` gibt die exakte Zerlegung mit Hanusas Zahlen (`s = |χ_r(i)|²`), zeigt
`a + bi = D_π(i)` und beweist den zweiten Teil der Vermutung (Grenzwert der Quotienten von `s`).

## 2. Koordinaten

`s = x + y`, `m = x − qy + h`. Dann `m − s = h − 2hy`. Sei `Λ = {(s, m) ∈ Z² : m − s ≡ h (mod 2h)}`.

**Lemma 2.1.** `(x, y) ∈ AP^q_n` genau dann, wenn `|s| ≤ n` und `|m| ≤ n + h − 1`.

*Beweis.* Zeile `y = 1 + j`: `x ≥ −n + qj ⇔ m ≥ −n − h + 1`; `x ≤ n − 1 − j ⇔ s ≤ n`. Aus der ersten folgt
`s = m + 2hy − h ≥ −n + 1 + 2hj ≥ −n`, aus der zweiten `m = s − 2hy + h ≤ n − h − 2hj ≤ n + h − 1`.
Zeile `y = −j`: `x ≥ −n + j ⇔ s ≥ −n`; `x ≤ n − 1 − qj ⇔ m ≤ n + h − 1`; ferner `s = m − 2hj − h ≤ n − 1` und
`m = s + 2hj + h ≥ −n + h`. Umgekehrt sind für `y ≥ 1` die Ungleichungen `m ≥ −n−h+1`, `s ≤ n` genau die
Zeilengrenzen, für `y ≤ 0` sind es `s ≥ −n`, `m ≤ n+h−1`. ∎

Nachbarn von `(s, m)`: waagerecht `(s ± 1, m ± 1)`, oben `(s + 1, m − q)`, unten `(s − 1, m + q)`.
Farbe **P**: `s ≡ n (2)`, Farbe **Q**: `s ≡ n + 1 (2)`. Für P-Punkte von `Λ` ist `m ≡ n + h (2)`, für Q-Punkte
`m ≡ n + h − 1 (2)`. Also:

- `P = {(s, m) ∈ Λ : s ≡ n (2), |s| ≤ n, m ∈ 𝔓}`,
- `Q = {(s, m) ∈ Λ : s ≡ n + 1 (2), |s| ≤ n − 1, m ∈ 𝔔}`.

**Streifen.** `P_∞`, `Q_∞` seien dieselben Mengen ohne die Bedingung an `|s|`. Für `s` heißt `P_s` bzw. `Q_s` die
Schicht mit diesem `s`. Die Drehung `R(s, m) = (−s, −m)` (in Zellen: `(x, y) ↦ (−1 − x, 1 − y)`) erhält `Λ`, `P`, `Q`,
`P_∞`, `Q_∞` und hat keine festen Zellen. Die Verschiebung `(s, m) ↦ (s + 2h, m)` (in Zellen: `(x + q, y + 1)`)
erhält `Λ`, `P_∞`, `Q_∞`.

## 3. Die Matrix und die Gleichungen

`M(μ)` sei die `Q × P`-Matrix mit `1` für waagerecht und `μ` für senkrecht benachbarte Zellen. `D(μ) = det M(μ) ∈ Z[μ]`.
Nach Kasteleyn (die Region ist einfach zusammenhängend, „waagerecht 1, senkrecht i“ ist eine Kasteleyn-Gewichtung)
gilt `D(it) = c · Z(t)` mit `|c| = 1`. Wegen `Z(0) = 1` ist `D(0) = ±1`. Dazu im Einzelnen: Die Zeilen sind Intervalle, die
nach oben und nach unten ineinander geschachtelt schrumpfen, und die Zeilen `y = 0, 1` sind beide `[−n, n−1]`; die Region
hat also kein Loch, und jede beschränkte Fläche des Zellgraphen ist ein Einheitsquadrat. Jede Zeile hat gerade Länge
`2n − 2hj`, also gibt es genau eine Belegung ohne senkrechte Dominos, und `|P| = |Q|`.

Sei `A` ein kommutativer Ring, in dem ein Element `μ` gewählt ist. Für `φ : P_∞ → A` und eine Q-Zelle `(s, m) ∈ Q_∞` sei

> (★) `φ(s+1, m+1) + φ(s−1, m−1) + μ·[φ(s+1, m−q) + φ(s−1, m+q)] = 0`,

wobei Terme mit zweiter Koordinate außerhalb `𝔓` als `0` zählen. Für eine Q-Zelle des Kissens liegen alle ihre
Nachbarn aus `P_∞` in `|s| ≤ n`, also im Kissen. Der Kern von `M(μ)` über `A` ist daher

`E = {φ : P → A : (★) an allen Zellen von Q}`.

Für `a ≤ b` (beide `≡ n (2)`, auch `±∞`) sei `Sol[a, b]` die Menge der `φ` auf den P-Schichten `a ≤ s ≤ b`, die (★) an
allen Q-Zellen mit `a < s < b` erfüllen. Also `E = Sol[−n, n]`.

**Obere Randzellen.** Eine Q-Zelle `(s, m)` heißt *obere Randzelle*, wenn `m = n + h − 1`. Sie existiert genau für
`s ≡ n − 1 (mod 2h)`. An ihr lautet (★): `λ_s(φ) := φ(s−1, n+h−2) + μ·φ(s+1, n−h) = 0`.

**Lemma 3.1 (Fortsetzung nach vorn).** Sei `s ≡ n + 1 (2)`. Die Abbildung `(s, m) ↦ (s+1, m+1)` ist eine Bijektion von
den nicht-oberen Zellen von `Q_s` auf `P_{s+1}`. Zu jedem `φ` auf `P_{s−1}` gibt es genau ein `φ` auf `P_{s+1}`, sodass
(★) an allen nicht-oberen Zellen von `Q_s` gilt.

*Beweis.* Ist `(s, m) ∈ Q_s` mit `m ≤ n + h − 3`, so ist `m + 1 ∈ 𝔓` und `(s+1, m+1) ∈ Λ`. Umgekehrt ist für
`(s+1, m') ∈ P_{s+1}` der Punkt `(s, m'−1)` in `Λ` mit `|m' − 1| ≤ n + h − 1`, also in `Q_s`, und nicht oben. Gleichung (★)
an `(s, m)` lautet `φ(s+1, m+1) = −φ(s−1, m−1) − μφ(s−1, m+q) − μφ(s+1, m+1−2h)`. Der letzte Term gehört zu einer Zelle
von `P_{s+1}` mit kleinerem `m` (oder fehlt). Nach wachsendem `m` geordnet, bestimmen diese Gleichungen `φ` auf `P_{s+1}`
eindeutig, und es gibt keine weitere Bedingung. ∎

Sei `U` die Menge der `φ` auf den P-Schichten `s ≥ −n`, die (★) an allen **nicht-oberen** Q-Zellen mit `s > −n` erfüllen.
Nach Lemma 3.1 ist die Einschränkung `U → A^{P_{−n}}` bijektiv; `U` ist ein freier `A`-Modul vom Rang `K := |P_{−n}|`.
Die Verschiebung `(Tφ)(s, m) = φ(s + 2h, m)` bildet `U` in sich ab, und `λ_s ∘ T = λ_{s+2h}`.

**Lemma 3.2 (Zählung).** `K = ⌊(n−1)/h⌋ + 1`, und das Kissen enthält genau `K` obere Randzellen, nämlich bei
`s = s₀ + 2hj`, `0 ≤ j < K`, mit `s₀ = n − 1 − 2h(K − 1)`. Dabei ist `s₀` das kleinste `s > −n` mit `s ≡ n − 1 (2h)`.

*Beweis.* `P_{−n}` besteht aus den `m = −n + h + 2hj` mit `|m| ≤ n + h − 2`, das heißt `0 ≤ j ≤ (n−1)/h`.
Obere Randzellen im Kissen: `s = n − 1 − 2hi` mit `i ≥ 0` und `s ≥ −n + 1`, das heißt `0 ≤ i ≤ (n−1)/h`. ∎

**Lemma 3.3.** Die Einschränkung `Sol[−n, ∞) → Sol[−n, n] = E` ist bijektiv. Ebenso `Sol(−∞, n] → E`.

*Beweis.* Injektiv nach Lemma 3.1. Surjektiv: Sei `φ ∈ E` und `φ̃ ∈ U` die Fortsetzung von `φ|P_{−n}`. Nach der
Eindeutigkeit in Lemma 3.1 ist `φ̃ = φ` auf `|s| ≤ n`. Es gilt `λ_{s₀}(T^j φ̃) = λ_{s₀+2hj}(φ̃) = 0` für `0 ≤ j < K`,
weil `φ ∈ E`. Nach Cayley–Hamilton ist `T^K` auf dem freien Modul `U` vom Rang `K` eine `A`-Linearkombination von
`T^0, …, T^{K−1}`. Induktiv folgt `λ_{s₀}(T^j φ̃) = 0` für alle `j ≥ 0`. Das sind alle oberen Randzellen mit `s > −n`.
Also `φ̃ ∈ Sol[−n, ∞)`. Die zweite Aussage folgt durch Anwenden von `R`. ∎

## 4. Die verborgene Verschiebung

Für `φ ∈ E` sei `φ⁺ ∈ Sol[−n, ∞)` und `φ⁻ ∈ Sol(−∞, n]` die Fortsetzung. Setze

`(T₊φ)(s, m) = φ⁺(s + 2h, m)`, `(T₋φ)(s, m) = φ⁻(s − 2h, m)` für `(s, m) ∈ P`.

Beide sind `A`-lineare Abbildungen `E → E`.

**Lemma 4.1.** `T₋ T₊ = T₊ T₋ = id` und `R T₊ R = T₋`. (`R` wirkt auf `E` durch `(Rφ)(c) = φ(Rc)`.)

*Beweis.* Sei `ψ = T₊φ` und `χ(s, m) = φ⁺(s + 2h, m)` für `s ≥ −n − 2h`. Dann ist `χ ∈ Sol[−n−2h, ∞)` und `χ = ψ` auf
`|s| ≤ n`. Nach der gespiegelten Fassung von Lemma 3.1 ist eine Lösung auf `[−n−2h, n]` durch ihre Werte auf `|s| ≤ n`
bestimmt, also `ψ⁻ = χ` auf `−n − 2h ≤ s ≤ n`. Damit `(T₋ψ)(s, m) = χ(s − 2h, m) = φ(s, m)`. `T₊T₋ = id` folgt
spiegelbildlich. `R` vertauscht `Sol[−n, ∞)` und `Sol(−∞, n]` und führt die Verschiebung um `+2h` in die um `−2h` über. ∎

Schreibe `T = T₊`. Dann ist `T` invertierbar und `R T R = T^{−1}`.

**Lemma 4.2.** Für `ε ∈ {1, −1}` gibt es eine injektive `A`-lineare Abbildung `ker(T − ε) → ker_A B(εμ)`.

*Beweis.* Sei `Tφ = εφ`. Auf `Sol[−n, ∞)` ist `T` die Verschiebung, und die Einschränkung auf `E` ist injektiv, also
`φ⁺(s + 2h, m) = ε φ⁺(s, m)` für alle `s ≥ −n`. Für `(s, m) ∈ P_∞` sei `y = (s − m + h)/(2h)`. Dann hängt
`Γ(m) := ε^{y} φ⁺(s, m)` nur von `m` ab (`s ≥ −n` beliebig). Die vier Nachbarn einer Q-Zelle `(s, m)` haben die
`y`-Werte `y, y, y + 1, y − 1`. Gleichung (★), mit `ε^{y}` multipliziert, wird zu
`Γ(m+1) + Γ(m−1) + εμ·[Γ(m−q) + Γ(m+q)] = 0`. Jedes `m ∈ 𝔔` kommt bei einem `s > −n` vor. Also `B(εμ)Γ = 0`.
Aus `Γ = 0` folgt `φ⁺ = 0`. ∎

## 5. Zwei Hilfssätze aus der linearen Algebra

Sei `μ₀ ∈ C`, `k ≥ 1`, `A = C[μ]/((μ − μ₀)^k)`.

**Lemma 5.1.** (a) Sei `X` eine quadratische Matrix über `C[μ]` mit `det X ≠ 0` und `k ≥ ord_{μ₀} det X`. Dann ist
`dim_C ker_A X = ord_{μ₀} det X`.
(b) Sei `B` eine `(r+1) × r`-Matrix über `C[μ]`, deren maximale Minoren nicht alle verschwinden, mit größtem gemeinsamen
Teiler `g`. Dann ist `dim_C ker_A B ≤ ord_{μ₀} g`.

*Beweis.* Smith-Normalform `X = V·diag(d₁, …, d_r)·W` mit `V, W` invertierbar über `C[μ]`. Der Kern über `A` ist isomorph
zu `⊕ {a ∈ A : d_i a = 0}`, und dieser Summand hat Dimension `min(k, ord_{μ₀} d_i)`. Bei (a) ist `Σ ord d_i = ord det X ≤ k`.
Bei (b) hat die Smith-Normalform der `(r+1) × r`-Matrix die Diagonale `d₁, …, d_r` über einer Nullzeile, alle `d_i ≠ 0`,
und `g = ∏ d_i` bis auf eine Konstante. (Der ggT über `C[μ]` und der primitive ggT über `Z[μ]` unterscheiden sich nur um
eine Konstante.) ∎

**Lemma 5.2.** Sei `E` ein endlichdimensionaler `C`-Vektorraum, `R` eine Involution, `T` invertierbar mit `RTR = T^{−1}`.
Seien `E^±` die Eigenräume von `R`. Dann `|dim E⁺ − dim E⁻| ≤ dim ker(T − 1) + dim ker(T + 1)`.

*Beweis.* `N = T − T^{−1}` erfüllt `RNR = −N`, bildet also `E⁺` nach `E⁻` und `E⁻` nach `E⁺` ab. Aus dem Rangsatz:
`dim E⁺ ≤ dim E⁻ + dim ker N`, ebenso umgekehrt. `ker N = ker(T² − 1) = ker(T − 1) ⊕ ker(T + 1)`. ∎

## 6. Beweis des Satzes

**Zerlegung nach `R`.** `R` vertauscht mit `M(μ)`. In den Basen `e_c + e_{Rc}` bzw. `e_c − e_{Rc}` (für `P` und für `Q`;
`c` durchläuft je einen Vertreter pro Bahn) zerfällt `M` in zwei Blöcke `M₊, M₋` mit ganzzahligen Polynomeinträgen
`M_±[a, b] = M[a, b] ± M[a, Rb]`. Die beiden Basiswechsel haben dieselbe Determinante `± 2^{|P|/2}`, also

`D = ± D₊ D₋`, `D_± = det M_± ∈ Z[μ]`, `D_±(0) = ±1`.

**Symmetrie `μ ↦ −μ`.** Sei `σ` die Multiplikation mit `(−1)^y`. Dann `σ M(μ) σ = M(−μ)` und `σR = −Rσ`. Also bildet `σ`
symmetrische auf antisymmetrische Funktionen ab, und `D₋(μ) = ± D₊(−μ)`.

**Ordnungen.** Sei `μ₀ ∈ C`, `k ≥ ord_{μ₀} D`, `A = C[μ]/((μ − μ₀)^k)`, `E = ker_A M`. Dann `E = E⁺ ⊕ E⁻` mit
`E^± = ker_A M_±`, und nach Lemma 5.1(a) `dim E^± = ord_{μ₀} D_±`. Auf `E` wirken `T` und `R` wie in Abschnitt 4,
`A`-linear, also `C`-linear. Lemma 5.2, Lemma 4.2 und Lemma 5.1(b) ergeben

`|ord_{μ₀} D₊ − ord_{μ₀} D₋| ≤ ord_{μ₀} g(μ) + ord_{μ₀} g(−μ)`.

(Die maximalen Minoren von `B(μ)` verschwinden nicht alle: `B(0)` ohne die Zeile zum kleinsten `m ∈ 𝔔` ist eine obere
Dreiecksmatrix mit Einsen auf der Diagonale. Daher `g(0) = ±1`.)

**Zusammenbau.** Sei `G = ggT(D₊, D₋)` in `Q[μ]`, als primitives Polynom in `Z[μ]` gewählt, und `S_± = D_±/G`. Da
`D_±(0) = ±1`, sind `D_±` primitiv, nach Gauß also `S_± ∈ Z[μ]` und `G(0) = ±1`. `S₊` und `S₋` sind teilerfremd, also
`ord_{μ₀}(S₊S₋) = |ord_{μ₀} D₊ − ord_{μ₀} D₋|` für jedes `μ₀`. Mit der Ungleichung oben teilt `S₊S₋` das Polynom
`g(μ)g(−μ)` in `C[μ]`, also in `Q[μ]`, und nach Gauß in `Z[μ]`. Das ist Teil 3; `deg g ≤ |𝔓| = n + h − 1`.
Teil 1: `D = ± G² S₊ S₋` und `D(it) = c·Z(t)`; der Vergleich bei `t = 0` zeigt `c = ±1`. Teil 2: aus `D₋(μ) = ± D₊(−μ)` folgt
`G(−μ) = ± G(μ)` und `S₋(μ) = ± S₊(−μ)`. ∎

**Beweis der Folgerung.** `G` ist gerade oder ungerade, also `G(i) ∈ Z ∪ iZ` und `l = |G(i)| ∈ Z`. `S₋(i) = ± S₊(−i)` ist
bis aufs Vorzeichen konjugiert zu `S₊(i)`. Also `#AP = Z(1) = |D(i)| = l² |S₊(i)|² = l² s`, und
`a + bi = G(i) S₊(i)` hat `a² + b² = #AP` sowie `l | a`, `l | b`, weil `S₊(i) ∈ Z[i]`. `s = |S₊(i) S₋(i)|` teilt
`|g(i) g(−i)| = |g(i)|²` in `Z[i]`, und beide sind ganze Zahlen, also in `Z`. Es ist `g(i) ≠ 0`: Wäre
`g(i) = 0`, so hätte `B(i)` einen Kernvektor `Γ ≠ 0` über `C`; dann ist `φ(s, m) = Γ(m)` eine Lösung von (★) auf dem ganzen
Streifen bei `μ = i`, ihre Einschränkung auf das Kissen liegt im Kern von `M(i)`, und sie ist nach Lemma 3.1 nicht null
(sonst wäre `φ = 0` auf allen Schichten `s ≥ −n`, also `Γ = 0`). Das widerspricht `D(i) ≠ 0` (es gibt eine Belegung).
Also folgt aus `s | |g(i)|²` auch `s ≤ |g(i)|²`. Zur Schranke: Schreibe die maximalen
Minoren von `B(μ)` als `g · r_j` mit `r_j ∈ Z[μ]` ohne gemeinsamen Teiler. Dann ist `r_j(i) ≠ 0` für ein `j` (sonst teilte
`μ² + 1` alle `r_j`), also `|r_j(i)| ≥ 1` und `|g(i)| ≤ |g(i) r_j(i)|`. Nach Hadamard ist der Betrag dieses Minors von `B(i)`
höchstens `2^{n+h−1}` (jede Zeile hat euklidische Norm höchstens 2). Also `s ≤ |g(i)|² ≤ 4^{n+h−1}`. ∎

**Bemerkung (Lean).** Der Satz ist in Lean 4 formalisiert (`Mathebeweise/QPillow/`): `QPillow.core` (Teilbarkeit),
`QPillow.structure_thm` (`G`, `S₊`, `S₋` wie oben) und `QPillow.hanusa_sharp` (die Aussage über die Anzahl mit
`s ≤ 4^{n+h−1}`, über die Hadamard-Ungleichung `QPillow.hadamard`). `QPillow.hanusa` ist eine ältere Fassung mit der
schwächeren Schranke `2 · 16^{n+h−1}`. `QPillow/Small.lean` beweist 16 Werte von `numTilings` gegen die OEIS.

## 7. Bemerkungen

- Für `q = 3` gibt das einen zweiten Beweis des Quadrat-Teils von Propps Vermutung, ohne Produktformel. Die
  Rekursion für `s_n` liefert er nicht.
- Für `q = 5, 7` gibt es keine Produktformel über Einheitswurzeln: die Nullstellen von `Z` liegen nicht in
  Kreisteilungskörpern (`qfactors.py`, Diskriminanten mit großen Primfaktoren).
- Für `q ≥ 3` gilt in fast allen gerechneten Fällen in Teil 3 Gleichheit `S₊S₋ = ± g(μ)g(−μ)`. Ausnahmen: `q = 5, n = 7` und
  `q = 7, n = 5`. Für `q = 1` gilt sie ab `n = 2` nie. Ob `S₊ = ± g` in einem geeigneten Sinn „generisch“ gilt, ist offen.
- Zur Einordnung: `l | a`, `l | b` und „`s` ist Summe zweier Quadrate“ folgen sofort aus den Definitionen. Der Gehalt des
  Satzes ist, dass `s` klein ist (Teil 3). Hanusas `s` ist nur über Daten festgelegt; bei `q = 5, n = 7` weicht unser
  `s = 25` von seinem `s = 100` ab.
- Unabhängige Gegenprüfung (eigener Code in `review-q/`, auch Kerne über `F_p[x]/((x−μ₀)^k)` und über `C`): kein Fehler
  in der Sache gefunden; die Anmerkungen sind eingearbeitet.
- Offen: Hanusas Aussage über den Grenzwert der Quotienten von `s`. Sie wäre jetzt eine Frage über das Wachstum von
  `|g_{n,q}(i)|`, also über eine Familie von `(n+h) × (n+h−1)`-Bandmatrizen.

## 8. Numerische Prüfung

| Skript | prüft |
|---|---|
| `qpillow.py` | Region gegen OEIS (`q = 5`: `n ≤ 12`, `q = 7`: `n ≤ 10`) |
| `qsym.py` | `D = ± D₊D₋`, `G = ggT(D₊, D₋)`, `D₊(i) = a + bi`, `a² + b² = #AP`, `G(i)` reell oder rein imaginär |
| `qcyl.py` | `S₊S₋` teilt `g(μ)g(−μ)` für `q = 3` (`n ≤ 8`), `5` (`n ≤ 11`), `7` (`n ≤ 10`), `9` (`n ≤ 9`) |
| `qmodes.py` | Kernvektoren haben die Form `Θ^y · Γ(m)` mit `|Θ| = 1` |
