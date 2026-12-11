# Domino-Belegungen des Aztec Pillow: Produktformel und Beweis von Propps Vermutung

Stand: 11.12.2026. Die Sätze 1 (bei `t`-Gewichtung, in der Form `Z_n^N = ∏` über alle 3-Teilmengen), 2 und 3 sind in Lean 4 formalisiert und geprüft (`Mathebeweise/Pillow/`, Sätze `Pillow.product_formula`, `Pillow.propp`, `Pillow.tong`). Noch nicht von Menschen vom Fach geprüft.
Alle Aussagen sind zusätzlich numerisch geprüft (Skripte am Ende).

## 1. Aussagen

**Das Kissen.** Für `n ≥ 1` besteht `AP_n` aus den Zellen `(x, y) ∈ Z²` mit

- Zeile `y = 1 + j` (`j ≥ 0`): `−n + 3j ≤ x ≤ n − 1 − j`,
- Zeile `y = −j` (`j ≥ 0`): `−n + j ≤ x ≤ n − 1 − 3j`,

jeweils solange die Zeile nicht leer ist. Die beiden mittleren Zeilen haben `2n` Zellen, jede weitere Zeile vier weniger.
Das ist der „3-pillow der Ordnung n“ aus OEIS A112833 (in Lean mit Hanusas Definition verglichen, siehe Abschnitt 10).

Sei `N = n + 3` und `ζ = e^{2πi/N}`. Für eine dreielementige Teilmenge `T = {a, b, c}` von `Z_N` sei
`S_T = ζ^a + ζ^b + ζ^c`. Verschiebt man `T` um `r`, wird `S_T` mit `ζ^r` multipliziert, `|S_T|` hängt also nur von der
Klasse von `T` modulo Drehung ab. `Ω_N` bezeichne die Menge dieser Klassen.

Für eine Belegung `τ` von `AP_n` sei `v(τ)` die Anzahl der stehenden (vertikalen) Dominosteine und
`Z_n(t) = Σ_τ t^{v(τ)}`.

**Satz 1 (Produktformel).** Für alle `n ≥ 1` gilt

> `Z_n(t) = ∏_{T ∈ Ω_N} (1 + t² |S_T|²)`.

Insbesondere ist die Anzahl der Belegungen `#AP_n = Z_n(1) = ∏_{T ∈ Ω_N} (1 + |ζ^a + ζ^b + ζ^c|²)`.

**Satz 2 (Propps Vermutung; Problem 13 in Propp 1999, Vermutung 5.6 bei Hanusa).** Sei
`s_n = ∏_{d=1}^{⌊(N−1)/2⌋} (1 + (1 + 2cos(2πd/N))²)`. Dann ist `s_n` eine ganze Zahl, die Folge `s_0, s_1, …`
ist `1, 2, 5, 5, 13, 16, 37, 45, …` mit `s_n = 2s_{n−2} + 2s_{n−4} + 2s_{n−6} − s_{n−8}` (OEIS A112835), und

> `#AP_n = s_n · l_n²` mit einer ganzen Zahl `l_n`.

**Satz 3 (Tongs Teilbarkeitsvermutung).** Gilt `(m + 3) | (n + 3)`, so gilt `#AP_m | #AP_n`.

## 2. Koordinaten

Für eine Zelle sei `s = x + y` und `m = x − 3y + 2`.

**Lemma 2.1.** `(x, y) ∈ AP_n` genau dann, wenn `|s| ≤ n` und `|m| ≤ n + 1`.

*Beweis.* Zeile `y = 1 + j`: `x ≥ −n + 3j` heißt `m ≥ −n − 1`, und `x ≤ n − 1 − j` heißt `s ≤ n`. Aus `m ≥ −n−1`
folgt `s = m + 4y − 2 ≥ −n + 1 + 4j ≥ −n`, aus `s ≤ n` folgt `m = s − 4y + 2 ≤ n − 2 − 4j ≤ n + 1`.
Zeile `y = −j`: `x ≥ −n + j` heißt `s ≥ −n`, `x ≤ n − 1 − 3j` heißt `m ≤ n + 1`, und die beiden anderen
Ungleichungen folgen ebenso. Umgekehrt: Für `y ≥ 1` sind `m ≥ −n−1` und `s ≤ n` genau die beiden Zeilengrenzen,
für `y ≤ 0` sind es `s ≥ −n` und `m ≤ n+1`. Erfüllt ein Punkt alle vier Ungleichungen, liegt er also in seiner Zeile. ∎

Es gilt stets `m − s = 2 − 4y ≡ 2 (mod 4)`. Wir färben die Zellen nach der Parität von `s`.
Die Farbe mit `s ≡ n (mod 2)` heiße **P**, die andere **Q**. Die Randdiagonalen `s = ±n` bestehen aus P-Zellen.
Jeder Dominostein bedeckt eine P- und eine Q-Zelle; `|P| = |Q|` ist die halbe Zellenzahl:
`|P| = n(n+2)/2` für gerades `n`, `|P| = (n+1)²/2` für ungerades `n`.

Nachbarn einer Zelle `(s, m)`: waagrecht `(s ± 1, m ± 1)`, senkrecht `(s + 1, m − 3)` (oben) und `(s − 1, m + 3)` (unten).

## 3. Kasteleyn-Matrix

Sei `M(t)` die `Q × P`-Matrix mit Eintrag `1` für waagrecht benachbarte Zellen, `i·t` für senkrecht benachbarte
und `0` sonst. Wegen `|P| = |Q|` ist `M(t)` quadratisch. Die Region ist einfach zusammenhängend (jede Zeile ist ein
Intervall, benachbarte Zeilen überlappen in einem Intervall), alle beschränkten Flächen des Zellgraphen sind also
Einheitsquadrate. Für ein Einheitsquadrat ist das alternierende Produkt der Gewichte `1·1/(i·i) = −1`; „waagrecht 1,
senkrecht i“ ist damit eine Kasteleyn-Gewichtung. In `det M(t)` trägt eine Belegung mit `v` stehenden Steinen den Term
`sgn(π) · i^v · t^v` bei. Der Satz von Kasteleyn (für `t = 1`) sagt, dass die Phase `sgn(π) · i^v` für alle Belegungen
dieselbe ist. Es gibt also eine Konstante `c` mit `|c| = 1` und

> `det M(t) = c · Z_n(t)` als Polynome in `t`.

`Z_n(0) = 1`, denn ohne stehende Steine ist jede Zeile (gerade Länge) eindeutig liegend belegt.

Eine Funktion `φ` auf den P-Zellen liegt im Kern von `M(t₀)` genau dann, wenn mit `μ = i·t₀` für jede Q-Zelle `q = (x, y)` gilt

> (★) `φ(x+1, y) + φ(x−1, y) + μ·(φ(x, y+1) + φ(x, y−1)) = 0`,

wobei `φ` außerhalb von `AP_n` als `0` gelesen wird.

## 4. Explizite Kernvektoren

Sei `T = {a₁, a₂, a₃}` mit `S = S_T ≠ 0` und `σ = a₁ + a₂ + a₃`. Setze

- `ρ = −S / (ζ^σ · S̄)` (also `|ρ| = 1`), `w_j = ρ ζ^{a_j}` (paarweise verschieden),
- `Θ` eine der beiden Wurzeln von `Θ² = −ρ³ ζ^σ`,
- `μ = −Θ / (ρ S)`.

Ersetzt man `T` durch `T + r`, so wird `S` zu `ζ^r S`, `σ` zu `σ + 3r` und `ρ` zu `ρ ζ^{−r}`. Die Menge `{w_j}`,
`Θ²` und damit das Paar `{μ, −μ}` hängen also nur von der Klasse von `T` ab.

**Lemma 4.1.** `μ² = 1/|S|²`, also `μ = ±1/|S|`; die beiden Wahlen von `Θ` liefern die beiden Vorzeichen.
Die `w_j` sind genau die Nullstellen von `μΘ⁻¹ w³ + w² + w + μΘ`.

*Beweis.* `μ² = Θ²/(ρ²S²) = −ρ ζ^σ / S² = 1/(S S̄)`. Die elementarsymmetrischen Funktionen der `w_j` sind
`e₁ = ρS`, `e₂ = ρ² ζ^σ S̄` (denn `ζ^{a_j + a_k} = ζ^σ ζ^{−a_l}`) und `e₃ = ρ³ ζ^σ`. Nach Definition von `ρ` ist
`e₂ = −ρS = −e₁`. Das Polynom hat die Nullstellensummen `−Θ/μ`, `Θ/μ`, `−Θ²`; das sind genau `e₁, e₂, e₃`. ∎

Sei `d = (w₂ − w₃, w₃ − w₁, w₁ − w₂)` und `G(M) = Σ_j d_j w_j^M` für `M ∈ Z`. Für P-farbige Punkte `(x, y) ∈ Z²` setze

> `F(x, y) = Θ^y · G((x − 3y + n + 6)/2)`.

(Für P-Punkte ist `x − 3y ≡ x + y ≡ n (mod 2)`, das Argument ist ganzzahlig.)

**Lemma 4.2.**
1. `G(M+2)·μΘ⁻¹ + G(M+1) + G(M) + μΘ·G(M−1) = 0` für alle `M`.
2. `G(0) = G(1) = 0`, `G(M + N) = ρ^N G(M)`, also auch `G(N) = G(N+1) = 0`.
3. `G(2) ≠ 0`.

*Beweis.* (1) gilt für jede Exponentialfolge `w_j^M`, weil `w_j` Nullstelle des Polynoms aus Lemma 4.1 ist.
(2) `Σ d_j = 0` und `Σ d_j w_j = 0` rechnet man nach; `w_j^N = ρ^N` für alle `j`.
(3) Wäre `G(2) = 0`, so wäre `G ≡ 0` nach (1) (Rekursion der Ordnung 3 mit Randkoeffizienten `≠ 0`). Die Folgen
`w_j^M` sind für verschiedene `w_j` linear unabhängig, und `d ≠ 0`. Widerspruch. ∎

**Satz 4.3.** `φ_T := F|_{AP_n}` (auf den P-Zellen) ist ein von Null verschiedener Kernvektor von `M(t₀)` mit `i·t₀ = μ`,
also `t₀ = ∓ i/|S_T|`.

*Beweis.* *F erfüllt (★) auf ganz Z².* Für einen Q-Punkt `(x, y)` sei `M' = (x − 3y + n + 5)/2`. Dann ist
`F(x+1,y) = Θ^y G(M'+1)`, `F(x−1,y) = Θ^y G(M')`, `F(x,y+1) = Θ^{y+1} G(M'−1)`, `F(x,y−1) = Θ^{y−1} G(M'+2)`.
Die linke Seite von (★) ist `Θ^y` mal dem Ausdruck in Lemma 4.2(1).

*Randbedingung.* Sei `q` eine Q-Zelle von `AP_n`, also `|s| ≤ n − 1`, `|m| ≤ n + 1`. Ein P-Nachbar hat
`|s| ≤ n` und `m' ∈ {m ± 1, m ± 3}`, also `|m'| ≤ n + 4`. P-Punkte haben `m' ≡ n (mod 2)`. Liegt der Nachbar nicht
in `AP_n`, so ist nach Lemma 2.1 `m' ∈ {±(n+2), ±(n+4)}`. Dort ist `(x − 3y + n + 6)/2 = (m' + n + 4)/2 ∈ {N, N+1, 1, 0}`,
also `F = 0` nach Lemma 4.2(2). Damit erfüllt `φ_T` die Gleichung (★) an jeder Q-Zelle.

*Nicht Null.* Die P-Zelle mit `m = −n`, `s = −n + 2` liegt in `AP_n`; dort ist das Argument von `G` gleich `2`. ∎

## 5. Vielfachheiten

**Lemma 5.1.** Sei `φ` im Kern von `M(t₀)` und `φ = 0` auf allen P-Zellen mit `s ≤ s₀`, wobei `s₀ ≥ −n` und `s₀ ≡ n (mod 2)`.
Dann ist `φ = 0` auch auf den P-Zellen mit `s = s₀ + 2`.

*Beweis.* Sei `c = (x, y)` eine P-Zelle mit `s = s₀ + 2 ≤ n`. Ihr linker Nachbar `q = (x−1, y)` hat `s = s₀ + 1` und
`m_q = m_c − 1`, liegt also nach Lemma 2.1 in `AP_n`. Die P-Nachbarn von `q` sind `(x−2, y)` und `(x−1, y−1)` (beide
mit `s = s₀`, dort ist `φ = 0`), `c` (waagrecht) und `c' = (x−1, y+1)` (senkrecht, `m_{c'} = m_c − 4`). Gleichung (★)
bei `q` lautet `φ(c) + μ φ(c') = 0`. Für die P-Zelle mit kleinstem `m` auf der Diagonale liegt `c'` außerhalb,
also `φ(c) = 0`; aufsteigend in `m` folgt `φ(c) = 0` für alle. ∎

**Lemma 5.2.** Seien `T₁, …, T_g` paarweise verschiedene Klassen mit `|S_{T_i}| = r > 0`, und seien `φ_i` die
Kernvektoren aus Satz 4.3 zum selben `μ ∈ {1/r, −1/r}` mit Parametern `Θ_i`. Dann sind die `Θ_i` paarweise
verschieden und `φ_1, …, φ_g` linear unabhängig.

*Beweis.* Aus `μ` und `Θ` ergibt sich das Polynom aus Lemma 4.1, also die Menge `{ρ ζ^{a_j}}`. Zwei Mengen
`ρζ^{T}` und `ρ'ζ^{T'}` sind nur gleich, wenn `ρ/ρ'` eine `N`-te Einheitswurzel und `T'` eine Verschiebung von `T` ist.
Also sind die `Θ_i` verschieden.

Für `n = 1` ist `g = 1`. Sei `n ≥ 2` und `Σ c_i φ_i = 0`. Für eine P-Zelle `c = (x, y)` mit `s ≤ n − 4` liegt
`c⁺ = (x+3, y+1)` in `AP_n` (gleiches `m`, `s + 4`), und `φ_i(c⁺) = Θ_i φ_i(c)`. Also verschwindet
`ψ = Σ c_i Θ_i φ_i` auf allen P-Zellen mit `s ≤ n − 4`. `ψ` liegt im Kern, nach Lemma 5.1 (zweimal) ist `ψ = 0`.
Induktiv ist `Σ c_i Θ_i^k φ_i = 0` für alle `k ≥ 0`. Da die `Θ_i` verschieden sind (Vandermonde), folgt
`c_i φ_i = 0`, also `c_i = 0`. ∎

**Folgerung 5.3.** Für jedes `r > 0` sind `t = i/r` und `t = −i/r` Nullstellen von `Z_n` der Vielfachheit mindestens
`g_r = #{T ∈ Ω_N : |S_T| = r}`. Also teilt `∏_{T: S_T ≠ 0} (1 + t²|S_T|²)` das Polynom `Z_n(t)`.

(Hat eine Polynommatrix `A(t)` an der Stelle `t₀` einen Kern der Dimension `g`, so hat ihre Determinante dort eine
Nullstelle der Ordnung mindestens `g`: Ergänzt man eine Basis des Kerns zu einer invertierbaren Matrix `U`, so
verschwinden `g` Spalten von `A(t)·U` bei `t₀`, sind also durch `t − t₀` teilbar.)

## 6. Gradschranke

**Lemma 6.1.** Jede Belegung von `AP_n` hat höchstens `2ω` stehende Steine, mit `ω = ⌊(n+1)(n+2)/6⌋`.

*Beweis.* Für `−n ≤ x ≤ n − 1` sei `f_x` die Anzahl der P-Zellen minus die Anzahl der Q-Zellen in den Spalten `≤ x`.
Steine, die ganz links vom Schnitt hinter Spalte `x` liegen, bedecken gleich viele P- und Q-Zellen. Also kreuzen
mindestens `|f_x|` liegende Steine diesen Schnitt, und die Zahl der liegenden Steine ist mindestens `Σ_x |f_x|`.

Mit `a = x + n`, `b = n − 1 − x` (also `a + b = 2n − 1`): Eine Zeile trägt zu `f_x` nur bei, wenn sie links vom Schnitt
ungerade viele Zellen hat; dann trägt sie die Farbe ihrer ersten Zelle bei. Die erste Zelle der Zeile `y = −j` hat
`s = −n` (Farbe P), die der Zeile `y = 1 + j` hat `s = −n + 4j + 1` (Farbe Q). Das ergibt

`f_x = #{j ≥ 0 : j ≡ a (2), j ≤ a, 3j ≤ b} − #{j ≥ 0 : j ≡ a (2), 3j ≤ a, j ≤ b}`.

Für `a < b` ist die zweite Menge in der ersten enthalten, für `a > b` umgekehrt. Mit `a = j + 2u` bzw. `b = j + 2u + 1`
wird in beiden Fällen die Differenzmenge zu `{(u, j) : 0 ≤ u < j, 2j + u ≤ n − 1}`. Also

`Σ_x |f_x| = 2E`, `E = #{(u, j) : 0 ≤ u < j, 2j + u ≤ n − 1} = Σ_{j=1}^{⌊n/3⌋} j + Σ_{j=⌊n/3⌋+1}^{⌊(n−1)/2⌋} (n − 2j)`.

Die Zahl der stehenden Steine ist höchstens `|P| − 2E`. Für `n = 6k + r` ergibt sich `|P| − 2E = 2ω` aus dieser Tabelle:

| `r` | `|P|` | `E` | `ω` |
|---|---|---|---|
| 0 | `18k² + 6k` | `3k²` | `6k² + 3k` |
| 1 | `18k² + 12k + 2` | `3k² + k` | `6k² + 5k + 1` |
| 2 | `18k² + 18k + 4` | `3k² + 2k` | `6k² + 7k + 2` |
| 3 | `18k² + 24k + 8` | `3k² + 3k + 1` | `6k² + 9k + 3` |
| 4 | `18k² + 30k + 12` | `3k² + 4k + 1` | `6k² + 11k + 5` |
| 5 | `18k² + 36k + 18` | `3k² + 5k + 2` | `6k² + 13k + 7` |

(`E` aus der Summenformel mit `⌊n/3⌋ = 2k + ⌊r/3⌋`; symbolisch nachgerechnet in `check_lemmas.py`.) ∎

**Lemma 6.2.** `#{T ∈ Ω_N : S_T ≠ 0} = ω`.

*Beweis.* `S_T = 0` gilt genau für die gleichseitigen Dreiecke `{a, a + N/3, a + 2N/3}`: Aus `ζ^a + ζ^b = −ζ^c`
folgt `|ζ^a + ζ^b| = 1`, der Winkel zwischen `ζ^a` und `ζ^b` ist also 120°, und ebenso für die anderen Paare.
Solche Dreiecke gibt es nur für `3 | N`, und sie bilden eine Klasse. Nur die Drehungen um `N/3` und `2N/3` lassen
dreielementige Mengen fest, und zwar je `N/3` Stück. Nach Burnside ist `|Ω_N| = (N−1)(N−2)/6` für `3 ∤ N` und `(N−1)(N−2)/6 + 2/3` für `3 | N`.
In beiden Fällen ist die Zahl der Klassen mit `S_T ≠ 0` gleich `⌊(N−1)(N−2)/6⌋ = ω`. ∎

## 7. Beweis von Satz 1

Nach Folgerung 5.3 ist `Z_n(t) = R(t) · ∏_{S_T ≠ 0} (1 + t²|S_T|²)` mit einem Polynom `R`. Das Produkt hat nach
Lemma 6.2 den Grad `2ω`, und `Z_n` hat nach Lemma 6.1 höchstens den Grad `2ω`. Also ist `R` konstant, und wegen
`Z_n(0) = 1` ist `R = 1`. Klassen mit `S_T = 0` tragen den Faktor `1` bei. ∎

## 8. Beweis von Satz 2 und Satz 3

Die Galoisgruppe von `Q(ζ)` besteht aus den Abbildungen `ζ ↦ ζ^u` mit `u ∈ (Z/N)^×`. Sie ist abelsch und vertauscht
daher mit der komplexen Konjugation; sie bildet also `|S_T|² = S_T · S̄_T` auf `|S_{uT}|²` ab und permutiert `Ω_N`.
Jeder Faktor `1 + |S_T|²` ist ganzalgebraisch.

**Symmetrische Klassen.** Eine Klasse heißt symmetrisch, wenn sie mit ihrem Negativ `−T` übereinstimmt. Das sind
genau die Klassen von `{−d, 0, d}` mit `1 ≤ d ≤ ⌊(N−1)/2⌋`: Ist `−T = T + r`, so ist `x ↦ −x − r` eine Involution
der dreielementigen Menge `T`, hat also einen Fixpunkt, den man nach `0` verschiebt. Diese Klassen sind paarweise
verschieden, denn die Abstände der drei Punkte auf dem Ring sind `{d, d, N − 2d}`, und daraus ist `d` bestimmt.
Für sie ist `S_T = 1 + 2cos(2πd/N)`. Ihr Beitrag zum Produkt ist `s_n`.

**Übrige Klassen.** Sie zerfallen in Paare `{T, −T}` mit `|S_T| = |S_{−T}|`. Ihr Beitrag ist `l_n²` mit
`l_n = ∏_{Paare} (1 + |S_T|²)`.

`s_n` und `l_n` sind ganzalgebraisch und galoisinvariant (die Galoisgruppe erhält „symmetrisch“ und permutiert die
Paare), also ganze Zahlen. Damit ist `#AP_n = s_n l_n²`.

**Rekursion für `s_n`.** Es ist `1 + x² = (1 − ix)(1 + ix)` und `1 − i(1 + 2c) = −i(2c + 1 + i)`. Sei
`p_N(X) = ∏_{d=1}^{⌊(N−1)/2⌋} (X − 2cos(2πd/N))`. Diese Polynome erfüllen `p_{N+2} = X p_N − p_{N−2}`
(Tschebyschow). Mit `w_n = i^{⌊(N−1)/2⌋} p_N(−1−i)` ist `s_n = |w_n|²` und
`w_{n+2} = (1 − i) w_n + w_{n−2}`, `w_0 = 1`, `w_1 = 1 − i`, `w_2 = 2 − i`, `w_3 = 1 − 2i`.
Sind `λ₁, λ₂` die Nullstellen von `λ² − (1−i)λ − 1`, so ist `|λ₁|² + |λ₂|² = 1 + √5`, `|λ₁λ₂| = 1`, und
`|w|²` erfüllt in Zweierschritten die Rekursion mit charakteristischem Polynom
`(X² − (1+√5)X + 1)(X² − (1−√5)X + 1) = X⁴ − 2X³ − 2X² − 2X + 1`. Das ist die Rekursion aus Satz 2;
die Anfangswerte stimmen mit A112835 überein. ∎

**Satz 3.** Sei `N' = m + 3` ein Teiler von `N = n + 3` und `k = N/N'`. Die Abbildung `T ↦ kT` bildet `Ω_{N'}`
injektiv nach `Ω_N` ab und erhält `S_T`. Der Quotient `#AP_n / #AP_m` ist das Produkt der Faktoren `1 + |S_T|²`
über die Klassen außerhalb des Bildes. Das Bild besteht aus den Klassen mit einem Vertreter in der Untergruppe
`kZ_N` und ist galoisinvariant. Der Quotient ist also eine galoisinvariante ganzalgebraische Zahl, das heißt eine
ganze Zahl. Dieselbe Abbildung erhält symmetrische Klassen und Paare, es gilt also auch `s_m | s_n` und `l_m | l_n`. ∎

## 9. Numerische Prüfung

| Skript | prüft |
|---|---|
| `pillow.py` | Region gegen A112833 für `n ≤ 14`; `#AP_n / s_n` ist Quadratzahl |
| `verify_main.py` | Satz 1 als Polynomidentität, alle Koeffizienten exakt, `n ≤ 11` |
| `nullvec.py` | Satz 4.3 für alle Klassen und beide Vorzeichen, `n ≤ 14` |
| `degbound.py` | Lemma 6.1 (Schranke `= 2ω`) für `n ≤ 300` |
| `lpdual.py` | maximale Zahl stehender Steine `= 2ω` (lineares Programm) für `n ≤ 12` |
| `gauss.py` | `det(P_n + iR_n) = l_n w_n` (Hanusas Matrix) für `n ≤ 30` |
| `check_lemmas.py` | Lemma 2.1, Formel für `E`, Lemma 6.2, Rekursion für `s_n` |

## 10. Offene Punkte

- Der Beweis ist mit KI-Unterstützung (Claude) gefunden und noch von keinem Menschen geprüft. Ein zweiter,
  unabhängiger KI-Durchgang (eigener Code ohne Determinanten, Satz 1 exakt bis `n = 13`) fand keinen Fehler in der
  Sache; seine Anmerkungen sind eingearbeitet. Die Prüfskripte dazu liegen in `review/`.
- Das Kosinusprodukt für `s_n` allein ist in anderem Zusammenhang bekannt (OEIS A112835 verweist auf Mednykh–Mednykh,
  arXiv 1711.00175); diese Arbeit habe ich nicht gelesen.
- Der Satz von Kasteleyn wird hier als bekannt vorausgesetzt. Die Lean-Fassung braucht ihn nicht: dort wird
  `det = Σ` über Belegungen für diese Regionen direkt bewiesen (`DetPerm.lean`, `Kasteleyn.lean`).
- Lean-Formalisierung: vollständig für die Sätze 1–3, ohne `sorry`, nur Standardaxiome.
- Zur Definition des Kissens: Hanusa (arXiv:math/0512060, Einleitung) definiert `AP_n` als Vereinigung der
  Einheitsquadrate, deren Ecken `|x + y| < n + 1` und `|3y − x| < n + 3` erfüllen, mit `2n` Quadraten in den
  Mittelzeilen. Wörtlich mit `<` hätten die Mittelzeilen Länge `2n − 2`; mit `≤` stimmt die Länge `2n`.
  `Shape.lean` beweist: `region n` ist genau dieses Gebiet mit `≤` (um ein Feld verschoben,
  `mem_region_iff_hanusa`), hat die Zeilenform der OEIS-Beschreibung (`central_band`, `upper_row`, `lower_row`,
  `region_rot`). `SmallValues.lean` beweist die ersten Anzahlen direkt aus der Definition.
  Ein unabhängiger Prüfdurchgang (eigener Zähler nach der OEIS-Beschreibung, `audit/`) fand `region n` für
  `n ≤ 10` zellgenau gleich und die OEIS-Werte für `n ≤ 11`.
- Tongs Teilbarkeit: F. Tong, Electron. J. Combin. 23(3) (2016) #P3.5 (arXiv:1406.0669), Einleitung; als
  offenes Problem 29 in T. Lai, arXiv:2109.01466. Indizierung dort wie hier (`AP_n` hat Breite `2n`).
- Stand der Literatur (Suche vom 11.12.2026): Propps aktualisierte Problemliste (2015) und Lais Übersicht (2021)
  führen beide Fragen als offen; in arXiv-Metadaten und Websuche fand sich kein Beweis und keine Produktformel.
  Nicht geprüft: Google Scholar, MathSciNet, zbMATH.
- Satz 3 wird in Lean ohne Bahnen bewiesen (`Tong.lean`): für `N = dM` liefern die Tripel `dT + r` (`r < d`) den
  Faktor `A_M^N` in `A_N^N`; der Rest ist ganz-algebraisch, also ist `A_N / A_M` rational und ganz.
- Werte aus der Formel, mit der Determinante gegengerechnet (`next_values.py`) und gleich den OEIS-Einträgen
  (A112833 samt b-Datei bis `n = 100`; verglichen bis `n = 22`): `#AP_15 = 3145 · 1730799376²`,
  `#AP_16 = 7561 · 29728075177²`, `#AP_17 = 9090 · 881736342784²`.
- Ob die Produktformel in der Literatur schon vorkommt, ist nur durch Suche ohne Treffer belegt.
