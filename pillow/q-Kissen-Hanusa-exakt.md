# Ungerade Kissen: die exakte Zerlegung `#AP = l² · s` und der Grenzwert 2

Fortsetzung von `q-Kissen-Beweis.md` (im Folgenden **[I]**). Bezeichnungen wie dort: `q = 2h − 1` ungerade, `n ≥ 1`,
Koordinaten `s = x + y`, `m = x − qy + h`, Kissen `|s| ≤ n`, `|m| ≤ n + h − 1`, Gleichung (★), Drehung `R`,
Verschiebung `T`, Determinanten `D₊, D₋ ∈ Z[μ]` auf den `R`-symmetrischen bzw. `R`-antisymmetrischen Funktionen.

Durchgehend sei

`r = n + h − 1`, `π = (−1)^{r+1}`.

## 1. Aussagen

**Die Zylindermatrix und ihr quadratischer Block.** `𝔓 = {m ≡ r − 1 (2), |m| ≤ r − 1}` (`r` Stellen),
`𝔔 = {m' ≡ r (2), |m'| ≤ r}` (`r + 1` Stellen). `B(μ)` ist die `𝔔 × 𝔓`-Matrix mit Eintrag `1` für `|m − m'| = 1` und
`μ` für `|m − m'| = q` (wie in [I]). Die Spiegelung `m ↦ −m` erhält `𝔓`, `𝔔` und `B`. Für `ε = ±1` sei `𝔓^ε` der Raum der
Funktionen `Γ` auf `𝔓` mit `Γ(−m) = εΓ(m)`, ebenso `𝔔^ε`. Dann `B(𝔓^ε) ⊆ 𝔔^ε`. Abzählen (`0 ∈ 𝔓` genau für `r` ungerade,
`0 ∈ 𝔔` genau für `r` gerade):

| | `dim 𝔓^π` | `dim 𝔔^π` | `dim 𝔓^{−π}` | `dim 𝔔^{−π}` |
|---|---|---|---|---|
| `r` ungerade, `π = +1` | `(r+1)/2` | `(r+1)/2` | `(r−1)/2` | `(r+1)/2` |
| `r` gerade, `π = −1` | `r/2` | `r/2` | `r/2` | `r/2 + 1` |

Auf den `π`-symmetrischen Funktionen ist `B` also quadratisch. Sei `F = F_r(μ)` die Matrix von `B : 𝔓^π → 𝔔^π`:
Spalten zur Basis `e_m + π e_{−m}` (`m ∈ 𝔓, m > 0`) und, für `r` ungerade, `e_0`; Zeilen `m' ∈ 𝔔`, `m' > 0`. Setze

`χ_r(μ) = det F_r(μ) ∈ Z[μ]`, Größe `k = ⌈r/2⌉`.

**Satz A.** Für alle ungeraden `q ≥ 1` und alle `n ≥ 1` gilt

`D_π(μ) = L(μ) · χ_r(μ)` mit `L ∈ Z[μ]` und `L(−μ) = L(μ)`.

(`D_π` ist `D₊` für `r` ungerade und `D₋` für `r` gerade.)

**Folgerung A.** Sei `l = |L(i)|` und `s = |χ_r(i)|²`. Dann ist `L(i) ∈ Z`, `l ∈ N`, und

`#AP^q_n = l² · s`, `D_π(i) = a + bi = L(i) · χ_r(i)`, also `#AP^q_n = a² + b²`, `l | a`, `l | b`,

`s = c² + d²` mit `χ_r(i) = c + di`, und `s ≤ 4^{n+h−1}`.

**Satz B (Grenzwert).** Sei `q ≥ 3` ungerade, `s_n = |χ_{n+h−1}(i)|²`. Das Polynom
`P(w) = i + w^{h−1} + w^h + i·w^{2h−1}` hat die einfache Nullstelle `−1` und sonst `h − 1` Paare `w_j, 1/w_j` einfacher
Nullstellen mit `|w_j| > 1`. Mit `ρ_q = ∏_j |w_j|²` gilt

`s_{n+2} / s_n → ρ_q` und `s_n² / (s_{n−1} · s_{n+1}) → 2` für `n + h` gerade, `→ 1/2` für `n + h` ungerade.

**Vergleich mit Hanusa (Conjecture 6.1).** Hanusa definiert `l_{n,q}` und `s_{n,q}` nicht, er gibt Tabellen an (OEIS
A112834–A112844). Die hier definierten Zahlen stimmen mit allen dort veröffentlichten Werten überein (Abschnitt 8):
`s` in allen 128 Termen mit `n ≥ 1` für `q = 3, 5, 7, 9` (die Terme zu `n = 0` sind `1` und stimmen auch), `l` in
allen 109 Termen von A112834, A112837, A112840, A112843. Für diese `l, s` beweisen Satz A, Folgerung A
und Satz B alle drei Teile der Vermutung. Zum zweiten Teil: Hanusas Quotient „`s_{2n+1}/s_{2n}` zu `s_{2n+2}/s_{2n+1}`“
ist `s_N²/(s_{N−1}s_{N+1})` mit `N = 2n + 1`; er strebt gegen `2` für `q ≡ 1 (mod 4)` und gegen `1/2` für
`q ≡ 3 (mod 4)` (dann ist der umgekehrte Quotient im Grenzwert `2`). Seine Tabelle der Grenzwerte `ρ` von
`s_n/s_{n−2}` (`2.890053636`, `3.0821372`, `3.145`, `3.18`) passt zu `ρ_3 = 2.8900536…`, `ρ_5 = 3.0821372…`,
`ρ_7 = 3.1430107…`, `ρ_9 = 3.1690303…`; die letzten beiden Tabellenwerte sind dort nur auf zwei bis drei Stellen
geschätzt.

## 2. Der Block `F` bei `μ = 0` und der Linkskern von `B`

**Lemma 2.1.** `χ_r(0) = ±1`. Insbesondere ist `χ_r ≠ 0` und primitiv.

*Beweis.* Bei `μ = 0` ist `(FΓ)(m') = Γ(m'+1) + Γ(m'−1)` für `m' ∈ 𝔔`, `m' > 0`. Ordne die Zeilen absteigend
`m' = r, r−2, …`. Zeile `r` enthält nur `Γ(r−1)`. Jede weitere Zeile `m'` enthält `Γ(m'+1)` (schon dagewesen) und
`Γ(m'−1)` mit Koeffizient `1`; dabei ist `m' − 1 ≥ 0`, und `m' − 1 = 0` kommt nur für `r` ungerade vor (Basisvektor `e_0`).
Die Unbekannten `Γ(m'−1)` durchlaufen genau die Basis. Die Matrix ist dreieckig mit Einsen auf der Diagonale. ∎

**Lemma 2.2.** Sei `c : 𝔔 → C[μ]` mit `c · B(μ) = 0` (Linkskern über `C[μ]`). Dann ist `c(−m') = −π · c(m')`.

*Beweis.* `B` zerfällt in die Blöcke `F : 𝔓^π → 𝔔^π` und `F' : 𝔓^{−π} → 𝔔^{−π}`. Zerlege `c = c^π + c^{−π}`. Dann ist
`c^π F = 0`, und wegen `det F = χ_r ≠ 0` folgt `c^π = 0`. ∎

**Lemma 2.3.** `χ_r` teilt in `Z[μ]` jeden maximalen Minor von `B`. Mit `g(i) ≠ 0` aus [I] ist also `χ_r(i) ≠ 0`.

*Beweis.* In den Basen aus symmetrischen und antisymmetrischen Vektoren ist `B' = UBV = F ⊕ F'` mit über `Q`
invertierbaren konstanten Matrizen `U, V`. Streicht man in `B'` eine Zeile des Blocks `F'`, so ist der Minor
`χ_r` mal ein maximaler Minor von `F'`; streicht man eine Zeile des Blocks `F`, so hat der Rest Rang höchstens
`(k − 1) + dim 𝔓^{−π} = r − 1`, der Minor ist `0`. Nach Cauchy–Binet sind die maximalen Minoren von `B = U^{−1}B'V^{−1}`
rationale Linearkombinationen derer von `B'`, also in `Q[μ]` durch `χ_r` teilbar, und weil `χ_r` primitiv ist, auch in
`Z[μ]`. ∎

## 3. Lösungen auf dem ganzen Streifen, mit Werten in einem Modul

Sei `O = C[μ]`. In [I], Abschnitt 3 und 4, darf man `A` durch einen beliebigen `O`-Modul `N` ersetzen: Funktionen
`φ : P_∞ → N`, Gleichung (★) mit der Wirkung von `μ` auf `N`. Lemma 3.1 (eindeutige Fortsetzung, Dreiecksgestalt mit
Koeffizienten in `O`) und Lemma 3.3 (Cayley–Hamilton für die `K × K`-Matrix über `O`, die `T` auf `U ≅ N^K`
beschreibt) gelten mit denselben Beweisen; an die Stelle des freien Moduls `A^K` tritt `N^K`, und `T` ist durch
dieselbe Matrix über `O` gegeben. Aus Lemma 3.3 folgt:

**Lemma 3.1'.** Sei `W_N` die Menge aller `φ : P_∞ → N`, die (★) an allen Zellen von `Q_∞` erfüllen. Die Einschränkung
`W_N → E_N` (Kern von `M(μ)` auf `N`-wertigen Funktionen auf `P`) ist bijektiv.

*Beweis.* Injektiv: Lemma 3.1 in [I] vorwärts und, mit `R`, rückwärts. Surjektiv: Zu `φ ∈ E_N` seien `φ⁺`, `φ⁻` die
Fortsetzungen aus Lemma 3.3. Sie stimmen auf `|s| ≤ n` überein; die zusammengesetzte Funktion erfüllt (★) überall, weil
jede Q-Zelle mit allen Nachbarn in `s ≥ −n` oder in `s ≤ n` liegt. ∎

Auf `W_N` wirken `(Tφ)(s, m) = φ(s + 2h, m)` und `(Rφ)(c) = φ(Rc)`, mit `R² = 1`, `R T R = T^{−1}`. Unter
`W_N ≅ E_N` sind das `T = T₊` und `R` aus [I].

**Zylinderlösungen.** `φ ∈ W_N` erfüllt `Tφ = φ` genau dann, wenn `φ(s, m) = Γ(m)` nur von `m` abhängt; (★) besagt dann
`B(μ)Γ = 0`. Also

`ker(T − 1 | W_N) ≅ ker_N B(μ) = {Γ : 𝔓 → N, BΓ = 0}`, und `R` entspricht der Spiegelung `Γ(m) ↦ Γ(−m)`. (3.1)

Insbesondere `ker(T − 1)^π ≅ ker_N F` (der `R`-Eigenraum zum Eigenwert `π`).

**Der lokale Modul.** Fixiere `μ₀ ∈ C`, `x = μ − μ₀`, und sei `N = O[x^{−1}]/O`. Jedes Element von `N` wird von einer
Potenz von `x` annulliert; `N_k = x^{−k}O/O ≅ O/x^k = A_k`. `N` ist ein teilbarer, also injektiver `O`-Modul
(Multiplikation mit `x` ist surjektiv, Multiplikation mit einem zu `x` teilerfremden Polynom bijektiv). Jedes `φ ∈ W_N`
ist durch endlich viele Werte bestimmt (Lemma 3.1'), also `W_N = ⋃_k W_{N_k}`, und `W_{N_k} ≅ E_{A_k}`. Nach [I],
Lemma 5.1(a) und Abschnitt 6 haben die aufsteigenden Räume `W_{N_k}^±` für alle `k ≥ ord_{μ₀} D` dieselbe Dimension
`ord_{μ₀} D_±`; die Vereinigung ist also stationär (ebenso für `ker_N F = ⋃_k ker_{N_k} F`), und für `k ≥ ord_{μ₀} D` ist

`dim_C W_N^± = dim_C E_{A_k}^± = ord_{μ₀} D_±`, `dim_C ker_N F = ord_{μ₀} χ_r`. (3.2)

## 4. Reinheit: `R` wirkt auf `W_N / (T − 1)W_N` als `π`

(In diesem Abschnitt bezeichnet `x` ein Element von `O^{(P_∞)}`, nicht mehr `μ − μ₀`; `R` und `Θ` bezeichnen sowohl
die Abbildungen der Zellen als auch die induzierten Modulabbildungen.)

Sei `C` der `O`-Modul mit Erzeugern `e_c` (`c ∈ P_∞`) und Relationen

`g_d = e_{(s+1,m+1)} + e_{(s−1,m−1)} + μ·[e_{(s+1,m−q)} + e_{(s−1,m+q)}]` für `d = (s, m) ∈ Q_∞`

(Terme außerhalb des Streifens fehlen). Also `C = O^{(P_∞)} / G`, `G` das Erzeugnis der `g_d`. Nach Definition ist
`Hom_O(C, N) = W_N`. Die Verschiebung `Θ e_{(s,m)} = e_{(s+2h,m)}` und die Drehung `R e_c = e_{Rc}` sind
`O`-lineare Automorphismen von `O^{(P_∞)}`, die `G` erhalten (`Θ g_d = g_{d+(2h,0)}`, `R g_d = g_{Rd}`), mit
`RΘR = Θ^{−1}`. Auf `W_N = Hom(C, N)` induzieren sie `T` und `R`.

Sei `ρ : O^{(P_∞)} → O^𝔓`, `e_{(s,m)} ↦ e_m`, und ebenso `ρ : O^{(Q_∞)} → O^𝔔`. Zwei Tatsachen über endlich getragene
Funktionen auf einer disjunkten Vereinigung von Kopien von `Z` (die Bahnen von `Θ`):

- (i) `Θ − 1` ist injektiv.
- (ii) `ρ(z) = 0` (alle Bahnsummen null) genau dann, wenn `z = (Θ − 1)z'` für ein endlich getragenes `z'`.

Ferner `ρ(Σ_d z_d g_d) = ρ(z) · B` (die Zeile `m'` von `B` ist `ρ(g_d)` für jedes `d` über `m'`).

**Lemma 4.1.** Auf `C₁ = ker(Θ − 1 | C)` wirkt `R` als Multiplikation mit `π`.

*Beweis.* Sei `x ∈ O^{(P_∞)}` mit `(Θ − 1)x ∈ G`, also `(Θ − 1)x = Σ_d z_d g_d` mit endlich getragenem `z`. Anwenden von
`ρ` gibt `0 = ρ(z)·B`, also liegt `ρ(z)` im Linkskern von `B` über `O`, und nach Lemma 2.2 ist
`ρ(z)(−m') = −π ρ(z)(m')`. Wende `R` an: `(Θ^{−1} − 1)Rx = Σ_d z_d g_{Rd}`, also
`(Θ − 1)Rx = −Θ Σ_d z_d g_{Rd} = Σ_d z'_d g_d` mit `z'_d = −z_{R(d − (2h,0))}`. Es ist `ρ(z')(m') = −ρ(z)(−m') = π ρ(z)(m')`.
Für `x' = Rx − πx` und `z'' = z' − πz` gilt also `(Θ − 1)x' = Σ_d z''_d g_d` und `ρ(z'') = 0`. Nach (ii) ist
`z'' = (Θ − 1)z'''`, also `(Θ − 1)(x' − Σ_d z'''_d g_d) = 0`, und nach (i) `x' = Σ_d z'''_d g_d ∈ G`. Das heißt
`Rx = πx` in `C`. ∎

**Lemma 4.2 (Reinheit).** Für alle `φ ∈ W_N` ist `Rφ − πφ ∈ (T − 1)W_N`.

*Beweis.* `ψ = Rφ − πφ : C → N` verschwindet auf `C₁`, denn `ψ(x) = φ(Rx − πx) = 0` für `x ∈ C₁` (Lemma 4.1).
Also faktorisiert `ψ` über `C/C₁ ≅ (Θ − 1)C ⊆ C`: es gibt `ψ₀ : (Θ − 1)C → N` mit `ψ₀((Θ − 1)x) = ψ(x)`. Weil `N`
injektiv ist, setzt sich `ψ₀` zu `ψ₁ : C → N` fort. Dann `ψ₁ ∈ W_N` und `ψ₁ ∘ (Θ − 1) = ψ`, das heißt `(T − 1)ψ₁ = ψ`. ∎

## 5. Eine Spurformel

**Lemma 5.1.** Sei `V` ein endlichdimensionaler `C`-Vektorraum, `T` invertierbar, `R² = 1`, `RTR = T^{−1}`, und es gebe
`τ ∈ {1, −1}` mit `(R − τ)V ⊆ (T − 1)V`. Sei `V₁` der verallgemeinerte Eigenraum von `T` zum Eigenwert `1`. Dann ist `V₁`
unter `R` stabil und

`tr(R | V₁) = τ · dim ker(T − 1)^τ`,

wobei `ker(T − 1)^τ = {v : Tv = v, Rv = τv}`.

*Beweis.* `R` bildet den verallgemeinerten Eigenraum zu `λ` auf den zu `λ^{−1}` ab, also `V₁` in sich. Auf den anderen
verallgemeinerten Eigenräumen ist `T − 1` invertierbar, also `V₁/(T−1)V₁ ≅ V/(T−1)V`, und `R` wirkt darauf als `τ`. Sei
`ν = T − 1` auf `V₁` (nilpotent), `I_j = ν^j V₁`. Aus `Rν = (T^{−1} − 1)R = −T^{−1}νR` folgt `R I_j = I_j`. Auf
`gr_j = I_j / I_{j+1}` induziert `ν` eine Surjektion `gr_j → gr_{j+1}`, und `T^{−1}` wirkt auf `gr_{j+1}` als Identität
(`T^{−1} − 1 = −T^{−1}ν`). Also `Rν = −νR` auf den `gr_j`, und mit `R = τ` auf `gr_0` folgt induktiv `R = (−1)^j τ` auf
`gr_j`. Mit `d_j = dim gr_j`: `tr(R | V₁) = τ Σ_j (−1)^j d_j`.

Sei `K = ker ν` (unter `R` stabil). Die Abbildung `(K ∩ I_j)/(K ∩ I_{j+1}) → gr_j` ist injektiv mit Bild
`ker(gr_j → gr_{j+1})`: Ist `v ∈ I_j` mit `νv ∈ I_{j+2} = νI_{j+1}`, so ist `v − v' ∈ K ∩ I_j` für ein `v' ∈ I_{j+1}`.
Also hat dieser Quotient Dimension `d_j − d_{j+1}`, und `R` wirkt auf ihm als `(−1)^j τ`. Folglich
`dim K^τ = Σ_{j gerade} (d_j − d_{j+1}) = Σ_j (−1)^j d_j`. ∎

## 6. Beweis von Satz A und Folgerung A

Fixiere `μ₀ ∈ C` und `N` wie in Abschnitt 3, `V = W_N` (endlichdimensional nach (3.2)).

**Eigenwert 1.** Nach Lemma 4.2 ist Lemma 5.1 mit `τ = π` anwendbar. Mit (3.1), (3.2):

`tr(R | V₁) = π · dim ker_N F = π · ord_{μ₀} χ_r(μ)`.

**Eigenwert −1.** Sei `(Jφ)(x, y) = (−1)^y φ(x, y)`. In (★) haben die waagerechten Nachbarn dasselbe `y`, die
senkrechten `y ± 1`. Also bildet `J` die Lösungen zu `μ` bijektiv auf die Lösungen zu `−μ` ab; genauer
`J : W_N → W_{N'}`, wobei `N'` der Modul `N` mit der Wirkung `μ ↦ −μ` ist, das heißt der lokale Modul zur Stelle `−μ₀`.
Die Verschiebung ändert `y` um 1, die Drehung bildet `y` auf `1 − y` ab: `J T J^{−1} = −T`, `J R J^{−1} = −R`.
Der verallgemeinerte Eigenraum `V_{−1}` von `T` geht auf den zum Eigenwert `1` an der Stelle `−μ₀`, und

`tr(R | V_{−1}) = −π · ord_{−μ₀} χ_r(μ) = −π · ord_{μ₀} χ_r(−μ)`.

**Übrige Eigenwerte.** Für `λ ≠ ±1` vertauscht `R` die verallgemeinerten Eigenräume zu `λ` und `λ^{−1}`; ihr Beitrag zur
Spur ist `0`.

Zusammen, mit (3.2):

`ord_{μ₀} D₊ − ord_{μ₀} D₋ = tr(R | V) = π · [ord_{μ₀} χ_r(μ) − ord_{μ₀} χ_r(−μ)]` für alle `μ₀ ∈ C`. (6.1)

Außerdem ist `ord_{μ₀} D_π = dim V^π ≥ dim ker(T−1)^π = ord_{μ₀} χ_r` für alle `μ₀`. Also teilt `χ_r` in `C[μ]`, und
damit in `Q[μ]`, das Polynom `D_π`. Sei `L = D_π/χ_r ∈ Q[μ]`. Weil `χ_r` primitiv ist (Lemma 2.1), ist `L ∈ Z[μ]`
(Gauß). Nach [I] ist `D_{−π}(μ) = ±D_π(−μ)`. Aus (6.1) folgt `ord_{μ₀} L(μ) = ord_{μ₀} D_π − ord_{μ₀} χ_r(μ)
= ord_{μ₀} D_{−π} − ord_{μ₀} χ_r(−μ) = ord_{μ₀} L(−μ)` für alle `μ₀`. Also `L(−μ) = c·L(μ)` mit einer Konstanten `c`.
Wegen `D(0) = ±1` ist `L(0) ≠ 0`, also `c = 1`. ∎

*Beweis von Folgerung A.* `L` ist gerade mit ganzen Koeffizienten, also `L(i) ∈ Z`. Nach [I] ist
`#AP = |D(i)| = |D₊(i)|·|D₋(i)|` und `|D_{−π}(i)| = |D_π(−i)| = |D_π(i)|` (reelle Koeffizienten). Also
`#AP = |D_π(i)|² = L(i)² |χ_r(i)|²`. Die Schranke: Nach Lemma 2.3 ist `m_a = χ_r · m'_a` für jeden maximalen Minor,
nach [I] gibt es `a` mit `m_a(i) ≠ 0`, und `|m_a(i)| ≤ 2^r` (Hadamard). `m'_a(i)` ist eine von null verschiedene
Gaußsche Zahl, also `|χ_r(i)| ≤ |m_a(i)| ≤ 2^r`. ∎

## 7. Beweis von Satz B

### 7.1 Eine Determinantenformel

Sei `h ≥ 2`, `μ ∈ C`, `μ ≠ 0`, und `P_μ(w) = μ + w^{h−1} + w^h + μ w^{2h−1}`. Es ist `P_μ(−1) = 0` und
`w^{2h−1}P_μ(1/w) = P_μ(w)`. **Voraussetzung (V):** die übrigen Nullstellen sind `w_1^{±1}, …, w_{h−1}^{±1}`, alle `2h − 2`
verschieden und von `±1` verschieden. Wähle `v_j` mit `v_j² = w_j`.

**Lemma 7.1.** Sei `h ≥ 2`. Unter (V) und für `r ≥ q + 1` ist

`|χ_r(μ)| = |μ|^k · |det[v_j^{r+2a} + π v_j^{−(r+2a)}]| / |det[v_j^{b_a} + π v_j^{−b_a}]|`

(Determinanten über `j, a = 1, …, h−1`), mit `b_a = 2a − 1` für `r` ungerade und `b_a = 2a` für `r` gerade. Der Nenner
ist nicht null.

*Beweis.* Für Folgen `u` auf `𝔓_∞ = r − 1 + 2Z` sei `(𝔅u)(m') = u(m'+1) + u(m'−1) + μ[u(m'+q) + u(m'−q)]`,
`m' ∈ r + 2Z`. Für `v ≠ 0` ist `𝔅(v^m) = v^{m'−q} P_μ(v²)`. Also sind

`U_j(m) = v_j^m + π v_j^{−m}` (`1 ≤ j ≤ h − 1`) und `U_0(m) = i^m`

Lösungen von `𝔅u = 0`. Sie sind `π`-symmetrisch (`u(−m) = π u(m)`): für `U_0` wegen `i^{−m} = (−1)^m i^m` und
`(−1)^m = (−1)^{r−1} = π` auf `𝔓_∞`.

*Elimination.* (Hier wird `h ≥ 2` benutzt: dann ist `m' + q ≠ m' + 1`, der Koeffizient von `Γ(m'+q)` ist genau `μ`.
Die Voraussetzung `r ≥ q + 1` sichert `k ≥ h`, dass die freien Stellen in `𝔓` liegen und dass `m' − q ≥ −(r−1)` für
alle Zeilen gilt. Numerisch gilt die Formel für alle `r ≥ 1`; gebraucht wird sie nur für große `r`.) Sei `m'_0 = 1` für `r` ungerade, `m'_0 = 2` für `r` gerade (die kleinste positive Stelle von `𝔔`). Die
Unbekannten von `F` sind `Γ(m)`, `m ∈ 𝔓`, `m ≥ 0`; die Gleichungen sind `m' = m'_0, m'_0 + 2, …, r`. Die *freien*
Unbekannten seien `Γ(m)` mit `m < m'_0 + q` (das sind `m = 0, 2, …, q−1` bzw. `1, 3, …, q`, je `h` Stück). Für
`m' ≤ r − 1 − q` enthält die Gleichung `m'` die Unbekannte `Γ(m'+q)` mit Koeffizient `μ`, und alle anderen Unbekannten
darin haben kleineren Index (nach Spiegelung in `m ≥ 0`). Diese `k₁ = k − h` Gleichungen bestimmen also bei gegebenen
freien Werten die übrigen Unbekannten eindeutig, dreieckig mit Diagonale `μ`. Die Lösung ist die Einschränkung der
eindeutigen `π`-symmetrischen Folge `u` auf `𝔓_∞` mit den gegebenen freien Werten und `𝔅u(m') = 0` für alle
`m' ≥ m'_0`. (Dann gilt `𝔅u = 0` überall: für `m' < 0` durch Spiegelung, für `m' = 0`, `r` gerade, wegen der
Antisymmetrie.) Der Raum `𝔏` der `π`-symmetrischen Lösungen von `𝔅u = 0` ist also `h`-dimensional, parametrisiert
durch die freien Werte.

In den letzten `h` Gleichungen `m' = r + 1 − q + 2(a − 1)`, `a = 1, …, h`, fehlen gegenüber `𝔅u(m') = 0` genau die
Terme jenseits von `r − 1`: `μ u(m' + q)` und, nur für `m' = r`, `u(r + 1)`. Mit `ω_a = u(r + 2a − 1)` ist der Wert der
Gleichung `a` auf `Γ = u|𝔓` also `−μ ω_a − [a = h]·ω_1`. Die Matrix `ω ↦ −(μ ω_a + [a = h] ω_1)_a` ist dreieckig mit
Determinante `(−μ)^h`.

Schreibt man `F` in den Koordinaten (freie Werte, Werte der ersten `k₁` Gleichungen) statt (freie Werte, übrige
Unbekannte), so ändert das die Determinante um den Faktor `±μ^{k₁}`, und `F` wird block-dreieckig mit dem Block
„freie Werte `↦` letzte `h` Gleichungen bei verschwindenden ersten Gleichungen“. Also

`det F = ± μ^{k₁} · μ^h · det 𝔊 = ± μ^k det 𝔊`, `𝔊 : 𝔏 → C^h`, `u ↦ (u(r+1), u(r+3), …, u(r+q))`,

wobei `det 𝔊` bezüglich der Koordinaten „freie Werte“ auf `𝔏` gemeint ist. Sind `U_0, …, U_{h−1}` linear unabhängig,
so ist

`det 𝔊 = det[U_j(r + 2a − 1)]_{0 ≤ j < h, 1 ≤ a ≤ h} / det[U_j(β_a)]_{0 ≤ j < h, 1 ≤ a ≤ h}`,

`β_a` die freien Stellen (`β_a = 2a − 2` bzw. `2a − 1`).

*Vereinfachung.* `U_j(m) + U_j(m+2) = (v_j + v_j^{−1})·(v_j^{m+1} + π v_j^{−(m+1)})` für `j ≥ 1` und
`U_0(m) + U_0(m+2) = 0`. Ersetzt man in beiden Determinanten die Spalte `a ≥ 2` durch die Summe der Spalten `a − 1` und
`a` (von rechts nach links), so wird die Zeile `j = 0` zu `(U_0(·), 0, …, 0)`, und Entwickeln gibt

`det[U_j(t + 2a − 2)]_{j,a} = U_0(t) · ∏_{j≥1}(v_j + v_j^{−1}) · det[v_j^{t+2a−1} + π v_j^{−(t+2a−1)}]_{1 ≤ j,a ≤ h−1}`.

Mit `t = r + 1` im Zähler und `t = β_1` im Nenner kürzen sich die Produkte, `|U_0| = 1`, und die Exponenten sind
`r + 2a` bzw. `β_1 + 2a − 1 = b_a`.

*Nenner.* Mit `z_j = w_j + w_j^{−1}` ist `v^{2a−1} + v^{−(2a−1)} = (v + v^{−1}) p_a(z)` und
`v^{2a} − v^{−2a} = (v² − v^{−2}) p̃_a(z)` mit normierten Polynomen `p_a, p̃_a` vom Grad `a − 1`. Also

`Δ⁺ := det[v_j^{2a−1} + v_j^{−(2a−1)}] = ∏_j (v_j + v_j^{−1}) · ∏_{i<j}(z_j − z_i)`,
`Δ⁻ := det[v_j^{2a} − v_j^{−2a}] = ∏_j (v_j² − v_j^{−2}) · ∏_{i<j}(z_j − z_i)`.

Unter (V) ist `w_j ≠ ±1` und `z_i ≠ z_j`, also `Δ^± ≠ 0`; damit sind auch `U_0, …, U_{h−1}` linear unabhängig. ∎

Aus den Formeln für `Δ^±`: `Δ⁻/Δ⁺ = ∏_j (v_j − v_j^{−1})`, also

`|Δ⁻/Δ⁺|² = ∏_j |w_j + w_j^{−1} − 2| = ∏_j |z_j − 2|`.

Es ist `P_μ(w) = μ(w + 1)∏_j (w² − z_j w + 1)`, also `P_μ(1) = 2μ ∏_j (2 − z_j) = 2 + 2μ` und

`|Δ⁻/Δ⁺|² = |1 + μ| / |μ|`. (7.1)

### 7.2 Die Nullstellen bei `μ = i`

**Lemma 7.2.** Für `μ = i` und jedes `h ≥ 2` gilt (V), und keine Nullstelle außer `−1` liegt auf dem Einheitskreis.

*Beweis.* Mit `w = e^{2iθ}`, `θ ∈ C`, ist `P_i(w) = 2 w^{q/2} f(θ)`, `f(θ) = i·cos(qθ) + cos θ`. Die Abbildung
`θ ↦ e^{2iθ}` ist lokal biholomorph, also entsprechen sich Nullstellen samt Vielfachheit.

*Einheitskreis.* Für reelles `θ` sind `cos θ` und `cos qθ` reell, also `f(θ) = 0` nur für `cos θ = 0`, das heißt
`w = −1`.

*Einfachheit.* Sei `f(θ) = f'(θ) = 0`: `cos θ = −i cos qθ`, `sin θ = −iq sin qθ`. Quadrieren und Addieren:
`1 = −cos² qθ − q² sin² qθ`, also `sin² qθ = −2/(q² − 1)`, `cos² qθ = (q² + 1)/(q² − 1)` und
`cos² θ = −(q² + 1)/(q² − 1) < 0`. Also `cos θ = iy` mit `y` reell, `y ≠ 0`. Dann ist `cos qθ = T_q(iy)` rein imaginär
(das Tschebyschow-Polynom `T_q` ist ungerade mit reellen Koeffizienten). Andererseits `cos qθ = i cos θ = −y`, reell und
nicht null. Widerspruch. Also sind alle Nullstellen von `P_i` einfach.

`P_i(1) = 2 + 2i ≠ 0`. Die Nullstellen außer `−1` zerfallen wegen der Palindrom-Symmetrie in Paare `w, 1/w` mit
`w ≠ 1/w`, und in jedem Paar hat genau ein Element Betrag `> 1`. ∎

### 7.3 Asymptotik

Sei `μ = i`, `w_j` die Nullstellen mit `|w_j| > 1`, `ρ = ∏_j |w_j|²`. Für `r ≥ q + 1` ist nach Lemma 7.1 (mit `|μ| = 1`)

`s = |χ_r(i)|² = |det[v_j^{r+2a}(1 + π v_j^{−2r−4a})]|² / |Δ^π|² = ρ^{r/2} · |det[w_j^a (1 + π w_j^{−r−2a})]|² / |Δ^π|²`.

Für `r → ∞` strebt `w_j^{−r−2a} → 0`, also die Determinante gegen `V = det[w_j^a] = ∏_j w_j · ∏_{i<j}(w_j − w_i) ≠ 0`.
Somit

`|χ_r(i)|² = ρ^{r/2} · |V|² / |Δ^{π_r}|² · (1 + o(1))`, `π_r = (−1)^{r+1}`.

Daraus `|χ_{r+2}(i)|²/|χ_r(i)|² → ρ` und

`|χ_r(i)|⁴ / (|χ_{r−1}(i)|² |χ_{r+1}(i)|²) → |Δ^{−π_r}|⁴ / |Δ^{π_r}|⁴`.

Nach (7.1) ist `|Δ⁻/Δ⁺|⁴ = (|1 + i|/|i|)² = 2`. Für `r` ungerade (`π_r = +1`) ist der Grenzwert also `2`, für `r`
gerade `1/2`. Mit `r = n + h − 1` folgt Satz B. ∎

## 8. Numerische Prüfung

Unabhängiges Gutachten mit eigenen Skripten: Ordner `review-exakt/` (Satz A exakt in 262 Fällen `q ≤ 15`; die lokalen
Aussagen Lemma 4.2, Lemma 5.1, (3.1), (6.1) in 96 Fällen über `Q` und 2040 Fällen über `F_p`; Lemma 7.1 und 7.2;
Satz B bis `q = 15`; `review-exakt/oeis_cmp.py` vergleicht `s` und `l` mit allen OEIS-Termen, darunter die 109 Terme
von `l`). Keine Abweichung.

Skripte in diesem Ordner:

- `qchi.py`: `|χ_r(i)|²` gegen OEIS A112835, A112838, A112841, A112844: alle 128 Terme stimmen (`q = 3`: `n ≤ 34`,
  `q = 5, 7`: `n ≤ 31`, `q = 9`: `n ≤ 32`).
- `qchi2.py`: `D_π = L·χ_r` als Polynome, `L` gerade, `|L(i)|` gleich A112834/37/40/43, für `q = 3` (`n ≤ 8`),
  `q = 5` (`n ≤ 11`), `q = 7` (`n ≤ 10`), `q = 9` (`n ≤ 9`); `#AP/s` Quadratzahl für `q = 5` bis `n = 36`.
- `qasym.py`: die Formel aus Lemma 7.1 bei `μ = i` gegen die exakte Determinante, `n ≤ 120`, relative Abweichung
  unter `10^{−58}`; Grenzwerte `ρ` und `2`, `1/2`.

Der Fall `q = 5, n = 7` zeigt, warum `χ` die richtige Größe ist: dort ist `χ = (μ−1)(μ+1)(μ³−μ²−4μ−1)`, der ggT der
maximalen Minoren ist `g = χ·(μ−1)`, und `ggT(D₊, D₋)` enthält `(μ−1)²(μ+1)²`. Die Zerlegung `G² S` aus [I] gibt dort
`l = 24`, `s = 25`; Satz A gibt `l = 12`, `s = 100` wie in Hanusas Tabelle.

## 9. Lean

Alles in diesem Text ist in Lean 4 formalisiert (`Mathebeweise/QPillow/`, ohne `sorry`, nur die Axiome `propext`,
`Classical.choice`, `Quot.sound`; Prüfdatei `pillow/audit/AxQ.lean`):

| Aussage | Lean |
|---|---|
| Satz A | `QPillow.exact_thm` |
| Folgerung A (mit `s ≤ 4^{⌈r/2⌉}`, schärfer als oben) | `QPillow.hanusa_exact`, `QPillow.sChi_le` |
| Lemma 2.1 | `QPillow.chi_eval_zero` |
| (3.1) und `dim ker(T−ε)^{επ} = ord χ(εμ)` | `QPillow.cyl_exists`, `QPillow.fmap_rot`, `QPillow.finrank_eig` |
| Lemma 3.1' | `QPillow.fullExt_sol`, `QPillow.fullExt_unique` |
| Lemma 4.1, 4.2 | `QPillow.c1_rot`, `QPillow.duality`, `QPillow.purity` |
| Lemma 5.1 | `QPillow.dim_formula` |
| (6.1) | `QPillow.order_formula` |
| Lemma 7.1 | `QPillow.det_formula` |
| Lemma 7.2 | `QPillow.roots_symP` |
| Satz B | `QPillow.hanusa_limit_even`, `QPillow.hanusa_limit_odd`, `QPillow.hanusa_growth` |
| Werte von `s` (Hanusas Tabellen, `q = 3, 5, 7, 9`, `n = 1..10`) | `QPillow.sChi_2_1` … `QPillow.sChi_5_10` |

Der Lean-Beweis von Satz A weicht an einer Stelle vom Text ab: statt des injektiven Moduls `N = O[x^{−1}]/O` benutzt er
die Ringe `A_k = C[μ]/(μ−μ₀)^k`, die über sich selbst injektiv sind. Lemma 4.1 gilt dort nur bis auf ein Element, das
von `χ(εμ)` annulliert wird (`c1_rot`, gültig über jedem kommutativen Ring); für `k ≥ ord D + ord χ(εμ)` ist jede
Kernfunktion punktweise durch `(μ−μ₀)^{ord χ(εμ)}` teilbar, und der Fehlerterm fällt weg. Der Eigenwert `−1` wird direkt
behandelt (`ε = −1`), die Spurformel durch Induktion über die Dimension bewiesen. In `hanusa_growth` wird nur die
Existenz eines Grenzwerts `ρ > 1` ausgesagt (im Beweis ist `ρ = ∏|w_j|²`).
