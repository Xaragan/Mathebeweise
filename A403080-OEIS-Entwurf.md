# Entwurf: Hinweis an OEIS zu A403080

Stand: 10.12.2026. Noch nichts davon ist abgeschickt.

## Wichtig vorab

- Laut unserer Recherche (Sekundärquelle, von mir nicht am Original geprüft) nimmt OEIS keine KI-generierten Einreichungen an. Lies vor dem Einreichen die aktuelle Regel im OEIS-Wiki nach und formuliere den Text in deinen eigenen Worten. Die Texte unten sind eine inhaltliche Vorlage, kein fertiger Beitrag.
- Die KI-Hilfe gehört offen in den Text.
- `<REPO-URL>` ersetzt du durch die Adresse des öffentlichen Repositorys, sobald es eines gibt.

## Weg A: den Autor anschreiben (empfohlen)

Dawid Ryłko hat die Folge eingetragen und nennt auf seiner Projektseite einen schriftlichen Beweis als nächsten Schritt. Er kann den Eintrag selbst ändern und die Aussage am besten gegenprüfen.

Inhalt der Nachricht (auf Englisch, in eigenen Worten):

1. Wer du bist und dass du die Vermutung in A403080 gesehen hast.
2. Dass es jetzt einen Beweis für alle n gibt, formalisiert in Lean 4 mit Mathlib, mit Link zum Repository.
3. Die Beweisidee in drei Sätzen (siehe unten).
4. Offen sagen: Der Beweis wurde mit einem KI-System (Claude) gefunden und formalisiert; Lean hat ihn geprüft; die Übereinstimmung der Lean-Aussage mit seiner Definition von T(n,k) hat noch kein Dritter kontrolliert.
5. Die Bitte, die Definitionen in `Defs.lean` (rund 80 Zeilen) gegen seine Definition zu lesen und, wenn er einverstanden ist, die Zeile im Eintrag von "Conjecture" auf bewiesen zu ändern.

## Weg B: selbst einen Kommentar vorschlagen

Dafür brauchst du ein OEIS-Konto. Der Vorschlag wird von Editoren geprüft.

Inhaltliche Vorlage für die FORMULA-Zeile:

> T(n,n*(n-1)) = n!^2 for even n and (n-1)!*(n+1)! for odd n. Proved for all n; formalized in Lean 4, see link. - [Name], [Datum]

Inhaltliche Vorlage für einen LINKS-Eintrag:

> [Name], Lean 4 proof of the formula for T(n,n*(n-1)), `<REPO-URL>`

## Beweisidee in drei Sätzen (für beide Wege)

- Jede Diagonallinie j − i = d mit ungerader Zellenzahl enthält bei 2n(n−1) Diagonalkanten genau eine Zelle, die über eine Gitterkante gepaart ist.
- Gerade Linien müssen eine gerade Anzahl solcher Zellen aufnehmen; von den Eckzellen aus ist dadurch erzwungen, dass die ungeraden Linien unabhängige Bänder aus je drei Linien bilden, bei ungeradem n mit einem zusätzlichen Band um die Hauptdiagonale.
- Ein Band, dessen Mittellinie 2h Zellen hat, lässt genau h(h+1) Konfigurationen zu; das Produkt über h = 1, 3, 5, … ergibt n!² bzw. (n−1)!·(n+1)!.

## Was vor dem Abschicken noch fehlt

- Ein öffentliches Repository (zum Beispiel auf GitHub). Bisher liegt alles nur lokal.
- Eine Lizenz für das Repository, falls andere den Code weiterverwenden dürfen sollen (bei Lean-Projekten üblich: Apache-2.0).
- Deine Entscheidung, unter welchem Namen du auftrittst.
