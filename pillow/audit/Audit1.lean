import Mathebeweise
open Pillow

#print axioms Pillow.product_formula
#print axioms Pillow.propp
#print axioms Pillow.tong
#print axioms Pillow.mem_region_iff_rows
#print axioms Pillow.numTilings_one

#check @Pillow.product_formula
#check @Pillow.propp
#check @Pillow.tong
#print Pillow.region
#print Pillow.Domino.cells
#print Pillow.IsTiling
#print Pillow.tilings
#print Pillow.numTilings
#print Pillow.small
#print Pillow.Zpoly
#print Pillow.vcount
#print Pillow.SS
#print Pillow.Ssum
#print Pillow.Ssum'
#print Pillow.zeta
#print Pillow.triples

#eval (List.range 24).map small

def cellsList (n : ℕ) : List (ℤ × ℤ) := Id.run do
  let mut out := []
  for xi in List.range (6 * n + 20) do
    for yi in List.range (6 * n + 20) do
      let x : ℤ := (xi : ℤ) - (3 * n + 10)
      let y : ℤ := (yi : ℤ) - (3 * n + 10)
      if (x, y) ∈ region n then out := (x, y) :: out
  return out.reverse

#eval (List.range 11).map fun n => (n, (region n).card, (cellsList n).length)
#eval IO.println <| String.intercalate "\n" <| (List.range 11).map fun n =>
  s!"R {n} " ++ " ".intercalate ((cellsList n).map fun c => s!"{c.1},{c.2}")
#eval numTilings 1
#eval (tilings 1).card
