import Region

open Region

def showRegion (kind : String) (cells old good : Nat) : IO Unit := do
  for grant in [false,true] do
    let mut trace := ""
    for mask in [:2^cells] do
      trace := trace.push (if takeOld grant mask good then '1' else '0')
    IO.println s!"{kind}\t{cells}\t{old}\t{good}\t{bit grant}\t{trace}"

def main : IO Unit := do
  for a in [false,true] do
    showRegion "A" 4 (bit a) (ageRegion a)
    showRegion "F" 16 (bit a) (scalarRegion a)
  for a in [(false,false),(false,true),(true,false)] do
    showRegion "J" 16 (2*bit a.1 + bit a.2) (jointRegion a)
