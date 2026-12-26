import ReportA06

open A06 S7.Finite
def joinNames (xs : Row) : String := String.intercalate "," xs
def tagged (xs : List Challenge) : String :=
  String.intercalate "," (xs.map fun c => c.state ++ "/" ++ String.intercalate "+" c.fault)
#eval [a05,a06].forM fun e => (choices menuNames).forM fun p => do
  IO.println (String.intercalate "|" ["CELL",e.id,joinNames p,toString (within p (ids e)),
    toString (check (challenges e) p),joinNames (answers e p),toString (fee e p)])
#eval history.zipIdx |>.forM fun ((h,t),k) => before.forM fun p => do
  let ok := within p (permitted h t)
  let full := pending Challenge.choices p target
  let sparse := pending Challenge.choices p (probes h t)
  IO.println (String.intercalate "|" ["STEP",toString k,joinNames p,toString (live h t),
    toString ok,toString (within p tight),toString (probes h t).length,
    tagged full,if ok then tagged sparse else "-",joinNames (answers a06 p),
    if ok then joinNames (resultFrom (probes h t) p) else "-",
    toString (guarded oldBank newBank (permitted h t) true p)])
