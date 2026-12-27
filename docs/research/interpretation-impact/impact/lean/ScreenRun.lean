import Screen
open Screen
def label : Lane → String
  | .hold => "hold"
  | .value => "value_changed"
  | .path => "path_changed"
  | .source => "source_only"
  | .stable => "same_recheck_permission"
#eval show IO Unit from do
  for t in [false,true] do
    for v in [false,true] do
      for p in [false,true] do
        for s in [false,true] do
          let row : View := ⟨t,v,p,s⟩
          let x := String.join ([t,v,p,s].map AgeRun.bit)
          IO.println (x ++ "\t" ++ label (lane row) ++ "\t" ++ AgeRun.bit (candidate row true true true true))
