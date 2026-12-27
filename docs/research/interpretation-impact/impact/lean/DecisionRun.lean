import Screen
open AgeRun AgeCert ImpactDispatch
open CnLaw.Semantics.CriminalApplicability

-- One line per row, endpoint and fixed co-gate. Columns encode four
-- combinations of target-certificate trust and old-answer reuse permission.
-- The old and fresh clients are invoked here ONLY as the comparison oracle.
#eval show IO Unit from do
  let mut count := 0
  for y in [11:17] do
    for (_,act) in acts do
      for (_,o) in outcomes do
        for e in [false,true] do
          for a in [false,true] do
            let f : AgeFacts := ⟨act,o,e,a⟩
            count := count + 1
            for (name,k) in [("19",Address.compensation),("38",Address.prevention)] do
              for g in [false,true] do
                let item : Item := ⟨(y,f),k,g⟩
                let m := mark item
                let z := old item
                let b := fresh item
                let mut actions := ""
                let mut answers := ""
                for t in [false,true] do
                  for p in [false,true] do
                    let ask := Screen.reopen t p m
                    actions := actions ++ bit ask
                    answers := answers ++ bit (if ask then b else z)
                IO.println (String.intercalate "\t"
                  [toString count,name,bit g,bit m,bit z,bit b,actions,answers])
