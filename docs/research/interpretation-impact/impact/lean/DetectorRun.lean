import Hearing
open AgeRun AgeCert ImpactDispatch
open CnLaw.Semantics.CriminalApplicability

-- This uses the Boolean certificate directly; neither answer function
-- (old or new) is needed in the detector. Input enumeration is common.
#eval show IO Unit from do
  let mut count := 0
  for y in [11:17] do
    for (_,act) in acts do
      for (_,o) in outcomes do
        for e in [false,true] do
          for a in [false,true] do
            let f : AgeFacts := ⟨act,o,e,a⟩
            let w : State := (y,f)
            let flags := [.years,.conduct,.harm,.egregious,.approval].map (slot w)
            let tests := [signal w,mark ⟨w,.compensation,true⟩,mark ⟨w,.prevention,true⟩,
              mark ⟨w,.compensation,false⟩,mark ⟨w,.prevention,false⟩]
            count := count + 1
            IO.println (String.intercalate "\t" [toString count,String.join (flags.map bit),
              String.join (tests.map bit)])
