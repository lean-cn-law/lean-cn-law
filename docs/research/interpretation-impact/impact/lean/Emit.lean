import CnLaw.Impact.C19Direct
import CnLaw.Impact.C38Direct

open CnLaw.Semantics.CriminalApplicability ImpactAge
namespace AgeRun
def acts : List (String × Conduct) :=
 [("intentionalHomicide",.intentionalHomicide),("intentionalInjury",.intentionalInjury),
  ("rape",.rape),("robbery",.robbery),("drugTrafficking",.drugTrafficking),
  ("arson",.arson),("explosion",.explosion),("dangerousSubstances",.dangerousSubstances),
  ("other",.other)]
def outcomes : List (String × Harm) :=
 [("death",.death),("serious00",.seriousInjury false false),
  ("serious01",.seriousInjury false true),("serious10",.seriousInjury true false),
  ("serious11",.seriousInjury true true),("other",.other)]
def bit (b : Bool) : String := if b then "1" else "0"
end AgeRun
open AgeRun

def main : IO Unit := do
  let ext ← IO.FS.readFile "external.txt"
  let bits := ext.trimAscii.toString.toList.toArray
  let mut count := 0
  for y in [11:17] do
    for (c,act) in acts do
      for (h,o) in outcomes do
        for e in [false,true] do
          for a in [false,true] do
            let f : AgeFacts := ⟨act,o,e,a⟩
            let age := current y f
            let v := bits[count]! == '1'
            let stale := before y f
            count := count + 1
            IO.println (String.intercalate "\t" [toString count,toString y,c,h,bit e,bit a,
              bit age,bit (direct19 y f true),bit (direct38 y f true),bit (via19 true v),
              bit (via38 y true v),bit (via19 true stale),bit (via38 y true stale),
              bit (direct19 y f false),bit (direct38 y f false)])
  if count != bits.size then throw (IO.userError "external input size mismatch")
