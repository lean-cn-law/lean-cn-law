import Lean
open Lean
def main : IO Unit := do
  for f in (← IO.FS.readFile "paths.txt").trimAscii.toString.splitOn "\n" do
    let c := Parser.mkInputContext (← IO.FS.readFile f) f
    let (h,_,msg) ← Parser.parseHeader c
    let is := Elab.headerToImports h
    IO.println (Json.compress (toJson (f,msg.hasErrors,is.map (fun x => x.module.toString))))
