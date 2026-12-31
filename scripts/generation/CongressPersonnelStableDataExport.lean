import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Source
open CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel

def main (args : List String) : IO UInt32 := do
  let some selection := selectionAt? .amended2018 | throw (IO.userError "selected personnel source invalid")
  let some removal := removalAt? .amended2018 | throw (IO.userError "selected removal source invalid")
  let generated := render selection removal
  match args with
  | [destination] => IO.FS.writeFile destination generated
  | ["--emit", destination, manifest] => do
    IO.FS.writeFile destination generated
    IO.FS.writeFile manifest (toString selection.addresses.length ++ "\n" ++ toString removal.addresses.length ++ "\n")
  | ["--check", destination] =>
    let existing ← IO.FS.readFile destination
    unless existing == generated do throw (IO.userError "stale personnel data")
  | _ => throw (IO.userError "expected output path, --emit DATA MANIFEST, or --check PATH")
  return 0
