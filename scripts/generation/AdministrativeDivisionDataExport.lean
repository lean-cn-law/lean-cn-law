import CnLaw.Semantics.Constitution.Compatibility.AdministrativeDivisions.DataSource
open CnLaw.Semantics.Constitution.LocalOrgans.AdministrativeDivisionDataSource

/-- Generate from the actual selected native source, or check the complete
committed artifact byte-for-byte without changing it. -/
def main (args : List String) : IO UInt32 := do
  let some output := selected? | throw (IO.userError "selected source/export invalid")
  let generated := render output
  match args with
  | [destination] => IO.FS.writeFile destination generated
  | ["--check", destination] => do
    let existing ← IO.FS.readFile destination
    unless existing == generated do
      throw (IO.userError "stale stable data: regenerate from the actual selected source")
  | _ => throw (IO.userError "expected an output path, or --check PATH")
  return 0
