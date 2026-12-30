import Lean.Elab.Command

namespace CnLaw.Edition
open Lean Lean.Elab Lean.Elab.Command

/-- Printed edition spellings and their ordinals only. Legal commencement,
precision, pending dates and conflicts stay in the registered domain. -/
structure SourceAliases where
  instrument : String
  size : Nat
  spellings : Array (Name × Nat)
  prepared : Name

private def indexAliases (m : NameMap SourceAliases) (e : Name × SourceAliases) :=
  m.insert e.1 e.2

initialize sourceAliasIndex :
    SimplePersistentEnvExtension (Name × SourceAliases) (NameMap SourceAliases) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := indexAliases
    addImportedFn := mkStateFromImportedEntries indexAliases {} }

end CnLaw.Edition
