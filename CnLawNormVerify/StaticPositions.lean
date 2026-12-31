import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.Changes
import CnLaw.Kernel.Metadata.Declarations

/-! Traverse each structural segment once per sentence. A printed position
is inventory data and must still be compared with an independent source. -/
namespace CnLawNormVerify.StaticPositions
open Lean CnLaw CnLaw.LawSource CnLaw.LegalModel CnLaw.Syntax.Static

structure Position (α : Type) where
  owner : Name
  key : String
  source : SourceText
  pieces : α

/- Printed positions are inventory, not independent witnesses. Coverage
can force all cuts here without affecting production point selection. -/
def collect {E α : Type}
    (read : Nat → Nat → Sentence Label Bindings → Prepared Label Bindings → Except Failure α)
    (article : Article E Label Bindings)
    (family : CnLaw.Edition.Family E) : Except Failure (Array (Position α)) := do
  letI := article.domain.equal
  unless article.instrument == family.instrument &&
      family.registered.map Prod.fst == article.domain.editions do throw .wrongSource
  -- Inventory is not authority, but it must not emit two active declarations
  -- for one logical owner. The same registration geometry rejects overlap;
  -- its pin and lazy plans are not forced by this validation.
  discard <| article.entries (fun _ _ => none)
  let mut rows := #[]
  for (sentence, slot) in article.sentences.zipIdx do
    let changes ← article.plan sentence
    let mut cache : Std.TreeMap Nat α := {}
    for ((edition, named), i) in family.registered.zipIdx do
      unless article.scope.contains i && sentence.scope.contains i do continue
      let [(_,number)] := sentence.numbers.filter (·.1.contains i) | throw .conflict
      let [(_,address)] := sentence.addresses.filter (·.1.contains i) | throw .conflict
      let (cut, tree) ← changes.segmentAt edition
      let pieces ← match cache[cut]? with
        | some pieces => pure pieces
        | none => read slot i sentence tree
      cache := cache.insert cut pieces
      let src := SourceText.inEdition named.reference number address.key tree.index.text
      rows := rows.push ⟨article.symbols ++ sentence.owner, (article.key sentence.owner).key, src, pieces⟩
  return rows

abbrev FamilyTable := Std.HashMap Expr (Array Name)

/-- Build the domain index once per scan, also for a filtered owner set. -/
def indexedFamilies (env : Environment) : MetaM FamilyTable := do
  let mut index : FamilyTable := {}
  for j in [:env.header.moduleNames.size] do
    for family in editionFamilyTag.ext.getModuleEntries env j do
      let ty := (← getConstInfo family).type
      unless ty.isAppOf ``CnLaw.Edition.Family do continue
      let some edition := ty.getAppArgs[0]? | continue
      index := index.insert edition ((index.getD edition #[]).push family)
  return index

end CnLawNormVerify.StaticPositions
