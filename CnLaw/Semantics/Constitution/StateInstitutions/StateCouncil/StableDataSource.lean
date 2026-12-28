import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.OfficeVocabulary
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases

/-! The stable compatibility payload is derived only from the actual
native source selected at the requested edition. The old time-free API is
pinned to the formerly authorized amended2018 source; no synthetic list,
legacy tuple, or positional paired association is a generation input. -/
namespace CnLaw.Semantics.Constitution.StateCouncil.StableDataSource

open CnLaw.Semantics.Constitution.StateCouncilOrganization
open CnLaw.Semantics.Constitution.Personnel
open CnLaw.Syntax CnLaw.Objects

structure Output where
  offices : List Office
  councilHead : Office
  ministryHead : Office
  commissionHead : Office
  compositionOrigin : CnLaw.LawSource.SourceText
  councilOrigin : CnLaw.LawSource.SourceText
  departmentOrigin : CnLaw.LawSource.SourceText
  deriving DecidableEq

private def sourceFor? (edition : CnLaw.Semantics.Constitution.Edition) (key : Lean.Name) :
    Option NativeSentenceSource := do
  let [source] := (article86.nativeSourcesAt edition).filter
    (fun source => (source.tree.fieldOccurrence? key).isSome) | none
  if source.hasSelectedProvision && source.tree.matchesReading source.reading &&
      source.reading.source.provision.registeredKey?.isSome then some source else none

def atEdition? (edition : CnLaw.Semantics.Constitution.Edition) : Option Output := do
  let some (compositionSource : NativeSentenceSource) := sourceFor? edition ``composition.compose | none
  let compositionFrame ← compositionSource.nativeFrameFor? ``composition.compose
  let oblique ← compositionFrame.argumentAt? .obl
  let [actual] := oblique.nominalStructure | none
  let head ← actual.headBinding
  guard (head.value == some composition.persons && (compositionFrame.argumentAt? .obj).isNone)
  let edges := actual.attachments.filter (fun edge => edge.role == .appos &&
    edge.governedSource == head.source)
  let offices ← edges.mapM fun edge => do
    guard edge.appositionScope.isSome
    let some (.bound binding) := edge.facet | none
    Office.ofObjectId (← binding.value)
  guard (!offices.isEmpty && decide offices.Nodup)
  let some (councilSource : NativeSentenceSource) := sourceFor? edition ``councilResponsibility.practice | none
  let [council] ← councilSource.pairedNominalMembers? ``councilResponsibility.practice .nsubj .obj .nmod | none
  guard (council.left.reference? == some (.object composition.cabinet))
  let councilHead ← Office.ofObjectId (← council.right.value)
  let some (departmentSource : NativeSentenceSource) := sourceFor? edition ``departmentResponsibility.practice | none
  let departments ← departmentSource.pairedNominalMembers? ``departmentResponsibility.practice .nsubj .obj .nmod
  let [ministry] := departments.filter (fun pair => pair.left.reference? == some departmentResponsibility.ministry) | none
  let [commission] := departments.filter (fun pair => pair.left.reference? == some departmentResponsibility.commission) | none
  guard (departments.length == 2)
  let ministryHead ← Office.ofObjectId (← ministry.right.value)
  let commissionHead ← Office.ofObjectId (← commission.right.value)
  guard (offices.contains councilHead && offices.contains ministryHead && offices.contains commissionHead)
  return { offices := offices
           councilHead := councilHead
           ministryHead := ministryHead
           commissionHead := commissionHead
           compositionOrigin := compositionSource.reading.source
           councilOrigin := councilSource.reading.source
           departmentOrigin := departmentSource.reading.source }

def selected? : Option Output := atEdition? .amended2018

private def renderOffice (value : Office) : String :=
  reprStr value

-- SourceText intentionally has no Repr instance. Render the actual typed
-- source fields using the existing constructors; the independent certificate
-- compares the entire original SourceText, not a display key or copied title.
private def renderLaw (value : CnLaw.LawSource.LawIdentity) : String :=
  match value with
  | .registered id => "(CnLaw.LawSource.LawIdentity.registered " ++ reprStr id ++ ")"
  | .pending key title => "(CnLaw.LawSource.LawIdentity.pending " ++
      reprStr key ++ " " ++ reprStr title ++ ")"

private def renderArticle (value : CnLaw.ArticleId) : String :=
  match value.extension with
  | .plain => "(CnLaw.ArticleId.ordinary " ++ toString value.base ++ ")"
  | .inserted suffix _ => "(CnLaw.ArticleId.inserted " ++ toString value.base ++
      " " ++ toString suffix ++ ")"
  | .dotted digits _ => "(CnLaw.ArticleId.dotted " ++ toString value.base ++
      " " ++ reprStr digits ++ ")"

private def renderSource (value : CnLaw.LawSource.SourceText) : String :=
  "{ provision := { law := " ++ renderLaw value.provision.law ++
    ", edition := " ++ reprStr value.provision.edition ++
    ", article := " ++ renderArticle value.provision.article ++
    ", paragraph := " ++ reprStr value.provision.paragraph ++
    " }, quotation := " ++ reprStr value.quotation ++ " }"


/-- Emit only typed stable data. Its source equality is independently checked;
  this representation is a generated artifact, never an author model. -/
def render (value : Output) : String :=
  "import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.OfficeVocabulary\n" ++
  "import CnLaw.Kernel.Source.LawSource\n\n" ++
  "/-! GENERATED: StableDataSource; do not edit. -/\n" ++
  "namespace CnLaw.Semantics.Constitution.StateCouncil.StableData\n\n" ++
  "open CnLaw.Semantics.Constitution.Personnel\n\n" ++
  "abbrev offices : List Office := [" ++ String.intercalate ", " (value.offices.map renderOffice) ++ "]\n" ++
  "def councilHead : Office := " ++ renderOffice value.councilHead ++ "\n" ++
  "def ministryHead : Office := " ++ renderOffice value.ministryHead ++ "\n" ++
  "def commissionHead : Office := " ++ renderOffice value.commissionHead ++ "\n\n" ++
  "def compositionOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.compositionOrigin ++ "\n" ++
  "def councilOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.councilOrigin ++ "\n" ++
  "def departmentOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.departmentOrigin ++ "\n\n" ++
  "end CnLaw.Semantics.Constitution.StateCouncil.StableData\n"

end CnLaw.Semantics.Constitution.StateCouncil.StableDataSource
