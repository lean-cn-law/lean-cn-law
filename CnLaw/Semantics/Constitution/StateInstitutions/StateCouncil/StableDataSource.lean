import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.OfficeVocabulary
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.Constitution
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Threshold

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

open CnLaw.Syntax.Static CnLaw.Semantics.Constitution StateCouncilIdentity StateInstitution

def atEdition? (edition : Edition) : Option Output := do
  let db ← ((CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?) [article62,article85,article86]).toOption
  let composition ← (db.atEdition (article86.key `composition) edition).toOption
  let head := (← (query composition `composition.persons).toOption).cursor
  let app ← head.apposition.toOption
  let action := (← (query composition `composition.compose).toOption).cursor
  let parts ← app.governor.children
  guard (action.parent?.map (·.id) == some app.governor.id && app.reading == .specifies &&
    app.host.node.row.grammar.dependency == some .obl &&
    !parts.any (·.node.row.grammar.dependency == some .obj))
  let group ← app.supplement.coordination
  let offices ← group.members.mapM fun m => do
    Office.ofObjectId (← (← m.nominalHead.toOption).objectId.toOption)
  guard (!offices.isEmpty && decide offices.Nodup)
  let council ← (db.atEdition (article86.key `councilResponsibility) edition).toOption
  let frame ← (← (query council `councilResponsibility.practice).toOption).cursor.predication.toOption
  let cabinet := (← (query composition `composition.cabinet).toOption).cursor
  guard ((← frame.subject.objectId.toOption) == (← cabinet.objectId.toOption))
  let some boss ← (frame.object.nominalModifier .nmod).toOption | none
  let councilHead ← Office.ofObjectId (← boss.objectId.toOption)
  let dept ← (db.atEdition (article86.key `departmentResponsibility) edition).toOption
  let p ← (← (query dept `departmentResponsibility.practice).toOption).cursor.predication.toOption
  let some roles ← (p.object.nominalModifier .nmod).toOption | none
  let pairs ← (p.subject.pairedMembers roles).toOption
  guard (pairs.length == 2)
  let lookup : Lean.Name → Lean.Name → Option Office := fun name owner => do
    let noun := (← (query dept name).toOption).cursor
    let declared := (← (query composition owner).toOption).cursor
    let some (.category system kind) := (← declared.bound.toOption).referent | none
    guard ((← noun.bound.toOption).referent == some (.category system kind))
    let [(_,office)] := pairs.filter (fun (n,_) => n.nominalHead.toOption.map (·.id) == some noun.id) | none
    Office.ofObjectId (← (← office.nominalHead.toOption).objectId.toOption)
  let ministryHead ← lookup `departmentResponsibility.ministry `composition.ministryOwner
  let commissionHead ← lookup `departmentResponsibility.commission `composition.commissionOwner
  guard (offices.contains councilHead && offices.contains ministryHead && offices.contains commissionHead)
  return ⟨offices,councilHead,ministryHead,commissionHead,composition.record.site.source,
    council.record.site.source,dept.record.site.source⟩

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
