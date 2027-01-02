import CnLaw.Semantics.Constitution.Compatibility.StableDataRender
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.StableDataVocabulary
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.OfficeVocabulary
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«088-StateCouncilMeetings»
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Quantity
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
  termLimitedMembers : List OfficeMember
  termCeiling : Nat
  assistingMembers : List OfficeMember
  assistanceRecipient : Office
  executiveMeetingMembers : List OfficeMember
  presidingOffice : Office
  presidedMeetingMembers : List MeetingMember
  durationOrigin : CnLaw.LawSource.SourceText
  limitOrigin : CnLaw.LawSource.SourceText
  assistanceOrigin : CnLaw.LawSource.SourceText
  leadershipOrigin : CnLaw.LawSource.SourceText
  standingMeetingOrigin : CnLaw.LawSource.SourceText
  proceedingsOrigin : CnLaw.LawSource.SourceText
  deriving DecidableEq

open CnLaw.Syntax.Static CnLaw.Semantics.Constitution StateCouncilIdentity StateInstitution
open StateCouncilTerm StateCouncilMeetings
private def officeMembers {db : Registry Edition} {key : ProvisionId} {selected : Selected db key}
    (c : Cursor selected) : Option (List OfficeMember) := do
  let members ← c.nominalSelections.toOption
  members.mapM fun member => do
    let office ← Office.ofObjectId (← member.head.objectId.toOption)
    return ⟨member.head.spelling,office⟩

private def meetingOfIdentity : ObjectId → Option Meeting
  | id => match id.key with
    | "cn.constitution.art88.standingMeeting" => some .executive
    | "cn.constitution.art88.plenary" => some .plenary
    | _ => none

def atEdition? (edition : Edition) : Option Output := do
  let db ← ((CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?) [article62,article85,article86,article87,article88]).toOption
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
  let duration ← (db.atEdition (article87.key `duration) edition).toOption
  let limit ← (db.atEdition (article87.key `limit) edition).toOption
  let limitFrame := (← (query limit `limit.limitFrame).toOption).cursor
  let b ← limitFrame.memberBound.toOption
  guard (b.kind == .prohibition && b.limit.scale == .count)
  let termCeiling ← if b.op == .gt then some b.limit.amount
    else if b.op == .ge && b.limit.amount > 0 then some (b.limit.amount-1) else none
  let limitedSubject ← (← limitFrame.parent?).role .nsubj
  let termLimitedMembers ← officeMembers limitedSubject
  let limited ← b.participants.mapM Office.ofObjectId
  guard (termLimitedMembers.map (·.office) == limited)
  let leadership ← (db.atEdition (article88.key `leadership) edition).toOption
  let assistance ← (db.atEdition (article88.key `assistance) edition).toOption
  let activity ← (← (query assistance `assistance.assist).toOption).cursor.activity.toOption
  let duty ← activity.clausalAction.toOption
  guard (duty.kind == .duty)
  let assistanceRecipient ← Office.ofObjectId duty.participant
  let assistingMembers ← officeMembers activity.subject
  guard (assistingMembers.map (·.office) == (← duty.actors.mapM Office.ofObjectId))
  let standing ← (db.atEdition (article88.key `standingMeeting) edition).toOption
  let p ← (← (query standing `standingMeeting.compose).toOption).cursor.predication.toOption
  guard (p.modality == some .definition &&
    p.object.institutionalOwner.toOption == some (← cabinet.objectId.toOption))
  let executiveMeetingMembers ← officeMembers p.subject
  let proceedings ← (db.atEdition (article88.key `proceedings) edition).toOption
  let meetingFrame := fun name => do
    let f ← (← (query proceedings name).toOption).cursor.predication.toOption
    guard (f.modality == some .power)
    let [actor] := (← f.subject.participantIds.toOption) | none
    let office ← Office.ofObjectId actor
    let targets ← (← f.targets.toOption).mapM fun t => do
      guard (t.member.institutionalOwner.toOption == some (← cabinet.objectId.toOption))
      let member ← t.member.nominalHead.toOption
      return (⟨t.member.spelling,← meetingOfIdentity (← member.objectId.toOption)⟩ : MeetingMember)
    return (office,targets)
  let (presidingOffice,presidedMeetingMembers) ← meetingFrame `proceedings.convene
  let (chairOffice,chairMeetings) ← meetingFrame `proceedings.chair
  guard (chairOffice == presidingOffice && chairMeetings == presidedMeetingMembers &&
    !presidedMeetingMembers.isEmpty)
  return {
    offices, councilHead, ministryHead, commissionHead
    compositionOrigin := composition.record.site.source
    councilOrigin := council.record.site.source
    departmentOrigin := dept.record.site.source
    termLimitedMembers, termCeiling, assistingMembers, assistanceRecipient, executiveMeetingMembers,
    presidingOffice, presidedMeetingMembers
    durationOrigin := duration.record.site.source
    limitOrigin := limit.record.site.source
    assistanceOrigin := assistance.record.site.source
    leadershipOrigin := leadership.record.site.source
    standingMeetingOrigin := standing.record.site.source
    proceedingsOrigin := proceedings.record.site.source }

def selected? : Option Output := atEdition? .amended2018

private def renderOffice (value : Office) : String :=
  reprStr value

-- SourceText intentionally has no Repr instance. Render the actual typed
-- source fields using the existing constructors; the independent certificate
-- compares the entire original SourceText, not a display key or copied title.
open CnLaw.Semantics.Constitution.Compatibility.StableDataRender

/-- Emit only typed stable data. Its source equality is independently checked;
  this representation is a generated artifact, never an author model. -/
def render (value : Output) : String :=
  "import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.StableDataVocabulary\n" ++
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
  "def departmentOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.departmentOrigin ++ "\n" ++
  (let officeRow := fun (m : OfficeMember) => "{ spelling := " ++ reprStr m.spelling ++
      ", office := " ++ reprStr m.office ++ " }"
   let members := fun name rows => "abbrev " ++ name ++ " : List OfficeMember := [" ++
     String.intercalate ", " (rows.map officeRow) ++ "]\n"
   let meetingRow := fun (m : MeetingMember) => "{ spelling := " ++ reprStr m.spelling ++
      ", meeting := " ++ reprStr m.meeting ++ " }"
   members "termLimitedMembers" value.termLimitedMembers ++
   "abbrev termCeiling : Nat := " ++ toString value.termCeiling ++ "\n" ++
   members "assistingMembers" value.assistingMembers ++
   "abbrev assistanceRecipient : Office := " ++ reprStr value.assistanceRecipient ++ "\n" ++
   members "executiveMeetingMembers" value.executiveMeetingMembers ++
   "abbrev presidingOffice : Office := " ++ reprStr value.presidingOffice ++ "\n" ++
   "abbrev presidedMeetingMembers : List MeetingMember := [" ++
     String.intercalate ", " (value.presidedMeetingMembers.map meetingRow) ++ "]\n" ++
   "def durationOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.durationOrigin ++ "\n" ++
   "def limitOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.limitOrigin ++ "\n" ++
   "def assistanceOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.assistanceOrigin ++ "\n" ++
   "def leadershipOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.leadershipOrigin ++ "\n" ++
   "def standingMeetingOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.standingMeetingOrigin ++ "\n" ++
   "def proceedingsOrigin : CnLaw.LawSource.SourceText := " ++ renderSource value.proceedingsOrigin ++ "\n\n") ++
  "end CnLaw.Semantics.Constitution.StateCouncil.StableData\n"

end CnLaw.Semantics.Constitution.StateCouncil.StableDataSource
