import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.Constitution
import CnLaw.Kernel.Syntax.Tree.Audit
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Kernel.Syntax.Tree.Threshold

import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Vocabulary
import CnLaw.Semantics.Constitution.Compatibility.StableDataRender

/-! Ordinary native point queries use the actual selected tree. The
compatibility exporter asks for just one current edition, and the same
point operation is used by the independent proof certificates. -/
namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects GeneralPrinciple StateInstitution
open CnLaw.LawSource (ArticlePosition SourceText)

/-- A transient selected roster view. The read closure captures actual source
members in printed order, not precomputed legal values; one direct array
lookup selects each point. Addresses come from the same members. -/
structure RosterPlan where
  private mk ::
  source : SourceText
  addresses : List ArticlePosition
  read : Nat → Option (List Personnel.Power)

/-- The same list of actual points is used by the native export and by the
abstract kernel composition proof. No missing row is silently dropped. -/
def RosterPlan.keys (plan : RosterPlan) : List Nat := List.range plan.addresses.length

def RosterPlan.rows (plan : RosterPlan) : Option (List (List Personnel.Power)) :=
  plan.keys.mapM plan.read

def RosterPlan.atAddress (plan : RosterPlan) (address : ArticlePosition) :
    Option (List Personnel.Power) := do
  let [index] := (plan.addresses.zipIdx.filter (fun row => row.1 == address)).map Prod.snd | none
  plan.read index

private def roles {db : Registry Edition} {key} {s : Selected db key} {α : Type}
    (roots : List (Cursor s)) (decode : ObjectId → Option α) : Option (List α) := do
  let mut result := []
  for root in roots do
    for i in [root.node.start:root.id+1] do
      let word ← Cursor.at? s i
      unless word.node.children.isEmpty do continue
      if let some role := word.identity.bind decode then result := role :: result
  return result.reverse

@[legal_auxiliary "Reuse the actual selected item for legacy personnel vocabulary"]
def selectionForItem {db : Registry Edition} {key} {s : Selected db key}
    (item : PowerItem s) : Option (List Personnel.Power) := do
  let actor ← (← item.subject).objectId.toOption
  let exercises ← (item.exercisesMatching Personnel.Action.ofObjectId).toOption
  let mut routes := []
  for (action,clause) in exercises do
    let nominees ← roles (clause.conditions ++ clause.qualifications) Personnel.Nominator.ofObjectId
    let nominee ← match action, nominees with
      | .elect, [] => some none
      | .decideNominee, [n] => some (some n)
      | _, _ => none
    let offices ← roles clause.arguments Personnel.Office.ofObjectId
    guard (!offices.isEmpty)
    for office in offices do routes := (⟨actor,action,office,nominee⟩ : Personnel.Power) :: routes
  return routes.reverse

/-- Select once, then capture the checked source roster. Each point reads
only one actual member; the members that are not personnel return an exact
empty row rather than disappearing from the complete source certificate. -/
def selectionPlanAt? (e : Edition) : Option RosterPlan := do
  let db ← (CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive
    CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?
    [article1, article2, article62, CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble]).toOption
  let s ← (db.atEdition (article62.key `powers) e).toOption
  let list := (← (query s `powers.items).toOption).cursor
  let powers ← list.governedPowers.toOption
  let addresses ← powers.mapM fun power => power.item.node.row.grammar.address
  guard addresses.Nodup
  let indexed := powers.toArray
  return ⟨s.record.site.source,addresses,fun i => indexed[i]?.bind selectionForItem⟩

structure RosterHeader where
  source : SourceText
  addresses : List ArticlePosition
  deriving DecidableEq

def RosterPlan.header (p : RosterPlan) : RosterHeader := ⟨p.source,p.addresses⟩
def Selection.header (s : Selection) : RosterHeader := ⟨s.source,s.addresses⟩
def RosterPlan.selection (p : RosterPlan) : Option Selection := do
  let rows ← p.rows
  return ⟨p.source,p.addresses,rows⟩

def selectionAt? (e : Edition) : Option Selection :=
  (selectionPlanAt? e).bind RosterPlan.selection

theorem RosterPlan.keys_of_header (p : Option RosterPlan) (header : RosterHeader)
    (h : p.map RosterPlan.header = some header) :
    p.map RosterPlan.keys = some (List.range header.addresses.length) := by
  cases p with
  | none => cases h
  | some plan =>
    have same : plan.header = header := Option.some.inj h
    have addresses : plan.addresses = header.addresses := congrArg RosterHeader.addresses same
    simp [RosterPlan.keys,addresses]

/-- The exact source header and independently composed row result suffice.
This proof is abstract in the actual selected plan and does not unfold it. -/
theorem selection_from_parts (p : Option RosterPlan) (expected : Selection)
    (headers : p.map RosterPlan.header = some expected.header)
    (rows : p.bind RosterPlan.rows = some expected.rows) :
    p.bind RosterPlan.selection = some expected := by
  cases p with
  | none => cases headers
  | some plan =>
    have same : plan.header = expected.header := Option.some.inj headers
    have hs : plan.source = expected.source := congrArg RosterHeader.source same
    have ha : plan.addresses = expected.addresses := congrArg RosterHeader.addresses same
    have hr : plan.rows = some expected.rows := rows
    cases expected
    simp [RosterPlan.selection,hr,hs,ha]

/-- Exact governing modal source and selected office-holder group. Its
index is keyed by the real member node, never a copied office roster. -/
private structure RemovalFrame {db : Registry Edition} {key} (s : Selected db key) where
  actor : ObjectId
  mode : NKind
  action : Personnel.Action
  list : Cursor s
  groups : Std.TreeMap Nat (List (CnLaw.Syntax.Static.Office s))

private def removalFrame {db : Registry Edition} {key} (s : Selected db key) :
    Option (RemovalFrame s) := do
  guard (key == article63.key `removals)
  let actor ← (← (query s `removals.congress).toOption).cursor.objectId.toOption
  let mode ← (← (query s `removals.authorityMode).toOption).cursor.modality
  let action ← Personnel.Action.ofObjectId (← (← (query s `removals.removeAction).toOption).cursor.identity)
  guard (mode == .power && action == .remove)
  let operation := (← (query s `removals.holders).toOption).cursor
  let list := (← (query s `removals.offices).toOption).cursor
  let members ← (operation.exactOfficeHolders list).toOption
  let mut groups : Std.TreeMap Nat (List (CnLaw.Syntax.Static.Office s)) := {}
  for member in members do
    let old := (groups.get? member.item.id).getD []
    groups := groups.insert member.item.id (member :: old)
  return ⟨actor,mode,action,list,groups⟩

private def RemovalFrame.itemPowers {db : Registry Edition} {key} {s : Selected db key}
    (frame : RemovalFrame s) (item : Cursor s) : Option (List Personnel.Power) := do
  guard (item.parent?.any (·.id == frame.list.id))
  let reversed ← frame.groups.get? item.id
  guard (!reversed.isEmpty)
  reversed.reverse.mapM fun member => do
    let office ← Personnel.Office.ofObjectId (← member.member.identity)
    guard (member.owner.identity == some (Personnel.officeBody office))
    return (⟨frame.actor,frame.action,office,none⟩ : Personnel.Power)

@[legal_auxiliary "Use the governing selected source and exact office-owner scope"]
def removalForItem {db : Registry Edition} {key} {s : Selected db key}
    (item : Cursor s) : Option (List Personnel.Power) := do
  let frame ← removalFrame s
  frame.itemPowers item

structure RemovalPlan where
  private mk ::
  actor : ObjectId
  mode : NKind
  action : Personnel.Action
  roster : RosterPlan

/-- One actual selected removal roster. The office-owner index is built
once for this selection; all point readers share it. -/
def removalPlanAt? (e : Edition) : Option RemovalPlan := do
  let db ← (CnLaw.Syntax.Static.Corpus.registryFor CnLaw.Generated.Corpus.Constitution.archive
    CnLaw.Semantics.Constitution.articlePreparedWindows.referenceFor?
    [article1, article2, article62, article63, CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble]).toOption
  let s ← (db.atEdition (article63.key `removals) e).toOption
  let frame ← removalFrame s
  let items ← frame.list.children
  let addresses ← items.mapM fun item => item.node.row.grammar.address
  guard addresses.Nodup
  let indexed := items.toArray
  let roster : RosterPlan := ⟨s.record.site.source,addresses,fun i => indexed[i]?.bind frame.itemPowers⟩
  return ⟨frame.actor,frame.mode,frame.action,roster⟩

def removalRosterAt? (e : Edition) : Option RosterPlan :=
  (removalPlanAt? e).map RemovalPlan.roster

structure RemovalHeader where
  roster : RosterHeader
  actor : ObjectId
  mode : NKind
  action : Personnel.Action
  deriving DecidableEq

def RemovalPlan.header (p : RemovalPlan) : RemovalHeader :=
  ⟨p.roster.header,p.actor,p.mode,p.action⟩
def RemovalSelection.header (s : RemovalSelection) : RemovalHeader :=
  ⟨⟨s.source,s.addresses⟩,s.actor,s.mode,s.action⟩
def RemovalPlan.selection (p : RemovalPlan) : Option RemovalSelection := do
  let rows ← p.roster.rows
  return ⟨p.roster.source,p.actor,p.mode,p.action,p.roster.addresses,rows⟩

def removalAt? (e : Edition) : Option RemovalSelection :=
  (removalPlanAt? e).bind RemovalPlan.selection

theorem removal_roster_header (p : Option RemovalPlan) (expected : RemovalSelection)
    (h : p.map RemovalPlan.header = some expected.header) :
    (p.map RemovalPlan.roster).map RosterPlan.header = some expected.header.roster := by
  cases p with
  | none => cases h
  | some plan => exact congrArg (fun header : RemovalHeader => some header.roster) (Option.some.inj h)

/-- Preserve the actual removal header as well as every exact office row.
The composition proof is abstract in the selected plan. -/
theorem removal_from_parts (p : Option RemovalPlan) (expected : RemovalSelection)
    (headers : p.map RemovalPlan.header = some expected.header)
    (rows : (p.map RemovalPlan.roster).bind RosterPlan.rows = some expected.rows) :
    p.bind RemovalPlan.selection = some expected := by
  cases p with
  | none => cases headers
  | some plan =>
    have same : plan.header = expected.header := Option.some.inj headers
    have hs : plan.roster.source = expected.source := congrArg (fun h : RemovalHeader => h.roster.source) same
    have ha : plan.roster.addresses = expected.addresses := congrArg (fun h : RemovalHeader => h.roster.addresses) same
    have actor : plan.actor = expected.actor := congrArg RemovalHeader.actor same
    have mode : plan.mode = expected.mode := congrArg RemovalHeader.mode same
    have action : plan.action = expected.action := congrArg RemovalHeader.action same
    have hr : plan.roster.rows = some expected.rows := rows
    cases expected
    simp [RemovalPlan.selection,hr,hs,ha,actor,mode,action]

open CnLaw.Semantics.Constitution.Compatibility.StableDataRender

private def renderPower (power : Personnel.Power) : String :=
  let nomination := match power.nomination with
    | none => "none"
    | some value => "some (" ++ reprStr value ++ ")"
  "{ actor := ⟨" ++ reprStr power.actor.key ++ "⟩, action := " ++ reprStr power.action ++
    ", office := " ++ reprStr power.office ++ ", nomination := " ++ nomination ++ " }"

private def renderRows (rows : List (List Personnel.Power)) : String :=
  "[" ++ String.intercalate ",\n  " (rows.map fun group =>
    "[" ++ String.intercalate ", " (group.map renderPower) ++ "]") ++ "]"

private def renderAddresses (addresses : List ArticlePosition) : String :=
  "[" ++ String.intercalate ", " (addresses.map reprStr) ++ "]"

/-- The actual exported data retains every address, including the explicit
empty non-personnel rows. The deprecated total interface filters only on
consumption; no edition other than the requested one is materialized. -/
def render (selection : Selection) (removal : RemovalSelection) : String :=
  "import CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Vocabulary\n\n" ++
  "/-! GENERATED by the actual selected CongressPersonnel source; do not edit. -/\n" ++
  "namespace CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Data\n\n" ++
  "def selection : Selection := { source := " ++ renderSource selection.source ++
  ", addresses := " ++ renderAddresses selection.addresses ++
  ", rows := " ++ renderRows selection.rows ++ " }\n\n" ++
  "def removal : RemovalSelection := { source := " ++ renderSource removal.source ++
  ", actor := ⟨" ++ reprStr removal.actor.key ++ "⟩, mode := " ++ reprStr removal.mode ++
  ", action := " ++ reprStr removal.action ++ ", addresses := " ++ renderAddresses removal.addresses ++
  ", rows := " ++ renderRows removal.rows ++ " }\n\n" ++
  "end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel.Data\n"

end CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel
