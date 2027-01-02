import CnLaw.Kernel.Syntax.Tree.Locations

/-! Authority is an application of ordinary source-list geometry and its
governing modal header. Textual numbering neither creates a power nor
changes the effect of an unnumbered member. -/
namespace CnLaw.Syntax.Static
open CnLaw.Organization
variable {E : Type} {db : Registry E} {key : ProvisionId} {s : Selected db key}

structure PowerItem (s : Selected db key) where
  private mk ::
  list : Cursor s
  item : Cursor s
  modality : Cursor s
  subject : Option (Cursor s)

-- The same governing header belongs to each actual numbered member.
private def Cursor.powerHeader (list : Cursor s) :
    Except Failure (Cursor s × Option (Cursor s)) := do
  let some pred := list.parent? | throw .wrongSource
  let some clause := pred.parent? | throw .wrongSource
  unless clause.node.row.grammar.category == .S &&
      pred.node.row.grammar.category == .lex .VERB do throw .wrongSource
  let some siblings := pred.children | throw .invalidTree
  let headers := siblings.filter fun child =>
    child.id < list.node.start && child.node.row.grammar.category == .lex .NOUN &&
    child.modality == some .power
  let [header] := headers | throw (if headers.isEmpty then .missingEvidence else .conflict)
  let some modality := header.head | throw .missingEvidence
  let some parts := clause.children | throw .invalidTree
  let subjects := parts.filter (·.node.row.grammar.dependency == some .nsubj)
  if subjects.length > 1 then throw .conflict
  return (modality,subjects.head?)

/-- The governed source supplies one subject for every actual member.
This proof-only invariant is erased; no second tree or identity roster is stored. -/
structure PowerRoster (s : Selected db key) where
  private mk ::
  subject : Option (Cursor s)
  items : List (PowerItem s)
  subject_exact : ∀ item ∈ items, item.subject = subject

/-- Resolve the shared subject once and retain the same indexed member reader.
A missing subject does not create an empty successful result, even at a
non-action member. Out-of-range reads also remain absent. -/
def PowerRoster.readWithSubject {α β : Type} (roster : PowerRoster s)
    (readSubject : Option (Cursor s) → Option α)
    (readItem : α → PowerItem s → Option β) : Nat → Option β :=
  let subject := readSubject roster.subject
  let indexed := roster.items.toArray
  fun i => indexed[i]?.bind fun item => subject.bind fun actor => readItem actor item

/-- Exact equivalence to independently applying the same source reader at
each item. This includes arbitrary decoder failures and out-of-range reads. -/
theorem PowerRoster.readWithSubject_eq {α β : Type} (roster : PowerRoster s)
    (readSubject : Option (Cursor s) → Option α)
    (readItem : α → PowerItem s → Option β) (i : Nat) :
    roster.readWithSubject readSubject readItem i =
      roster.items.toArray[i]?.bind (fun item =>
        (readSubject item.subject).bind (fun actor => readItem actor item)) := by
  change roster.items.toArray[i]?.bind (fun item =>
      (readSubject roster.subject).bind (fun actor => readItem actor item)) = _
  cases h : roster.items.toArray[i]? with
  | none => rfl
  | some item =>
    have member : item ∈ roster.items := List.mem_toArray.mp (Array.mem_of_getElem? h)
    change (readSubject roster.subject).bind (fun actor => readItem actor item) =
      (readSubject item.subject).bind (fun actor => readItem actor item)
    rw [roster.subject_exact item member]

-- A structural Group carries no authority. Apply only the actual governing
-- power header; a shared modifier must not silently disappear from an
-- exercise. Unresolved shared binding fails closed here.
private def Cursor.bindPowerGroup (list : Cursor s) (group : Group s) :
    Except Failure (PowerRoster s) := do
  unless group.modifiers.isEmpty do throw .missingEvidence
  if group.members.isEmpty then
    return ⟨none,[],by simp⟩
  let (modality,subject) ← list.powerHeader
  let itemFor (item : Cursor s) : PowerItem s := ⟨list,item,modality,subject⟩
  return ⟨subject,group.members.map itemFor,by
    intro item member
    obtain ⟨node,_,rfl⟩ := List.mem_map.mp member
    rfl⟩

/-- Read actual governed members and their common source subject. -/
def Cursor.governedPowerRoster (list : Cursor s) : Except Failure (PowerRoster s) := do
  list.bindPowerGroup (← list.enumerationGroup)

/-- Compose the ordinary checked group with its actual governing header.
Every premise is a read of this selection: direct parent, modal sibling
uniqueness, clause type and unique subject. A matching subject somewhere
else in the sentence is insufficient, and actual source addresses still
come from the ordinary enumeration group. -/
theorem Cursor.governedPowerRoster_fromGeometry
    (list pred clause header modality actor : Cursor s)
    (group : Group s) (siblings parts : List (Cursor s))
    (groupExact : list.enumerationGroup = .ok group)
    (noModifiers : group.modifiers.isEmpty = true)
    (nonempty : group.members.isEmpty = false)
    (listParent : list.parent? = some pred)
    (predParent : pred.parent? = some clause)
    (clauseCat : clause.node.row.grammar.category = .S)
    (predCat : pred.node.row.grammar.category = .lex .VERB)
    (siblingsExact : pred.children = some siblings)
    (headers : siblings.filter (fun child => child.id < list.node.start &&
      child.node.row.grammar.category == .lex .NOUN &&
      child.modality == some .power) = [header])
    (headExact : header.head = some modality)
    (partsExact : clause.children = some parts)
    (subjects : parts.filter (·.node.row.grammar.dependency == some .nsubj) = [actor]) :
    ∃ roster : PowerRoster s, list.governedPowerRoster = .ok roster ∧
      roster.subject = some actor ∧ roster.items.map (·.item) = group.members := by
  have headerExact : list.powerHeader = .ok (modality,some actor) := by
    simp [Cursor.powerHeader,listParent,predParent,clauseCat,predCat,siblingsExact,
      headers,headExact,partsExact,subjects,bind,Except.bind] <;> rfl
  let itemFor (member : Cursor s) : PowerItem s := ⟨list,member,modality,some actor⟩
  let roster : PowerRoster s := ⟨some actor,group.members.map itemFor,by
    intro item member
    obtain ⟨node,_,rfl⟩ := List.mem_map.mp member
    rfl⟩
  refine ⟨roster,?_,rfl,?_⟩
  · simp [Cursor.governedPowerRoster,groupExact,Cursor.bindPowerGroup,noModifiers,
      nonempty,headerExact,roster,itemFor,bind,Except.bind] <;> rfl
  · simp only [roster,itemFor,List.map_map]
    change group.members.map (@_root_.id (Cursor s)) = group.members
    exact List.map_id _

/-- Read actual governed members independently of textual numbering, using
the same checked roster as shared-subject readers. -/
def Cursor.governedPowers (list : Cursor s) : Except Failure (List (PowerItem s)) :=
  list.governedPowerRoster.map PowerRoster.items

/-- A positional legacy authority query selects one member of the very same
checked Group, and uses the same header/role binding as the ordinary roster. -/
def Cursor.powerItem (list : Cursor s) (address : LawSource.ArticlePosition) :
    Except Failure (PowerItem s) := do
  let (group,item) ← list.numberedMemberGroup address
  let roster ← list.bindPowerGroup group
  let [selected] := roster.items.filter (·.item.id == item.id) | throw .conflict
  return selected

/-- Compatibility projection for a completely positioned direct roster. -/
def Cursor.numberedPowers (list : Cursor s) : Except Failure (List (PowerItem s)) := do
  let powers ← list.governedPowers
  unless powers.all (fun p => p.item.node.row.grammar.address.isSome &&
      p.item.parent?.any (·.id == list.id)) do throw .missingField
  return powers

structure Exercise (s : Selected db key) where
  private mk ::
  power : PowerItem s
  action : Cursor s
  arguments : List (Cursor s)
  conditions : List (Cursor s)
  qualifications : List (Cursor s)
  prohibitions : List (Cursor s)

private def Cursor.directProhibition (c : Cursor s) : Bool :=
  c.children.any fun children => children.any fun child =>
    child.node.children.isEmpty && child.modality == some .prohibition

/-- Follow only the verbal spine leading to the named action. Conditions,
arguments, and any contrasting prohibition remain separate evidence sites. -/
def PowerItem.actionAt (p : PowerItem s) (action : Cursor s) : Except Failure (Exercise s) := do
  unless action.node.children.isEmpty && action.node.row.grammar.category == .lex .VERB &&
      p.item.node.start ≤ action.id && action.id < p.item.id do throw .wrongSource
  let mut branch := p.item
  let mut args := []
  let mut premises := []
  let mut qualifiers := []
  let mut exclusions := []
  for _ in [:p.item.id - p.item.node.start + 1] do
    if branch.id == action.id then
      return ⟨p,action,args.reverse,premises.reverse,qualifiers.reverse,exclusions.reverse⟩
    if branch.directProhibition then throw .wrongSource
    let some children := branch.children | throw .invalidTree
    let [next] := children.filter (fun c => c.node.start ≤ action.id && action.id ≤ c.id) | throw .wrongSource
    let grammar := next.node.row.grammar
    unless grammar.category == .lex .VERB && !grammar.adjunction &&
        [none,some UD.DepRel.conj].contains grammar.dependency &&
        next.node.row.use == .premise do throw .wrongSource
    for child in children do
      if child.id == next.id then continue
      let g := child.node.row.grammar
      if child.node.row.use == .independent then continue
      if child.node.row.use == .exception ||
          (grammar.link == some .contrast && child.directProhibition) then
        exclusions := child :: exclusions
      else if g.dependency == some .advcl || g.link == some .conditional then
        premises := child :: premises
      else if g.dependency == some .advmod then
        qualifiers := child :: qualifiers
      else if [some UD.DepRel.obj, some .iobj, some .obl, some .ccomp, some .xcomp].contains g.dependency ||
          g.adjunction then
        args := child :: args
    branch := next
  throw .invalidTree

/-- A named query is merely a projection of the same checked source occurrence. -/
def PowerItem.action (p : PowerItem s) (name : Lean.Name) : Except Failure (Exercise s) := do
  p.actionAt (← query s name).cursor

/-- The caller supplies evidence about the whole bound subject, action
and arguments. A missing actor never silently establishes competence.
Conflicting factual inputs stay in the evidence layer. -/
def Exercise.evaluate (x : Exercise s) (withinScope : FactStatus)
    (observe : Cursor s → FactStatus) : Except Failure FactStatus := do
  let some subject := x.power.subject | throw .missingEvidence
  let base := (observe subject).and withinScope
  let required := (x.qualifications ++ x.conditions).foldl (fun result c => result.and (observe c)) base
  return x.prohibitions.foldl (fun result c => result.and (observe c).not) required

end CnLaw.Syntax.Static
