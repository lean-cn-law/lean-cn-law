import CnLaw.Kernel.Syntax.Tree.Static

/-! Exact source locations within one verified sentence. Postorder row ids
are private to the selection; printing a requested node does not materialize
other sentences or the full history. -/
namespace CnLaw.Syntax.Static
open CnLaw.LawSource

variable {E V : Type} {db : Archive E Label V} {key : ProvisionId} {s : Selected db key}

/-- A location index cannot be applied to another selection. -/
structure Locations (selected : Selected db key) where
  private mk ::
  sentence : ArticlePosition
  private byAddress : Std.TreeMap String Nat

/-- Build the ordinary structural address table from the already prepared
record. Geometry does not depend on a registry's declaration or model
readers; a source proof may evaluate this closed finite calculation once. -/
def Record.locationData (record : Record Label V) :
    Except Failure (ArticlePosition × Std.TreeMap String Nat) := do
  let site := record.site
  -- The printed paragraph label is already independently verified in
  -- Site.address; a structural child number is not necessarily that label.
  let (label,ordinal) ← match site.address,site.position.path with
    | .paragraph label, [_] => pure (label,1)
    | .paragraph label, [_,n] => pure (label,n)
    | .sentence label n [], [_,ordinal] =>
      if n == ordinal then pure (label,n) else throw .wrongSource
    | _,_ => throw .wrongSource
  let root := ArticlePosition.sentence label ordinal []
  let nodes := record.tree.index.nodes
  if nodes.isEmpty then throw .invalidTree
  let mut table : Std.TreeMap String Nat := {}
  table := table.insert root.key (nodes.size - 1)
  -- Reverse postorder visits each address before its descendants. Its
  -- interval ends exactly when the cursor crosses the subtree start.
  let mut parents : List (Nat × List Nat) := []
  for j in [:nodes.size] do
    let i := nodes.size - 1 - j
    let some node := nodes[i]? | throw .invalidTree
    let some addr := node.row.grammar.address | continue
    parents := parents.dropWhile (fun entry => i < entry.1)
    let .sentence p n path := addr | throw .wrongSource
    unless p == label && n == ordinal && !path.isEmpty && !path.contains 0 do throw .wrongSource
    unless path.dropLast == (parents.head?.map Prod.snd).getD [] do throw .wrongSource
    parents := (node.start, path) :: parents
    if table.contains addr.key then throw .conflict
    table := table.insert addr.key i
  return (root,table)

def Selected.locations (selected : Selected db key) : Except Failure (Locations selected) := do
  let (sentence,table) ← selected.record.locationData
  return ⟨sentence,table⟩

/-- Attach exact raw address data to its actual selected record. Both the
record equality and the computed ordinary table are required. -/
def Selected.locationsFromRecord (selected : Selected db key)
    (record : Record Label V) (sentence : ArticlePosition) (table : Std.TreeMap String Nat)
    (_same : selected.record = record)
    (_computed : record.locationData = .ok (sentence,table)) :
    Locations selected := ⟨sentence,table⟩

/-- Transport exact raw address data to the ordinary authenticated location
reader. No record, source, path, or member identity may be substituted. -/
theorem Selected.locations_fromRecord (selected : Selected db key)
    (record : Record Label V) (sentence : ArticlePosition) (table : Std.TreeMap String Nat)
    (same : selected.record = record)
    (computed : record.locationData = .ok (sentence,table)) :
    selected.locations = .ok (selected.locationsFromRecord record sentence table same computed) := by
  unfold Selected.locations Selected.locationsFromRecord
  rw [same,computed] <;> rfl

def Locations.cursor? (index : Locations s) (address : ArticlePosition) : Option (Cursor s) := do
  let i ← index.byAddress.get? address.key
  let c ← Cursor.at? s i
  guard (address == index.sentence || c.node.row.grammar.address == some address)
  return c

/-- Use the ordinary checked location table and actual located cursor
witness to prove an exact location lookup. Neither equal spelling nor
an unchecked caller-supplied index suffices. -/
theorem Selected.locationCursor_fromRecord (selected : Selected db key)
    (record : Record Label V) (sentence : ArticlePosition) (table : Std.TreeMap String Nat)
    (same : selected.record = record)
    (computed : record.locationData = .ok (sentence,table))
    (address : ArticlePosition) (cursor : Cursor selected)
    (indexed : table[address.key]? = some cursor.id)
    (location : (address == sentence || cursor.node.row.grammar.address == some address) = true) :
    (selected.locationsFromRecord record sentence table same computed).cursor? address = some cursor := by
  have actual : (address == sentence) = true ∨
      (cursor.node.row.grammar.address == some address) = true := by simpa using location
  simp [Selected.locationsFromRecord,Locations.cursor?,indexed,cursor.at_exact,actual,guard,bind,Option.bind] <;> rfl

def Locations.source? (index : Locations s) (address : ArticlePosition) : Option SourceText := do
  let cursor ← index.cursor? address
  return SourceText.inEdition s.ref s.record.site.position.article address.key cursor.spelling

/-- A whole independently pinned paragraph has one root sentence. Its
addressed descendants may align to the canonical structural path of an
independent source. An ordinal of a sentence in a multi-sentence
paragraph is not an item number, so no such conversion is inferred. -/
def structuralChildPath (parent child : ArticlePosition) : Option String := do
  let .paragraph label := parent | none
  let .sentence actual 1 nodes := child | none
  let p ← label.toNat?
  guard (label == actual && p > 0 && label == toString p &&
    !nodes.isEmpty && nodes.all (· > 0))
  return String.intercalate "." (label :: nodes.map toString)

/-- A printed item address belongs to the same selected paragraph and
has a genuine positive numbered path. This is independent of its meaning. -/
private def Cursor.checkNumberedAddress (list : Cursor s) (address : ArticlePosition) :
    Except Failure Unit := do
  let .sentence paragraph _ path := address | throw .wrongSource
  if path.isEmpty || path.any (· == 0) then throw .wrongSource
  if let .paragraph declared := s.record.site.address then
    if declared != paragraph then throw .wrongSource
  return ()

-- The position of an actual member is optional. If present it must
-- identify that member in the independently checked selected source index.
private def Cursor.checkMemberLocations (list : Cursor s) (group : Group s)
    (locations : Unit → Except Failure (Locations s)) : Except Failure Unit := do
  let addressed := group.members.filterMap fun member =>
    member.node.row.grammar.address.map fun address => (address,member)
  if addressed.isEmpty then return ()
  let index ← locations ()
  unless (addressed.map (·.1)).Nodup do throw .conflict
  for (address,member) in addressed do
    list.checkNumberedAddress address
    let some exact := index.cursor? address | throw .wrongSource
    unless exact.id == member.id do throw .wrongSource

/-- One structural roster. Native coordination supplies members and shared
modifiers; a complete explicitly positioned list is a separate textual
layout of the same Group. Partial positions alone are not a grouping rule.
Neither form makes the roster exhaustive or establishes a legal effect. -/
private def Cursor.enumerationGroupUsing (list : Cursor s)
    (locations : Unit → Except Failure (Locations s)) : Except Failure (Group s) := do
  let some children := list.children | throw .invalidTree
  let delimiter := fun (c : Cursor s) =>
    c.node.children.isEmpty &&
      [(.lex .PUNCT),(.lex .CCONJ)].contains c.node.row.grammar.category
  let constituents := children.filter (!delimiter ·)
  let positioned := children.filter (·.node.row.grammar.address.isSome)
  let group ←
    if !positioned.isEmpty && constituents.all (·.node.row.grammar.address.isSome) &&
        positioned.all (!delimiter ·) then
      pure ({ members := constituents, modifiers := [] } : Group s)
    else if let some coordinated := list.projectedGroup then do
      unless positioned.all (fun c => coordinated.members.any (·.id == c.id)) do throw .wrongSource
      pure coordinated
    else if positioned.isEmpty && constituents.isEmpty then
      pure ({ members := [], modifiers := [] } : Group s)
    else throw .missingField
  list.checkMemberLocations group locations
  return group

/-- The ordinary structural roster builds the location table only when
actual member addresses need validation. -/
def Cursor.enumerationGroup (list : Cursor s) : Except Failure (Group s) :=
  list.enumerationGroupUsing (fun _ => s.locations)

/-- Reuse this selection's already computed, exactly checked location
table with the same enumeration reader. No arbitrary table is accepted,
and all group, member, address and modifier checks remain in one body. -/
def Cursor.enumerationGroupAt (list : Cursor s) (index : Locations s)
    (_checked : s.locations = .ok index) : Except Failure (Group s) :=
  list.enumerationGroupUsing (fun _ => .ok index)

theorem Cursor.enumerationGroupAt_eq (list : Cursor s) (index : Locations s)
    (checked : s.locations = .ok index) :
    list.enumerationGroupAt index checked = list.enumerationGroup := by
  unfold Cursor.enumerationGroupAt Cursor.enumerationGroup
  rw [checked]

-- Prove the original member-address loop over exactly the actual roster.
private theorem checkedMemberLocationLoop (list : Cursor s) (index : Locations s)
    (addressed : List (ArticlePosition × Cursor s))
    (checked : ∀ pair ∈ addressed, list.checkNumberedAddress pair.1 = .ok () ∧
      index.cursor? pair.1 = some pair.2) :
    (forIn addressed PUnit.unit fun (address,member) _ => do
      list.checkNumberedAddress address
      let some exact := index.cursor? address | throw Failure.wrongSource
      unless exact.id == member.id do throw Failure.wrongSource
      return ForInStep.yield PUnit.unit) = (Except.ok PUnit.unit : Except Failure PUnit) := by
  induction addressed with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨address,member⟩ := first
    have here := checked (address,member) (by simp)
    have tail : ∀ pair ∈ rest, list.checkNumberedAddress pair.1 = .ok () ∧
        index.cursor? pair.1 = some pair.2 := by
      intro pair present
      exact checked pair (List.mem_cons_of_mem _ present)
    have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
    simp only [List.forIn_cons,here.1,here.2,beq_self_eq_true,ite_true,
      pureOk,bind,Except.bind]
    exact ih tail

private theorem checkNumberedAddress_fromPosition (list : Cursor s) (paragraph : String)
    (ordinal : Nat) (path : List Nat)
    (nonempty : path.isEmpty = false) (positive : path.any (· == 0) = false)
    (sameParagraph : ∀ declared, s.record.site.address = .paragraph declared →
      declared = paragraph) :
    list.checkNumberedAddress (.sentence paragraph ordinal path) = .ok () := by
  simp only [Cursor.checkNumberedAddress,nonempty,positive,Bool.false_or,
    Bool.false_eq_true,ite_false]
  split
  · rename_i declared found
    simp [sameParagraph declared found] <;> rfl
  · rfl

/-- Transport the ordinary fully positioned enumeration form using one
checked location table and its actual children. No alternative grouping
or address model. Duplicate, wrong-paragraph, missing or relocated members
cannot satisfy these source premises. -/
theorem Cursor.enumerationGroup_fromPositioned (list : Cursor s)
    (members : List (Cursor s)) (index : Locations s)
    (checked : s.locations = .ok index)
    (children : list.children = some members)
    (nonempty : members.isEmpty = false)
    (positioned : members.all (·.node.row.grammar.address.isSome) = true)
    (constituents : members.all (fun c => !(c.node.children.isEmpty &&
      [(.lex .PUNCT),(.lex .CCONJ)].contains c.node.row.grammar.category)) = true)
    (unique : ((members.filterMap fun member =>
      member.node.row.grammar.address.map fun address => (address,member)).map (·.1)).Nodup)
    (memberExact : ∀ pair ∈ members.filterMap (fun member =>
      member.node.row.grammar.address.map fun address => (address,member)),
      (∃ paragraph ordinal path, pair.1 = .sentence paragraph ordinal path ∧
        path.isEmpty = false ∧ path.any (· == 0) = false ∧
        (∀ declared, s.record.site.address = .paragraph declared → declared = paragraph)) ∧
        index.cursor? pair.1 = some pair.2) :
    list.enumerationGroup = .ok ({ members := members, modifiers := [] } : Group s) := by
  let delimiter (c : Cursor s) := c.node.children.isEmpty &&
    [(.lex .PUNCT),(.lex .CCONJ)].contains c.node.row.grammar.category
  have allPositioned : members.filter (·.node.row.grammar.address.isSome) = members :=
    List.filter_eq_self.mpr (List.all_eq_true.mp positioned)
  have allConstituents : members.filter (!delimiter ·) = members :=
    List.filter_eq_self.mpr (List.all_eq_true.mp constituents)
  let addressed : List (ArticlePosition × Cursor s) := members.filterMap fun member =>
    member.node.row.grammar.address.map fun address => (address,member)
  have located : ∀ pair ∈ addressed, list.checkNumberedAddress pair.1 = .ok () ∧
      index.cursor? pair.1 = some pair.2 := by
    intro pair present
    obtain ⟨⟨paragraph,ordinal,path,address,nonempty,positive,sameParagraph⟩,location⟩ :=
      memberExact pair present
    refine ⟨?_,location⟩
    rw [address]
    exact checkNumberedAddress_fromPosition list paragraph ordinal path nonempty positive sameParagraph
  have loop := checkedMemberLocationLoop list index addressed located
  have locationsExact :
      list.checkMemberLocations ({ members := members, modifiers := [] } : Group s)
        (fun _ => .ok index) = .ok () := by
    change (show Except Failure Unit from do
      if addressed.isEmpty then return ()
      let selectedIndex ← (Except.ok index : Except Failure (Locations s))
      unless (addressed.map (·.1)).Nodup do throw Failure.conflict
      for (address,member) in addressed do
        list.checkNumberedAddress address
        let some exact := selectedIndex.cursor? address | throw Failure.wrongSource
        unless exact.id == member.id do throw Failure.wrongSource) = _
    by_cases empty : addressed.isEmpty = true
    · simp [empty] <;> rfl
    · have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
      have localUnique : (addressed.map (·.1)).Nodup := unique
      simp [pureOk,bind,Except.bind] at loop
      simp [empty,localUnique,pureOk,bind,Except.bind]
      have wrongSourceError {A : Type} : (throw Failure.wrongSource : Except Failure A) =
          .error Failure.wrongSource := rfl
      simp only [wrongSourceError] at loop ⊢
      rw [loop]
  rw [← list.enumerationGroupAt_eq index checked]
  unfold Cursor.enumerationGroupAt Cursor.enumerationGroupUsing
  simp only [delimiter] at allConstituents
  simp only [children,allPositioned,allConstituents]
  have ready : (!members.isEmpty && members.all (·.node.row.grammar.address.isSome) &&
      members.all (fun c => !(c.node.children.isEmpty &&
        [(.lex .PUNCT),(.lex .CCONJ)].contains c.node.row.grammar.category))) = true := by
    rw [nonempty,positioned,constituents]
    rfl
  simp only [ready,ite_true]
  have pureOk {A : Type} (x : A) : (pure x : Except Failure A) = .ok x := rfl
  simp [locationsExact,pureOk,bind,Except.bind] <;> rfl

/-- Exact positional selection is a projection of the ordinary roster,
not a second member parser or a legal judgment. A nested member cannot
borrow a direct list's printed address. -/
private def Cursor.numberedMemberGroupUsing (list : Cursor s) (address : ArticlePosition)
    (members : Unit → Except Failure (Group s)) : Except Failure (Group s × Cursor s) := do
  list.checkNumberedAddress address
  let group ← members ()
  match group.members.filter (fun member => member.node.row.grammar.address == some address &&
      member.parent?.any (·.id == list.id)) with
  | [] => throw .missingField
  | [item] => return (group,item)
  | _ => throw .conflict

def Cursor.numberedMemberGroup (list : Cursor s) (address : ArticlePosition) :
    Except Failure (Group s × Cursor s) :=
  list.numberedMemberGroupUsing address (fun _ => list.enumerationGroup)

/-- Reusing the already checked table leaves every numbered-member result
and failure identical to the ordinary query. -/
private theorem Cursor.numberedMemberGroupUsing_checked (list : Cursor s)
    (address : ArticlePosition) (index : Locations s)
    (checked : s.locations = .ok index) :
    list.numberedMemberGroupUsing address (fun _ => list.enumerationGroupAt index checked) =
      list.numberedMemberGroup address := by
  unfold Cursor.numberedMemberGroup
  rw [Cursor.enumerationGroupAt_eq list index checked]

def Cursor.numberedItem (list : Cursor s) (address : ArticlePosition) :
    Except Failure (Cursor s) :=
  (list.numberedMemberGroup address).map Prod.snd

/-- Compatibility projection of a completely positioned direct roster.
An ordinary unnumbered member is valid geometry but not a printed item. -/
def Cursor.numberedMembers (list : Cursor s) : Except Failure (List (ArticlePosition × Cursor s)) := do
  let group ← list.enumerationGroup
  unless group.modifiers.isEmpty do throw .missingField
  group.members.mapM fun member => do
    let some address := member.node.row.grammar.address | throw .missingField
    unless member.parent?.any (·.id == list.id) do throw .wrongSource
    return (address,member)

/-- Compare the complete actual numbered source roster with independently
printed character ranges in this already authenticated sentence. Every
declared address must be an actual member of its own complete numbered
group; equal text at another occurrence cannot substitute. -/
def Selected.auditNumberedRanges (s : Selected db key)
    (expected : List (ArticlePosition × Nat × Nat)) : Except Failure Unit := do
  let addressed := s.record.tree.index.nodes.toList.zipIdx.filterMap fun (node,i) =>
    node.row.grammar.address.map fun address => (address,node.first,node.stop,i)
  let actual := addressed.map fun (address,first,stop,_) => (address,first,stop)
  unless (expected.map (·.1)).Nodup && (actual.map (·.1)).Nodup &&
      actual.length == expected.length && actual.all expected.contains do throw .wrongSource
  let parents ← addressed.mapM fun (_,_,_,i) => do
    let some node := Cursor.at? s i | throw .invalidTree
    let some parent := node.parent? | throw .wrongSource
    return parent.id
  for id in parents.eraseDups do
    let some parent := Cursor.at? s id | throw .invalidTree
    discard <| parent.numberedMembers

/-- Link a checked source occurrence to an independent structural position.
The caller still needs the independent child text and comparison evidence;
this function alone does not certify a legal model. -/
def Selected.structuralChildSource (selected : Selected db key) (address : ArticlePosition) :
    Except Failure (Cursor selected × SourceText) := do
  let site := selected.record.site
  let p ← match site.position.path with
    | [p] | [p,1] => pure p
    | _ => throw .wrongSource
  let some path := structuralChildPath site.address address | throw .wrongSource
  unless site.address == .paragraph (toString p) do throw .wrongSource
  match checked : selected.locations with
  | .error issue => throw issue
  | .ok index =>
    let some member := index.cursor? address | throw .missingField
    let some list := member.parent? | throw .wrongSource
    let (_,exact) ← list.numberedMemberGroupUsing address
      (fun _ => list.enumerationGroupAt index checked)
    unless exact.id == member.id do throw .wrongSource
    return (member,SourceText.inEdition selected.ref site.position.article path member.spelling)

/-- Complete point evidence for the actual roster gives the existing
ordered monadic collection. An absent point is never read as an empty row. -/
theorem mapM_eq_some_of_roster_points {Key Row : Type} (keys : List Key)
    (read : Key → Option Row) (expected : Key → Row)
    (points : ∀ key ∈ keys, read key = some (expected key)) :
    keys.mapM read = some (keys.map expected) := by
  induction keys with
  | nil => rfl
  | cons key keys ih =>
    have first := points key (List.mem_cons_self ..)
    have rest := ih (fun k hk => points k (List.mem_cons_of_mem _ hk))
    simp [List.mapM_cons, first, rest]

/-- A selected plan is abstract here. Neither its source representation nor
its registry is unfolded to compose independently checked point evidence.
The actual roster equality prevents omissions from being treated as cover. -/
theorem collect_eq_of_roster_points {Plan Key Row : Type}
    (selected : Option Plan) (members : Plan → List Key)
    (read : Plan → Key → Option Row) (keys : List Key) (expected : Key → Row)
    (roster : selected.map members = some keys)
    (points : ∀ key ∈ keys, selected.bind (fun p => read p key) = some (expected key)) :
    selected.bind (fun p => (members p).mapM (read p)) = some (keys.map expected) := by
  cases selected with
  | none => cases roster
  | some plan =>
    have exactRoster : members plan = keys := Option.some.inj roster
    change (members plan).mapM (read plan) = some (keys.map expected)
    rw [exactRoster]
    exact mapM_eq_some_of_roster_points keys (read plan) expected points

end CnLaw.Syntax.Static
