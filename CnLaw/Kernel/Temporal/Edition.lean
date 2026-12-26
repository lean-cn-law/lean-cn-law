import CnLaw.Kernel.Source.TextPosition

namespace CnLaw.Edition

abbrev Day := TemporalValidity.Day

abbrev EndReason := TemporalValidity.EndReason

/-- 限定规则已经核验的版本集合；不会创建新的法律版本身份。 -/
abbrev Selection {α : Type} (editions : List α) := { e : α // e ∈ editions }

/-- 统一构造已绑定版别输入；成员证明不可省略为运行时默认版本。 -/
def select {α : Type} {editions : List α} (edition : α)
    (h : edition ∈ editions := by decide) : Selection editions := ⟨edition, h⟩

/-- AI: An open edition identity scoped by instrument. Registration and
operative effect are checked separately; a key by itself proves neither. -/
structure Key (instrument : String) where
  value : String
  deriving DecidableEq, Repr

/-- 稳定法律版本引用：版别标识与施行日是不同概念。同一版本可有多个正文快照。 -/
structure Reference where
  instrument : String
  key : String
  deriving DecidableEq, Repr

/-- 已核对的法律名称与稳定版别引用。名称不替代版别键，
不同版本可以具有同一正式法律名称。 -/
structure NamedReference where
  reference : Reference
  title : String
  deriving DecidableEq, Repr

/-- 仅在名称和独立给出的版别键唯一对应时返回已登记身份。
不因名称唯一或相近而推定最新版本，也不自动承认别名。 -/
def resolveNamed (rows : List NamedReference) (title : String) (key : Option String) :
    Option Reference := do
  let key ← key
  let [row] := rows.filter (fun r => r.title == title && r.reference.key == key) | none
  return row.reference

structure Version where
  instrument : String
  corpusId : String
  sha256 : String
  firstDay : Day
  ending : Option (Day × EndReason)
  deriving Repr, DecidableEq

/-- 固定文本证据的版别键独立于该文本的施行日。 -/
structure PinnedVersion where
  reference : Reference
  text : Version
  deriving DecidableEq, Repr

/-- 同一法律的专题共享一种版别身份。列出的登记键只证明版本身份关联，
不宣称该版正文或个案适用已核验；尚无键的历史身份可留在类型中。 -/
structure Family (α : Type) where
  instrument : String
  registered : List (α × NamedReference)
  nonempty : registered ≠ []
  sameInstrument : registered.all (fun item => item.2.reference.instrument == instrument) = true
  uniqueKeys : (registered.map (fun item => item.2.reference.key)).Nodup
  uniqueValues : (registered.map Prod.fst).Nodup
  /-- 固定正文与整法窗口独立于版别身份；未固定的版别不填写。 -/
  pinnedVersions : List (α × PinnedVersion) := []

/-- AI: Reuse the instrument and title of one registered family without treating
the edition key as its commencement date. -/
def Family.namedRows (instrument title : String) (rows : List (α × String)) :
    List (α × NamedReference) :=
  rows.map fun (edition, key) => (edition, ⟨⟨instrument, key⟩, title⟩)

/-- 已登记的版别键集合，用于核对专题的明确法源声明。 -/
def Family.keys (family : Family α) : List String :=
  family.registered.map (fun item => item.2.reference.key)

/-- 只查询已登记的关联；不把没有登记键的旧版当作最新版。 -/
def Family.namedReference? [DecidableEq α] (f : Family α) (value : α) : Option NamedReference :=
  (f.registered.find? (fun item => item.1 == value)).map Prod.snd

def Family.reference? [DecidableEq α] (f : Family α) (value : α) : Option Reference :=
  (f.namedReference? value).map (·.reference)

/-- 同一登记对象给出版本名称；未登记别名或版别不猜测。 -/
def Family.namedReferences (family : Family α) : List NamedReference :=
  family.registered.map Prod.snd

/-- AI: Preserve explicitly published legacy identities. For new entries use
an injective encoding of the full stable key; future same-year editions cannot
rename a previously published alias. Unknown keys do not get aliases. -/
def Family.historyAliases [DecidableEq α] (family : Family α) (editions : List α)
    (stem : String) (legacySuffixes : List (α × String) := []) : List (α × String) :=
  editions.filterMap fun edition => do
    let r ← family.reference? edition
    let suffix := ((legacySuffixes.find? (fun entry => entry.1 == edition)).map Prod.snd).getD
      ("_v_" ++ String.intercalate "_" (r.key.toList.map (fun c => toString c.toNat)))
    return (edition, stem ++ suffix)

/-- 组合已固定版本的摘要与条款地址；地址存在性仍须核验相应正文。 -/
def Version.position (v : Version) (article : ArticleId) (path : StructuralPath) : TextPosition :=
  ⟨v.corpusId, v.sha256, article, path⟩

/-- 整法版本窗口由既有版本数据派生，不在专题里另外重复日期。 -/
def Version.validityWindow (v : Version) : TemporalValidity.ProvisionWindow :=
  ⟨.corpus v.corpusId, v.firstDay, v.ending⟩

inductive State where
  | notYetInForce | inForce | ended (reason : EndReason)
  deriving Repr, DecidableEq

def Version.stateAt (v : Version) (day : Day) : State :=
  if day < v.firstDay then .notYetInForce
  else match v.ending with
  | some (stop, reason) => if day < stop then .inForce else .ended reason
  | none => .inForce

inductive Lookup where
  | unknownInstrument | outsideRecordedPeriods | unique (v : Version) | conflictingVersions | incompleteEvidence
  deriving Repr, DecidableEq

/-- Text in force on a date. Facts and any case-specific transitional rule are separate. -/
def lookup (versions : List Version) (instrument : String) (day : Day) : Lookup :=
  let known := versions.filter (·.instrument == instrument)
  match known.filter (fun v => v.stateAt day == .inForce) with
  | [v] => .unique v
  | [] => if known.isEmpty then .unknownInstrument else .outsideRecordedPeriods
  | _ => .conflictingVersions

/-- 检查正文证据确实属于已登记的同法版别，并拒绝重复绑定。 -/
def Family.pinnedEvidenceValid [DecidableEq α] (family : Family α) : Bool :=
  decide ((family.pinnedVersions.map Prod.fst).Nodup) &&
    family.pinnedVersions.all (fun (edition, evidence) =>
      family.reference? edition == some evidence.reference &&
        evidence.text.instrument == family.instrument)

/-- 已登记身份不等于已有固定正文；重复或错法证据也不静默选一个。 -/
def Family.pinnedText [DecidableEq α] (family : Family α) (edition : α) : Option Version := do
  let reference ← family.reference? edition
  let [row] := family.pinnedVersions.filter (fun item => item.1 == edition) | none
  if row.2.reference == reference && row.2.text.instrument == family.instrument then some row.2.text else none

/-- Commencement evidence may exist without a pinned consolidated text. -/
structure WindowEvidence (α : Type) where
  edition : α
  window : TemporalValidity.ProvisionWindow
  source : String

/-- AI: One instrument's edition inputs for authored articles. Registered dates
are not substituted for missing commencement evidence. -/
structure ArticleDefaults (α : Type) where
  family : Family α
  windows : List (WindowEvidence α)
  historySuffixes : List (α × String) := []

structure CatalogRow (instrument : String) where
  key : Key instrument
  commencement : Option Day := none

/-- AI: An expressly successive catalog uses only the immediate successor to
derive an end date. A successor with unknown commencement blocks the previous
derived window: it is not proof that the earlier edition stays in force.
The raw commencement stays in `CatalogRow`, and independently pinned windows
remain separate. Known commencements must remain strictly ordered. -/
def CatalogRow.compileSuccessive {instrument : String} (rows : List (CatalogRow instrument)) :
    Option (List (WindowEvidence (Key instrument))) := do
  let known := rows.filterMap (·.commencement)
  if !(known.zip (known.drop 1)).all (fun (earlier, later) => earlier < later) then none else
    let rec collect : List (CatalogRow instrument) → List (WindowEvidence (Key instrument))
      | [] => []
      | row :: rest =>
        let remaining := collect rest
        match row.commencement, rest.head? with
        | none, _ | _, some { commencement := none, .. } => remaining
        | some start, next =>
          let stop := (next.bind (·.commencement)).map (·, TemporalValidity.EndReason.superseded)
          let window := (⟨.corpus (instrument ++ "@" ++ row.key.value), start, stop⟩ :
            TemporalValidity.ProvisionWindow)
          ⟨row.key, window, "declared commencement"⟩ :: remaining
    pure (collect rows)

/-- Look up a unique window for an exact edition reference. A pinned text, when present,
must agree with any separately supplied window; duplicate or foreign evidence is not guessed. -/
def Family.windowFor? [DecidableEq α] (family : Family α) (evidence : List (WindowEvidence α))
    (ref : Reference) : Option TemporalValidity.ProvisionWindow := do
  let [entry] := family.registered.filter (fun item => item.2.reference == ref) | none
  let pinned := (family.pinnedText entry.1).map Version.validityWindow
  match evidence.filter (fun item => item.edition == entry.1) with
  | [] => pinned
  | [witness] =>
      if witness.source == "" then none
      else match pinned with
      | none => some witness.window
      | some w => if w == witness.window then pinned else none
  | _ => none

/-- At a legal day, resolve only verified operative windows. Unknown evidence
is not a past or future edition, and overlapping windows never choose a winner. -/
inductive WindowLookup (α : Type) where
  | outsideRecordedPeriods
  | incompleteEvidence
  | conflictingVersions
  | unique (edition : α) (reference : Reference)
  deriving DecidableEq, Repr

private structure WindowEvent (α : Type) where
  day : Day
  ordinal : Nat
  edition : α
  reference : Reference
  begins : Bool

/-- The index contains only legal window boundaries and active edition identities,
not any realization of the sentence tree or its legal model. -/
structure WindowIndex (α : Type) where
  private mk ::
  boundaries : Array (Day × List (Nat × α × Reference))
  incomplete : Bool

/-- Construct one sweep over verified half-open windows. No unknown successor
is skipped over: `windowFor?` is the existing authority for valid evidence. -/
def Family.windowIndex [DecidableEq α] (family : Family α)
    (evidence : List (WindowEvidence α)) (editions : List α) : WindowIndex α := Id.run do
  let mut events : List (WindowEvent α) := []
  let mut incomplete := false
  for (edition, ordinal) in editions.zipIdx do
    match family.reference? edition with
    | none => incomplete := true
    | some reference =>
      match family.windowFor? evidence reference with
      | none => incomplete := true
      | some w =>
        if !w.validInterval then
          incomplete := true
        else
          events := ⟨w.begins, ordinal, edition, reference, true⟩ :: events
          if let some (stop, _) := w.ending then
            events := ⟨stop, ordinal, edition, reference, false⟩ :: events
  let orderedEvents := events.mergeSort (fun a b => a.day <= b.day)
  let mut active : List (Nat × α × Reference) := []
  let mut boundaries : Array (Day × List (Nat × α × Reference)) := #[]
  for event in orderedEvents do
    if event.begins then
      active := (event.ordinal, event.edition, event.reference) :: active
    else
      active := active.filter (fun row => row.1 != event.ordinal)
    if boundaries.back?.any (fun row => row.1 == event.day) then
      boundaries := boundaries.pop
    boundaries := boundaries.push (event.day, active)
  return ⟨boundaries, incomplete⟩

/-- Find the last boundary at or before the query day, in logarithmic time.
The fuel bounds the search without weakening kernel evaluation. -/
private def WindowIndex.upperBound (index : WindowIndex α) (day : Day) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo >= hi then lo else
      let mid := lo + (hi - lo) / 2
      match index.boundaries[mid]? with
      | some row =>
        if row.1 <= day then index.upperBound day fuel (mid + 1) hi
        else index.upperBound day fuel lo mid
      | none => lo

/-- The active references are merely metadata. Callers realize only the
unique selected edition and evaluate case-specific facts at the full instant. -/
def WindowIndex.activeAt (index : WindowIndex α) (day : Day) : List (α × Reference) :=
  let stop := index.upperBound day index.boundaries.size 0 index.boundaries.size
  if stop == 0 then [] else
    (index.boundaries[stop - 1]?.map (fun row => row.2.map Prod.snd)).getD []

def WindowIndex.selectionAt (index : WindowIndex α) (day : Day) : WindowLookup α :=
  match index.activeAt day with
  | [(edition, reference)] => .unique edition reference
  | [] => if index.incomplete then .incompleteEvidence else .outsideRecordedPeriods
  | _ => .conflictingVersions

/-- Route a point query through the same native edition reader. No tree is
realized for an unknown, absent or conflicting effective edition. -/
def WindowIndex.queryAt? (index : WindowIndex α) (query : α → Option β) (day : Day) : Option β := do
  let .unique edition _ := index.selectionAt day | none
  query edition
/-- AI: Infer the edition type of an inline declaration from its registered family.
Window evidence is validated separately by `Family.retainedWindow`. -/
@[deprecated "Use the family’s registered range or an explicit verified selection." (since := "2026-12-16")]
def Family.editionList (_family : Family α) (editions : List α) : List α := editions

/-- AI: A bounded slice of registered editions. This selects identities only;
it is not evidence that any clause text or interpretation was retained. -/
def Family.between? [DecidableEq α] (family : Family α) (first last : α) : Option (List α) := do
  let after := (family.registered.map Prod.fst).dropWhile (· != first)
  let included := after.takeWhile (· != last)
  if after.length == included.length then none else some (included ++ [last])

def Family.between [DecidableEq α] (family : Family α) (first last : α)
    (registered : (family.between? first last).isSome = true := by decide) : List α :=
  (family.between? first last).get registered

/-- AI: Select only the recorded sequence with window evidence, starting at the
baseline and stopping before any gap in evidence. An absent last end date stays
open; this does not project the clause into editions not in the register. -/
def Family.recordedFrom [DecidableEq α] (family : Family α)
    (evidence : List (WindowEvidence α)) (first : α) : List α :=
  ((family.registered.dropWhile fun e => e.1 != first).takeWhile fun e =>
    (family.windowFor? evidence e.2.reference).isSome).map Prod.fst

/-- Derive the window for an explicitly checked list of retaining editions.
Unknown source windows are not skipped and the given order is not repaired. -/
def Family.retainedWindow? [DecidableEq α] (family : Family α)
    (evidence : List (WindowEvidence α)) (editions : List α) : Option TemporalValidity.ProvisionWindow := do
  let windows ← editions.mapM fun edition => do
    let ref ← family.reference? edition
    family.windowFor? evidence ref
  TemporalValidity.ProvisionWindow.contiguous? windows

def Family.retainedWindow [DecidableEq α] (family : Family α)
    (evidence : List (WindowEvidence α)) (editions : List α)
    (verified : (family.retainedWindow? evidence editions).isSome = true := by decide) :
    TemporalValidity.ProvisionWindow :=
  (family.retainedWindow? evidence editions).get verified

/-- 选定的任一版缺固定窗口时报告证据不足；不能把缺失解释为未生效。 -/
def Family.textAt [DecidableEq α] (family : Family α)
    (editions : List α) (day : Day) : Lookup :=
  match editions.eraseDups.mapM family.pinnedText with
  | none => .incompleteEvidence
  | some [] => .outsideRecordedPeriods
  | some versions => lookup versions family.instrument day

/-- 唯一有效正文再映回专题的同一版别身份；冲突或未知不选版。 -/
def Family.identityAt [DecidableEq α] (family : Family α)
    (editions : List α) (day : Day) : Option α := do
  let .unique version := family.textAt editions day | none
  let [item] := editions.eraseDups.filter (fun e => family.pinnedText e == some version) | none
  return item

inductive EventKind where
  | enactment | amendment | codification | repeal | expiry
  deriving Repr, DecidableEq

/-- Separate lists support insertions, removals, splits and mergers without inventing counterparts. -/
structure Change where
  before : List TextPosition
  after : List TextPosition
  deriving Repr, DecidableEq

structure Event where
  id : String
  kind : EventKind
  decided : Day
  effective : Day
  source : String
  authority : Option TextPosition := none
  /-- Editions explicitly ended by this event. -/
  oldEditions : List String
  /-- Other instruments supplying source provisions without asserting their termination. -/
  sourceEditions : List String := []
  newEditions : List String
  changes : List Change
  deriving Repr, DecidableEq

def Event.successors (event : Event) (p : TextPosition) : List TextPosition :=
  (event.changes.filter (fun c => c.before.contains p)).flatMap Change.after

/-- Reverse lookup along the same explicit provision changes. -/
def Event.predecessors (event : Event) (p : TextPosition) : List TextPosition :=
  (event.changes.filter (fun c => c.after.contains p)).flatMap Change.before

theorem predecessor_iff_successor (event : Event) (old new : TextPosition) :
    old ∈ event.predecessors new ↔ new ∈ event.successors old := by
  simp only [Event.predecessors, Event.successors, List.mem_flatMap,
    List.mem_filter, List.contains_iff_mem]
  constructor <;> rintro ⟨change, ⟨present, matched⟩, linked⟩ <;>
    exact ⟨change, ⟨present, linked⟩, matched⟩

/-- Unlike the legacy list lookup, a missing source and an explicit removal have
different results. Existing callers of `successors` retain the flattened list. -/
def Event.successors? (event : Event) (source : TextPosition) : Option (List TextPosition) :=
  match event.changes.filter (fun c => c.before.contains source) with
  | [] => none
  | c :: cs => some (c.after ++ cs.flatMap Change.after)

theorem successors?_agrees (event : Event) (p : TextPosition) :
    (event.successors? p).getD [] = event.successors p := by
  unfold Event.successors? Event.successors
  cases event.changes.filter (fun c => c.before.contains p) <;> rfl

theorem recorded_removal (event : Event) (p : TextPosition) (c : Change)
    (h : event.changes.filter (fun row => row.before.contains p) = [c]) (removed : c.after = []) :
    event.successors? p = some [] := by
  unfold Event.successors?
  rw [h]
  simp [removed]

/-- An unrecorded destination is unknown. A recorded insertion has a known empty origin list. -/
def Event.origins? (event : Event) (target : TextPosition) : Option (List TextPosition) :=
  match event.changes.filter (fun c => c.after.contains target) with
  | [] => none
  | c :: cs => some (c.before ++ cs.flatMap Change.before)

/-- A unique result is an edition of the requested law that was in force that day. -/
theorem unique_sound {vs : List Version} {law : String} {day : Day} {v : Version}
    (h : lookup vs law day = .unique v) :
    v ∈ vs ∧ v.instrument = law ∧ v.stateAt day = .inForce := by
  let known := vs.filter (·.instrument == law)
  have hf : known.filter (fun row => row.stateAt day == .inForce) = [v] := by
    simp only [lookup] at h
    split at h
    · rename_i w he
      cases h
      exact he
    · split at h <;> contradiction
    · contradiction
  have hm : v ∈ known.filter (fun row => row.stateAt day == .inForce) := by rw [hf]; simp
  obtain ⟨hk, hs⟩ := List.mem_filter.mp hm
  obtain ⟨hv, hl⟩ := List.mem_filter.mp hk
  exact ⟨hv, beq_iff_eq.mp hl, beq_iff_eq.mp hs⟩

/-- A single matching input row suffices, independent of the order of all unrelated rows. -/
theorem unique_of_singleton {vs : List Version} {law : String} {day : Day} {v : Version}
    (h : (vs.filter (·.instrument == law)).filter (fun row => row.stateAt day == .inForce) = [v]) :
    lookup vs law day = .unique v := by simp [lookup, h]

/-- An arc requires an explicit source and destination in the same recorded change. -/
theorem successor_iff (event : Event) (p q : TextPosition) :
    q ∈ event.successors p ↔ ∃ change ∈ event.changes, p ∈ change.before ∧ q ∈ change.after := by
  simp only [Event.successors, List.mem_flatMap, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨c, ⟨hc, hp⟩, hq⟩
    exact ⟨c, hc, hp, hq⟩
  · rintro ⟨c, hc, hp, hq⟩
    exact ⟨c, ⟨hc, hp⟩, hq⟩

/-- Projecting the evidence-aware query gives the original predecessor list. -/
theorem origins?_agrees (event : Event) (p : TextPosition) :
    (event.origins? p).getD [] = event.predecessors p := by
  unfold Event.origins? Event.predecessors
  cases event.changes.filter (fun c => c.after.contains p) <;> rfl

theorem successor_iff_origin (event : Event) (p q : TextPosition) :
    q ∈ event.successors p ↔ p ∈ (event.origins? q).getD [] := by
  rw [origins?_agrees]
  exact (predecessor_iff_successor event p q).symm

/-- The end date is excluded from a nonempty historical version interval. -/
theorem end_date_excluded (v : Version) (day : Day) (reason : EndReason)
    (h : v.ending = some (day, reason)) (hstart : v.firstDay ≤ day) :
    v.stateAt day = .ended reason := by
  simp [Version.stateAt, h, Nat.not_lt.mpr hstart]

/-- 合成法典化回归：一个原法律明示废止、另一行政法规继续有效；
两者的条文都可以成为新法典明示登记的多个条文前身。不表示任何真实法律沿革。 -/
example :
    let lawA : Version := ⟨"synthetic-law", "synthetic-law-v1", "digest-a", 1, some (3,.repealed)⟩
    let regulationB : Version := ⟨"synthetic-regulation", "synthetic-reg-v1", "digest-b", 2, none⟩
    let code : Version := ⟨"synthetic-code", "synthetic-code-v1", "digest-c", 3, none⟩
    let a := lawA.position ⟨1,0⟩ [1]
    let b := regulationB.position ⟨1,0⟩ [1]
    let combined := code.position ⟨10,0⟩ [1]
    let next := code.position ⟨11,0⟩ [1]
    let event : Event :=
      { id := "synthetic-codification", kind := .codification, decided := 2, effective := 3
        source := "synthetic fixture, not legal evidence"
        oldEditions := [lawA.corpusId]
        sourceEditions := [regulationB.corpusId]
        newEditions := [code.corpusId]
        changes := [⟨[a,b], [combined,next]⟩] }
    lookup [lawA, regulationB, code] "synthetic-law" 2 = .unique lawA ∧
    lookup [lawA, regulationB, code] "synthetic-regulation" 3 = .unique regulationB ∧
    lookup [lawA, regulationB, code] "synthetic-code" 3 = .unique code ∧
    event.origins? combined = some [a,b] ∧
    event.successors? b = some [combined,next] ∧
    event.origins? (code.position ⟨1,0⟩ [1]) = none := by decide

end CnLaw.Edition
