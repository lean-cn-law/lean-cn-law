import CnLawNormVerify.ArticleAlignment
import CnLawNormVerify.Adapter

/-! Mutate the independent extraction only. The checked legal record
and its projection are constructed once and reused for every mutation. -/
namespace CnLawNormVerify.CheckedSentence
open CnLaw CnLaw.Syntax.Static CnLawNormVerify.ArticleAlignment

variable {E : Type} [DecidableEq E]

/-- A test module registers a production article and an independent
review. The discovery driver checks that the first argument is the
tagged article constant, then verifies both against the same selection. -/
structure Binding (E : Type) where
  article : Article E Label Bindings
  review : Review E

def Binding.source (b : Binding E) := b.review.source

/-- A comparison carries its exact source and canonical selected occurrence.
An aspect has its own semantic contract, not a second printed position. -/
def Binding.describeWithCoverage (b : Binding E) :
    Option (Lean.Name × String × LawSource.SourceText × String × Option String × Option Nat × Bool × List (Nat × Nat)) :=
  letI := b.article.domain.equal
  match b.review.checkWithCoverage b.article with
  | .error _ => none
  | .ok (_,occurrence,spans) =>
    let (contract,address,aspect,introduction) := match b.review.scope with
      | .sentence => ("typedSentence",none,none,false)
      | .enumeration _ => ("enumeration",none,none,false)
      | .enumerationAt address .. => ("enumeration",some address.key,none,false)
      | .enumerationAspect address .. => ("enumeration",address.map (·.key),some occurrence,false)
      | .enumerationIntroduction .. => ("enumeration",none,some occurrence,true)
      | .discrepancy .. => ("discrepancy",none,none,false)
    some (b.article.symbols ++ b.review.owner, b.review.site.identity.key, b.source, contract,
      address,aspect,introduction,spans)

/-- Existing structural description without auxiliary source spans. -/
def Binding.describe (b : Binding E) :
    Option (Lean.Name × String × LawSource.SourceText × String × Option String × Option Nat × Bool) :=
  b.describeWithCoverage.map fun (owner,key,source,contract,address,occurrence,introduction,_) =>
    (owner,key,source,contract,address,occurrence,introduction)

private def scopeSourceMatches (scope : ComparisonScope) (source : LawSource.SourceText)
    (snapshot : Snapshot) : Bool :=
  match scope with
  | .enumerationAt _ child _ _ | .enumerationAspect (some _) child _ _ _ =>
    child == source && snapshot.itemSources.filter (·.provision == source.provision) == [source]
  | _ => true

private def matchesScope (scope : ComparisonScope) (source : LawSource.SourceText) (expected : Norm)
    (snapshot : Snapshot) : Option RecordEvidence := do
  let target := match scope with
    | .sentence => expected
    | .enumeration k | .enumerationAt _ _ k _ | .enumerationAspect _ _ _ k _ => { expected with kind := k }
    | .enumerationIntroduction .. => expected
    | .discrepancy k actor => { expected with kind := k, who := actor }
  -- The independent registered child index cannot be replaced by a quote.
  guard (scopeSourceMatches scope source snapshot)
  guard (compareRecord snapshot source target == .agrees)
  let [row] := quotationEvidence source snapshot | none
  guard (row.record == target)
  match scope with
  | .sentence => return { row with aspect := .typedSentence }
  | .enumeration _ | .enumerationAt .. => return { row with aspect := .enumeration }
  | .enumerationAspect .. => return row -- no full-record semantic credit from one subaspect
  | .enumerationIntroduction .. => none
  | .discrepancy _ _ =>
    guard (target != expected)
    return row

-- Some independent extractions include a separate exact lead record;
-- others only store the numbered members. In both cases the same
-- registered source boundary and all actual child records are required.
-- An explicit lead must independently agree in every Norm field.
private def compareIntroduction (source : LawSource.SourceText) (expected : Norm)
    (kind : NKind) (snapshot : Snapshot) (rows : List Norm) : Option Bool := do
  guard (!expected.who.isEmpty && !expected.what.isEmpty &&
    expected == {kind := expected.kind, who := expected.who, what := expected.what, quote := source.quotation})
  let leads := rows.filter (·.quote == source.quotation)
  let children := rows.filter (·.quote != source.quotation)
  let agreed ← introductionRecordAgreement source expected.who kind snapshot children
  match leads with
  | [] =>
    -- A child-only extraction has no separately reviewed semantic
    -- lead fields. Accept only the original exact source suffix contract.
    guard (expected.who ++ expected.what == source.quotation)
    return agreed
  | [lead] => return agreed && lead == expected
  | _ => none

private def introductionRows (source : LawSource.SourceText) (snapshot : Snapshot) : Option (List Norm) := do
  let .found rows := NormSemanticsPilot.lookup source.provision snapshot | none
  return rows

def verdict (binding : Binding E) (snapshot : Snapshot) : Result :=
  match binding.review.check binding.article with
  | .error _ => .unavailable
  | .ok expected =>
    match binding.review.scope with
    | .enumerationIntroduction _ source kind =>
      match introductionRows source snapshot >>= compareIntroduction source expected kind snapshot with
      | some true => .agrees
      | some false => .differs
      | none => .unavailable
    | .enumerationAspect _ _ _ kind _ =>
      if scopeSourceMatches binding.review.scope binding.source snapshot then
        compareRecord snapshot binding.source {expected with kind := kind}
      else .unavailable
    | _ =>
      if scopeSourceMatches binding.review.scope binding.source snapshot then
        compareRecord snapshot binding.source expected
      else .unavailable

def checkedEvidence (binding : Binding E)
    (snapshot : Snapshot) : List RecordEvidence :=
  match binding.review.check binding.article with
  | .error _ => []
  | .ok expected =>
    match binding.review.scope with
    | .discrepancy .. | .enumerationIntroduction .. => []
    | scope => (matchesScope scope binding.source expected snapshot).toList

def regressions (binding : Binding E)
    (snapshot : Snapshot) : List Bool := Id.run do
  let .ok expected := binding.review.check binding.article | return [false]
  let source := binding.source
  if let .enumerationIntroduction _ _ kind := binding.review.scope then
    let compare := fun base edit => introductionRows source base >>= fun rows =>
      compareIntroduction source expected kind base (rows.map edit)
    let base := introductionFieldRegressions (compare snapshot) ++ [
      compare {snapshot with items := []} id == none,
      compare {snapshot with items := snapshot.items ++ snapshot.items} id == none,
      compare {snapshot with edition := ""} id == none,
      compare {snapshot with itemSources := []} id == none]
    let some rows := introductionRows source snapshot | return base
    let [lead] := rows.filter (·.quote == source.quotation) | return base
    let compareRows := compareIntroduction source expected kind snapshot
    let editLead := fun (change : Norm → Norm) =>
      rows.map fun r => if r.quote == source.quotation then change r else r
    -- Direct lead fields cannot borrow agreement from their children.
    -- If the review uses separately extracted semantic wording rather
    -- than an exact source suffix, that lead evidence is mandatory.
    let direct := [
      compareRows (lead :: rows) == none,
      compareRows (editLead fun r => {r with what := ""}) == some false,
      compareRows (editLead fun r => {r with cond := ["synthetic-condition"]}) == some false,
      compareRows (editLead fun r => {r with exc := ["synthetic-exception"]}) == some false,
      compareRows (editLead fun r => {r with scope := "synthetic-scope"}) == some false,
      compareRows (editLead fun r => {r with amt := "synthetic-amount"}) == some false,
      compareRows (editLead fun r => {r with «when» := "synthetic-time"}) == some false]
    return base ++ direct ++
      (if expected.who ++ expected.what != source.quotation then
        [compareRows (rows.filter (·.quote != source.quotation)) == none]
       else [])
  let check := fun (base : Snapshot) => (matchesScope binding.review.scope source expected base).isSome
  let itemPath := match NormSemanticsPilot.lookup source.provision snapshot with
    | .foundThroughParent parent _ => parent
    | _ => source.provision.paragraph
  let edit := fun (change : Norm → Norm) =>
    { snapshot with items := snapshot.items.map fun item =>
        if item.loc.sec.articleId == source.provision.article && item.loc.path == itemPath
        then { item with rules := item.rules.map fun r =>
          if r.quote == source.quotation then change r else r }
        else item }
  return [check snapshot, !check { snapshot with items := snapshot.items ++ snapshot.items }, !check { snapshot with items := [] },
    !check { snapshot with edition := "" },
    !check (edit fun r => { r with quote := r.quote ++ "。" }),
    !check (edit fun r => { r with who := "" }),
    !check (edit fun r => { r with what := "" }),
    !check (edit fun r => { r with kind := if r.kind == .power then .duty else .power }),
    !check (edit fun r => { r with cond := ["额外条件"] }),
    !check (edit fun r => { r with exc := ["额外例外"] }),
    !check (edit fun r => { r with scope := "额外限制" }),
    !check (edit fun r => { r with amt := "额外数量" }),
    !check (edit fun r => { r with «when» := "额外时点" })] ++
    (match binding.review.scope with
    | .enumerationAt _ child _ variants | .enumerationAspect (some _) child _ _ variants =>
      let missing := snapshot.itemSources.filter (·.provision != child.provision)
      [!check {snapshot with itemSources := missing},
       !check {snapshot with itemSources := child :: snapshot.itemSources}] ++
      variants.map fun change =>
        !check (edit fun r => {r with what := change r.what})
    | .enumerationAspect none _ _ _ variants =>
      variants.map fun change => !check (edit fun r => {r with what := change r.what})
    | _ => [])

end CnLawNormVerify.CheckedSentence
