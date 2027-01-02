-- @audit-tag semantic-completeness
import CnLaw.Kernel.Syntax.Verification.Completeness
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw.Semantics.Constitution.Tests.Sources
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
namespace CompletenessRejections

open CnLaw.Syntax.SemanticCompleteness

edition_family for registered "fixture-completeness-errors" titled "合成拒绝语法夹具" where
  enacted ("2020-01-01", 20200101)

/-- error: at byte (some 1123): a material token cannot inherit a grammar-only relation as its model -/
#guard_msgs in
formalized_article rejectedStandalone1 retained_from .enacted2020 where
  | S rejected source 901 "1"
    | VERB
      | VERB
        | VERB "审查"
        | NOUN "单位" []
        | VERB "决定" .conj

/-- error: at byte (some 1415): expected a single typed condition predicate -/
#guard_msgs in
formalized_article rejectedStandalone2 retained_from .enacted2020 where
  | S rejected source 902 "1"
    | VERB condition
      | VERB "决定" => ClauseTree.writtenToken .VERB "决定"
      | VERB "执行" .conj => model action : ObjectId := ⟨"test.execution"⟩ => {}


end CompletenessRejections

open CnLaw.Semantics.Constitution GeneralPrinciple PersonalFreedom
open CnLaw.Syntax.SemanticCompleteness

private def articles := [article1, article2, article37]

private def foundation (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor articles).toOption
  let s ← (db.atEdition (article1.key `stateNature) e).toOption
  let parent := (← (query s `stateNature.foundationRef).toOption).cursor
  let [intro,alliance,link,base,part] ← parent.children | none
  guard ([intro,alliance,link,base,part].map Cursor.spelling == ["以","工农联盟","为","基础","的"])
  guard ((directToken parent 0 .ADP "以").map Cursor.id == some intro.id &&
    (directToken parent 0 .ADP "为").isNone &&
    (directToken parent 2 .VERB "以").isNone &&
    (directToken parent 2 .VERB "为").map Cursor.id == some link.id &&
    (directToken parent 2 .VERB "的").isNone &&
    (directToken parent 5 .VERB "为").isNone)
  let .branch n := alliance.node.row.shape | none
  let rows := s.record.tree.rows
  let changed := (rows.set alliance.id { alliance.node.row with shape := .branch (n+1) }).set
    parent.id { parent.node.row with shape := .branch 4 }
  let moved ← certify changed
  let newParent ← moved.index.nodes[parent.id]?
  let old ← (db.atEdition (article1.key `stateNature) .enacted1982).toOption
  return moved.index.text == s.record.tree.index.text &&
    !newParent.children.contains intro.id &&
    !validate s s.record.site changed && !validate s s.record.site [] &&
    (e == .enacted1982 || !validate s old.record.site old.record.tree.rows)

#guard HistoricalCorpus.supportedEditions.all fun e => foundation e == some true

private def decisionInputs (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor articles).toOption
  let s ← (db.atEdition (article37.key `arrestProtection) e).toOption
  let root ← (query s `arrestProtection).toOption
  let a ← inputLeaf root `arrestProtection.procuratorateDecision
  let b ← inputLeaf root `arrestProtection.courtDecision
  guard (a.id < b.id && a.spelling == "决定" && b.spelling == a.spelling)
  let swapped := (s.record.tree.rows.set a.id { a.node.row with input := b.node.row.input }).set
    b.id { b.node.row with input := a.node.row.input }
  let wrong ← certify swapped
  let keys := swapped.filterMap (·.input)
  return wrong.index.text == s.record.tree.index.text &&
    keys.count `arrestProtection.procuratorateDecision == 1 &&
    keys.count `arrestProtection.courtDecision == 1 &&
    (wrong.index.nodes[a.id]?.bind (·.row.input)) == some `arrestProtection.courtDecision &&
    !validate s s.record.site swapped

#guard HistoricalCorpus.supportedEditions.all fun e => decisionInputs e == some true

private def conduct (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor articles).toOption
  let s ← (db.atEdition (article37.key `prohibitDetentionAndSearch) e).toOption
  let liberty ← (query s `prohibitDetentionAndSearch.libertyScopeTest).toOption
  let search ← (query s `prohibitDetentionAndSearch.searchScope).toOption
  let acts := [`prohibitDetentionAndSearch.detentionAction,
    `prohibitDetentionAndSearch.deprivationAction, `prohibitDetentionAndSearch.restrictionAction]
  let body := `prohibitDetentionAndSearch.searchAction
  let leaves ← acts.mapM (inputLeaf liberty)
  let last ← inputLeaf search body
  guard (leaves.map Cursor.spelling == ["拘禁","剥夺","限制"] && last.spelling == "搜查" &&
    (inputLeaf liberty body).isNone && (inputLeaf search `prohibitDetentionAndSearch.detentionAction).isNone)
  let first ← (interpret liberty).toOption
  let second ← (interpret search).toOption
  guard (first.inputs == [`prohibitDetentionAndSearch.unlawfulDetention,acts[0]!,
    `prohibitDetentionAndSearch.otherMeans,`prohibitDetentionAndSearch.unlawfulOther,acts[1]!,acts[2]!] &&
    second.inputs == [`prohibitDetentionAndSearch.unlawfulSearch,body])
  let baseline : Facts := fun key =>
    if (body :: acts).contains key then .negated else .established
  let output := fun facts => (first.evaluate facts, second.evaluate facts)
  let probes : List (EvidenceProbe Lean.Name (FactStatus × FactStatus)) :=
    (acts.map fun key => ⟨key,(.established,.negated),(.negated,.negated),(.undetermined,.negated)⟩) ++
    [⟨body,(.negated,.established),(.negated,.negated),(.negated,.undetermined)⟩]
  return ignoredInputs output baseline probes == [] &&
    ignoredInputs (fun f => output (fun k => if k == body then .negated else f k))
      baseline probes == [body]

#guard HistoricalCorpus.supportedEditions.all fun e => conduct e == some true

private def management (e : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor articles).toOption
  let s ← (db.atEdition (article2.key `publicManagement) e).toOption
  let clause ← (query s `publicManagement).toOption
  let scope ← (query s `publicManagement.management).toOption
  let acts ← (query s `publicManagement.actions).toOption
  let [basis,_,channels,_,coordination] ← scope.cursor.children | none
  let keys := [`publicManagement.legalBasis,`publicManagement.channels]
  let leaves ← keys.mapM (inputLeaf clause)
  let parts := [basis,channels]
  guard (coordination.id == acts.id && scope.cursor.modality == some .right &&
    (parts.zip leaves).all fun (part,leaf) =>
      part.node.row.grammar.adjunction && part.node.start ≤ leaf.id && leaf.id < part.id)
  let plan ← (interpret scope).toOption
  guard (plan.inputs == keys)
  let branches := (← coordination.children).filter (·.node.row.grammar.category == .lex .VERB)
  let expected := [`publicManagement.stateAffairs,`publicManagement.economyCulture,
    `publicManagement.socialAffairs]
  guard (branches.length == expected.length)
  let probes : List (EvidenceProbe Lean.Name FactStatus) :=
    keys.map fun key => ⟨key,.established,.negated,.undetermined⟩
  for (branch,matter) in branches.zip expected do
    let [action,domain] ← branch.children | none
    let field ← (query s matter).toOption
    guard (action.spelling == "管理" && domain.node.start ≤ field.id && field.id ≤ domain.id)
    let frame ← action.predication.toOption
    let [target] ← frame.targets.toOption | none
    guard (target.member.id == domain.id && target.modifiers.map Cursor.id == parts.map Cursor.id)
    let run := fun (facts : Facts) => target.evaluate .established fun modifier verb object =>
      if verb.id == action.id && object.id == domain.id then
        (modifier.node.row.input.map facts).getD .undetermined
      else .undetermined
    guard (ignoredInputs run (fun _ => .established) probes == [])
    let ignored := `publicManagement.legalBasis
    guard (ignoredInputs (fun f => run (fun k => if k == ignored then .established else f k))
      (fun _ => .established) probes == [ignored])
  return true

#guard HistoricalCorpus.supportedEditions.all fun e => management e == some true
