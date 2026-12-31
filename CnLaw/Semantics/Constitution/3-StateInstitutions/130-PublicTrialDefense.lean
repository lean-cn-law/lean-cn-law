import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.PublicTrialDefense
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article130
  retained_from .enacted1982
  source 125 retained_from .enacted1982 through .amended2004
  source 130 retained_from .amended2018
  where
  | S publicTrial source "1"
    | NOUN "人民法院" .nsubj => use_term courtNature.courtTerm as court
    | VERB as hearing model hearingDuty : NKind := .duty
      | VERB .adjunction .advcl condition adjudicate
        | VERB "审理" => model adjudicate : ObjectId := ⟨"cn.action.adjudicate"⟩
        | NOUN "案件" .obj => model caseType : ObjectId := ⟨"cn.category.case"⟩
      | PUNCT "，"
      | S .exception
        | ADP "除" .mark
        | NOUN condition circumstances
          | S .adjunction .acl
            | NOUN "法律" .nsubj => use_term constitutionalSupremacy.nationalLawTerm as statute
            | VERB "规定" => model basis : NormativeBasis := .sourceRequired
          | PART "的" .case
          | ADJ "特别" .amod => model special : ObjectId := ⟨"cn.constitution.specialCase"⟩
          | NOUN "情况" => model circumstances : ObjectId := ⟨"cn.constitution.statutoryException"⟩
        | ADP "外" .case
      | PUNCT "，"
      | ADV "一律" .advmod => model universal : ScopeQuantifier := .universal
      | ADV "公开" .advmod => model publicHearing : ObjectId := ⟨"cn.constitution.publicHearing"⟩
      | VERB "进行" => model conduct : ObjectId := ⟨"cn.action.conduct"⟩
      , { description := "法定特别情况排除公开义务，不等于禁止公开。" }
    | PUNCT "。"
  | S trialDefenseRight source "1"
    | NOUN "被告人" .nsubj export_term defendantTerm => model defendant : ObjectId := ⟨"cn.category.defendant"⟩
    | VERB
      | AUX "有权" .aux => model right : NKind := .right
      | VERB "获得" => model receive : ObjectId := ⟨"cn.action.receive"⟩
      | NOUN "辩护" .obj export_term defenseTerm => model legalDefense : ObjectId := ⟨"cn.action.receiveDefense"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PublicTrialDefense

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Safeguard
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«128-CourtNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«130-PublicTrialDefense»

namespace CheckArticle130
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple PublicTrialDefense
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article130] article130 | return false
  return rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 130 else 125))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,RuleOfLaw.article5,CourtNature.article128,article130]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article130.key `publicTrial) e).toOption
    let h0 ← (query s0 `publicTrial.adjudicate).toOption
    guard (h0.cursor.identity == some ⟨"cn.action.adjudicate"⟩)
    guard ((query s0 `publicTrial.notDeclared).toOption.isNone)
    let s1 ← (db.atEdition (article130.key `trialDefenseRight) e).toOption
    let h1 ← (query s1 `trialDefenseRight.legalDefense).toOption
    guard (h1.cursor.identity == some ⟨"cn.action.receiveDefense"⟩)
    guard ((query s1 `trialDefenseRight.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
-- Actual statutory exception source, exact cited provision and concrete
-- dated hearing case. The external statutes/actors below are synthetic
-- witnesses, not findings about a real court or particular real procedure.
private def statutoryExceptionControls : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,RuleOfLaw.article5,
    CourtNature.article128,article130]).toOption
  let selected ← (db.atEdition (article130.key `publicTrial) .amended2018).toOption
  let root ← (query selected `publicTrial.hearing).toOption
  let conduct ← (query selected `publicTrial.conduct).toOption
  let frame ← (conduct.cursor.predicateContentFor none).toOption
  let [exception] := (root.cursor.children.getD []).filter (·.node.row.use == .exception) | none
  let [opening,operand,closing] ← exception.children | none
  let circumstances ← (query selected `publicTrial.circumstances).toOption
  guard (opening.spelling == "除" && opening.node.row.grammar.dependency == some .mark &&
    closing.spelling == "外" && closing.node.row.grammar.dependency == some .case &&
    operand.node.start ≤ circumstances.id && circumstances.id ≤ operand.id &&
    operand.node.row.input.isSome)
  let day : Nat := 20201201
  let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.hearingCase"⟩,day⟩
  let court : ObjectId := ⟨"fixture.court"⟩
  let demand ← (frame.statutoryExceptionDemand root event court).toOption
  let .category system category := demand.holderClass | none
  let premise := demand.premiseDemand.2
  let .qualifiedCondition actor action target _ := premise.role | none
  guard (actor == court && action.identity == some ⟨"cn.action.adjudicate"⟩ &&
    target.identity == ⟨"cn.category.case"⟩ &&
    demand.matter.identity == ⟨"cn.constitution.statutoryException"⟩)
  let cited : LawSource.Provision := ⟨.registered "fixture-procedure-law","fixture-edition",.ordinary 9,"1"⟩
  let other : LawSource.Provision := {cited with article := .ordinary 10}
  let citation ← (demand.citation cited).toOption
  let unrelated ← (demand.citation other).toOption
  guard (citation.authority != unrelated.authority && citation.applicability != unrelated.applicability &&
    (demand.citation {cited with law := .pending "fixture-procedure-law" "test"}).toOption.isNone)
  let reading : CnLaw.LegalModel.ConceptReading := {
    source := selected.record.site.source
    methods := [.literal]
    conclusion := "synthetic classification evidence"
    scopeNote := "test only"
  }
  let life := CnLaw.Objects.RelationClaims.existenceRecord ⟨"fixture.life"⟩ court
    ⟨fun (_ : Nat) => true⟩ (.recorded reading.source) true
  let member := CnLaw.Objects.RelationClaims.classificationRecord ⟨"fixture.membership"⟩
    system court category ⟨fun (_ : Nat) => true⟩ (.recorded reading.source) true
  let data : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
    ⟨day,[⟨CnLaw.Objects.RelationClaims.classificationKey,[reading],[]⟩],[life,member],fun _ _ => true⟩
  let known := [(premise,FactStatus.established)]
  let answer := fun rows => (demand.evaluate articlePreparedWindows data [cited]
    (known ++ rows)).toOption.map (·.applicability)
  guard (answer [(demand.whole,.negated)] == some .established &&
    answer [(citation.authority,.established),(citation.applicability,.established)] == some .negated &&
    answer [] == some .undetermined &&
    answer [(demand.whole,.established)] == some .undetermined &&
    answer [(citation.authority,.established),(citation.applicability,.negated)] == some .undetermined &&
    answer [(demand.whole,.negated),(citation.authority,.established),(citation.applicability,.established)] == some .undetermined &&
    answer [(unrelated.authority,.established),(unrelated.applicability,.established)] == some .undetermined &&
    answer [(citation.authority,.established),({citation.applicability with
      instanceId := {event with event := ⟨"fixture.otherCase"⟩}},.established)] == some .undetermined)
  let noTrigger ← (demand.evaluate articlePreparedWindows data [cited]
    [(premise,.negated),(demand.whole,.negated)]).toOption
  let noCourt ← (demand.evaluate articlePreparedWindows {data with records := []} [cited]
    (known ++ [(demand.whole,.negated)])).toOption
  guard (noTrigger.applicability == .undetermined && noCourt.applicability == .undetermined)
  guard ((demand.evaluate articlePreparedWindows {data with instant := day+1} [cited] []).toOption.isNone)
  let earlier ← (db.atEdition (article130.key `publicTrial) .enacted1982).toOption
  let earlierRoot ← (query earlier `publicTrial.hearing).toOption
  let earlierConduct ← (query earlier `publicTrial.conduct).toOption
  let earlierFrame ← (earlierConduct.cursor.predicateContentFor none).toOption
  let earlierDemand ← (earlierFrame.statutoryExceptionDemand earlierRoot event court).toOption
  guard ((earlierDemand.evaluate articlePreparedWindows data [cited] []).toOption.isNone)
  -- The independent defense right survives every hearing exception status.
  let defense ← (db.atEdition (article130.key `trialDefenseRight) .amended2018).toOption
  let defenseRight ← (query defense `trialDefenseRight.right).toOption
  guard (defenseRight.cursor.modality == some .right)
  return true

#guard statutoryExceptionControls == some true
end CheckArticle130
CNLAW-END-TESTS -/
