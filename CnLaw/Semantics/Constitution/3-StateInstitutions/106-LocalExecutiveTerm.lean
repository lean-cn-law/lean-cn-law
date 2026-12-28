import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«098-LocalCongressTerms»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»

/-! # 地方政府与本级人大每届任期相同 -/
namespace CnLaw.Semantics.Constitution.LocalExecutiveTerm
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

open CnLaw.Semantics.Constitution.CongressTerm
open CnLaw.Semantics.Constitution.LocalCongressTerms
open CnLaw.Syntax.Terminology (readAt)
open CnLaw.Semantics.Constitution.LocalPersonnel
open CnLaw.Semantics.Constitution.StateCouncilTerm

formalized_article article106
  retained_from .enacted1982
  source 106
  where

  | S correspondingTerm source "1" ({ conclusion := "两实际任期的比较。", scopeNote := "每届与本级。", value := some comparison })  -- AI 层级原文：句子｜地方各级人民政府每届任期同本级人民代表大会每届任期相同。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜地方各级人民政府每届任期
      | NOUN "地方各级人民政府" .nmod =>
          use_term localOrganization.localGovernmentTerm as government =>
            { explanation := "地方政府任期，不是个人任职年限。" }
      | DET "每届" .det => model eachGov := termLength.eachTerm => { explanation := "逐届比较。" }
      | NOUN "任期" =>
          use_term termLength.tenureTerm as govTerm =>
            { explanation := "比较年数，不推定起止日在同一天。" }
    | VERB as comparison  -- AI 层级原文：动词短语｜同本级人民代表大会每届任期相同
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同本级人民代表大会每届任期
        | ADP "同", { explanation := "引出比较基准。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜本级人民代表大会每届任期
          | NOUN .adjunction .nmod
            | NOUN "本级" .amod => model peer := executiveHeads.same => { explanation := "不能跨级借用任期。" }
            | NOUN "人民代表大会" =>
                model congress := ordinaryLocal.congress =>
                  { explanation := "沿用本级人大当版任期。" }
          | DET "每届" .det => model eachBody := termLength.eachTerm => { explanation := "不涉及连任届数。" }
          | NOUN "任期" => use_term termLength.tenureTerm as bodyTerm => { explanation := "依第九十八条当版确定。" }
      | ADJ "相同" => model equalYears := (NumericComparison.eq : NumericComparison true true) => { explanation := "以当版任期年数为准，不写死五年。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalExecutiveTerm

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.Measures
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«106-LocalExecutiveTerm»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalExecutiveTerm
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressTerms
private def measureCase (edition : CnLaw.Semantics.Constitution.Edition) (organ : ObjectRef)
    (area : ObjectId) (district : Option Bool) (years : Nat) : QualifiedMeasureComparisonCase :=
  { firstOwner := organ, sources := article98.nativeSourcesAt edition,
    qualifierRole := some .nmod,
    qualification := QualifiedNominalSelectionCase.forObservedPredicate area cityDivision.divide cityDivision.district
      .obj ((district.map CnLaw.Organization.FactStatus.ofBool).getD .undetermined),
    magnitude := years, unit := CnLaw.Semantics.ComparisonConditions.Unit.calendarYear }
private def compareAt (edition : CnLaw.Semantics.Constitution.Edition) (organ : ObjectRef)
    (area : ObjectId) (district : Option Bool) (years : Nat) : Option Bool := do
  let some query := correspondingTerm.comparison.queryAt edition | none
  (measureCase edition organ area district years).evaluate query

#guard
  let rows := article106.reviewProjection.get.sentences
  rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_228.rules.map (·.kind) == [.other] &&
    rows.all fun r => String.join r.tree.tokens == String.join (i_228.rules.map (·.quote))
#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  let query := fun e => compareAt e ordinaryLocal.government
  let city := divisionOutline.kindCity
  dates.all (fun e => query e city (some true) 5 == some true) &&
    dates.map (fun e => query e city none 5) == [none, none, some true, some true, some true, some true] &&
    dates.map (fun e => query e divisionOutline.kindCounty none 3) ==
      [some true, some true, some false, some false, some false, some false] &&
    dates.map (fun e => query e divisionOutline.kindTownship none 5) ==
      [some false, some false, some false, some false, some true, some true] &&
    query .enacted1982 city (some false) 3 == some true &&
    compareAt .amended2018 ordinaryLocal.congress city (some true) 5 == none

-- Preserve both comparison endpoints independently of the dated answer.
#guard (correspondingTerm.comparison.queryAt .enacted1982).any fun q =>
  q.value.measureComparison?.any fun relation =>
    relation.first.owner.referent == some ordinaryLocal.government &&
    relation.second.owner.referent == some ordinaryLocal.congress &&
    relation.operation.value == .eq &&
    relation.first.quantifier.source != relation.second.quantifier.source &&
    relation.first.quantity.source != relation.second.quantity.source

-- A hypothetical comparison on the source sentence never changes the default.
open CnLaw.Semantics.Constitution.LocalCongressTerms
private def fixedFive :=
  (originalFive.retainedBinding .enacted1982).get (by decide +kernel)
private def question : Terminology.QueryContext SourceMeasuredNominal (Option Bool) Nat Nat :=
  ⟨fixedFive.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
    fun rule _ district => do
      let facts := QualifiedMeasureCase.forObservedPredicate ordinaryLocal.congress divisionOutline.kindCity
        cityDivision.divide cityDivision.district .nmod .obj
        ((district.map CnLaw.Organization.FactStatus.ofBool).getD .undetermined)
      let _ ← facts.select [(originalFive.queryAt .enacted1982).map SourceQuery.tree]
      let [measure] := rule.measures | none
      return measure.magnitude.value⟩
private def changed : Terminology.Candidate SourceMeasuredNominal :=
  ⟨fixedFive.inherited.term, `different, fun _ =>
    { fixedFive.model.expected with measures := fixedFive.model.expected.measures.map fun (measure : SourceExactMeasure) =>
        { measure with magnitude := { measure.magnitude with value := 4 } } }⟩

private theorem actualBefore :
    question.evaluate (fixedFive.inherited.bind question.reading).expected 19821204 (some true) = some 5 := by
  decide +kernel

private theorem actualAfter :
    question.evaluate (changed.bind question.reading).expected 19821204 (some true) = some 4 := by
  decide +kernel

private theorem actualDifference :
    question.Distinguishes fixedFive.inherited changed 19821204 (some true) := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, ?_⟩
  rw [actualBefore, actualAfter]
  change (5 : Nat) ≠ 4
  decide

#guard
  let ask := fun day known choice =>
    fixedFive.queryUseAt question article98.sourceWindow TemporalValidity.dateClock day known choice
  ask 19821204 (some true) none == some 5 &&
    ask 19821204 (some true) (some ⟨changed, by
      exact ⟨19821204, some true, actualDifference⟩⟩) == some 4 &&
    ask 19821204 none none == none &&
    ask 20180311 (some true) none == none &&
    ask 19821204 (some true) none == some 5

-- The dated rule retains the two distinct parties and the source of the comparison.
private def termBinding := (correspondingTerm.retainedBinding .amended2004).get (by decide +kernel)
#guard
  let rule := termBinding.asRelation article106.sourceWindow TemporalValidity.dateClock ObjectRef
  let gov := rule.participants ⟨`government, fun m => ((m.measureComparison?).bind (·.first.owner.referent)).getD .unidentified⟩
  let body := rule.participants ⟨`congress, fun m => ((m.measureComparison?).bind (·.second.owner.referent)).getD .unidentified⟩
  let rows := fun day => rule.history.attributesAt (fun _ _ => true) termBinding.view.key day
  gov == ordinaryLocal.government && body == ordinaryLocal.congress && gov != body &&
    rule.history.id.1 == termBinding.model.reading.source.provision &&
    (rows 20040313).isEmpty && (rows 20040314).length == 1 &&
    (rows 20180310).length == 1 && (rows 20180311).isEmpty &&
    (rule.history.attributesAt (fun _ _ => false) termBinding.view.key 20040314).isEmpty


-- A coincidentally equal number of years does not establish a local pairing.
#guard
  let g : ObjectId := ⟨"test.executive"⟩
  let c : ObjectId := ⟨"test.assembly"⟩
  let p : ObjectId := ⟨"test.place"⟩
  let sys : ObjectId := ⟨"cn.classification.state-organ"⟩
  let area := divisionOutline.kindCounty
  let reading := termBinding.model.reading
  let basis := CnLaw.LegalModel.PropertyBasis.recorded reading.source
  let period : CnLaw.LegalModel.PropertyPeriod Nat := ⟨fun d => d < 20050101⟩
  let life := fun who => CnLaw.Objects.RelationClaims.existenceRecord who who period basis true
  let member := fun system who kind =>
    CnLaw.Objects.RelationClaims.classificationRecord who system who kind period basis true
  let same : ObjectId := ⟨"cn.relation.sameLevel"⟩
  let pair := fun (a b place : ObjectId) (ok : Bool) =>
    let roles : List (ObjectId × ObjectId) :=
      [(⟨"role.government"⟩, a), (⟨"role.congress"⟩, b), (⟨"role.place"⟩, place)]
    (⟨fun role => roles.lookup role, ⟨p, [], [⟨p, same, ok, period, basis⟩]⟩⟩ :
      CnLaw.Objects.RelationClaims.DatedClaim Nat LawSource.SourceText)
  let ask := fun day system pairs years =>
    let evidence : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
      ⟨day, [⟨same, [reading], []⟩, ⟨CnLaw.Objects.RelationClaims.classificationKey, [reading], []⟩],
        [life g, life c, life p, member system g ⟨"prc.local_people_government"⟩,
          member sys c ⟨"prc.local_people_congress"⟩, member divisionOutline.system p area] ++ pairs,
        fun _ _ => true⟩
    let query := correspondingTerm.comparison.queryAt .amended2004
    let case : DatedMeasureComparisonCase Nat :=
      { comparison := measureCase .amended2004 ordinaryLocal.government area none years,
        evidence := evidence, first := g, second := c, place := p,
        placeKind := .category divisionOutline.system area,
        firstRole := ⟨"role.government"⟩, secondRole := ⟨"role.congress"⟩,
        placeRole := ⟨"role.place"⟩ }
    match query with | some selected => case.evaluate article106.preparedWindowLookup selected | none => none
  let ok := pair g c p true
  ask 20040314 sys [ok] 5 == some true && ask 20040314 sys [ok] 3 == some false &&
    ask 20040313 sys [ok] 5 == none && ask 20050101 sys [ok] 5 == none &&
    ask 20040314 sys [] 5 == none && ask 20040314 divisionOutline.system [ok] 5 == none &&
    ask 20040314 sys [pair c g p true] 5 == none &&
    ask 20040314 sys [pair g c ⟨"test.other"⟩ true] 5 == none &&
    ask 20040314 sys [ok, pair g c p false] 5 == none

CNLAW-END-TESTS -/
