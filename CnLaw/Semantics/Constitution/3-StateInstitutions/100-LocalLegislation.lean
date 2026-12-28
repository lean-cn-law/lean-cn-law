import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«097-LocalDeputyElections»

/-! # 地方性法规的制定、备案和批准 -/
namespace CnLaw.Semantics.Constitution.LocalLegislation
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.LocalCongressStatus

open CnLaw.Semantics.Constitution.CongressStatus
open CnLaw.Semantics.Constitution.LocalDeputyElections

formalized_article article100
  retained_from .enacted1982
  source 100
  where
  | S provinceLegislation source "1"
    -- AI 层级原文：句子｜省、直辖市的人民代表大会和它们的常务委员会，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规，报全国人民代表大会常务委员会备案。
    | NOUN  -- AI 层级原文：名词短语｜省、直辖市的人民代表大会和它们的常务委员会
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜省、直辖市的
        | NOUN as areas  -- AI 层级原文：名词短语｜省、直辖市
          | NOUN "省" => model province := divisionOutline.kindProvince => { explanation := "沿用第三十条的省类别。" }
          | PUNCT "、"
          | NOUN "直辖市" .conj =>
              use_term divisionOutline.municipalityTerm as municipality =>
                { explanation := "沿用第三十条的直辖市类别。" }
        | PART "的", { explanation := "限定人大，也限定其常委会的所属。", value := .term provinceLegislation.congress }
      | NOUN  -- AI 层级原文：名词短语｜人民代表大会和它们的常务委员会
        | NOUN "人民代表大会" => model congress := ordinaryLocal.congress => { explanation := "制定机关之一。" }
        | CCONJ "和"
        | NOUN .conj  -- AI 层级原文：名词短语｜它们的常务委员会
          | PRON "它们的" => model owners := provinceLegislation.congress => { explanation := "回指本款各人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "制定机关也可以是该人大常委会。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在不同宪法、法律、行政法规相抵触的前提下
        | ADP "在", { explanation := "引出制定前提。", value := .term provinceLegislation.premise }
        | VERB  -- AI 层级原文：动词短语｜不同宪法、法律、行政法规相抵触
          | ADV "不" => model negate := Bool.not => { explanation := "否定抵触，缺证不等于不抵触。" }
          | ADP "同", { explanation := "引出比较对象。", value := .term provinceLegislation.conflict }
          | NOUN as standards  -- AI 层级原文：名词短语｜宪法、法律、行政法规
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "比较基准。" }
            | PUNCT "、"
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm as law =>
                  { explanation := "不得抵触法律。" }
            | PUNCT "、"
            | NOUN "行政法规" .conj => use_term constitutionalSupremacy.administrativeRegulationTerm as admin =>
                { explanation := "行政法规与法律分列。" }
          | VERB "相抵触" =>
              model conflict := constitutionalSupremacy.conflict =>
                { explanation := "逐项核实抵触事实。" }
        | NOUN "的前提下" =>
            model premise : ObjectId := ⟨"cn.condition.nonConflict"⟩ =>
              { explanation := "前提不等于施行手续。" }
      | PUNCT "，"
      | AUX "可以" => model discretion := (.permission : NKind) => { explanation := "制定许可，不证明已制定。" }
      | VERB "制定" =>
          model enact : ObjectId := ⟨"cn.action.enactLocalRegulation"⟩ =>
            { explanation := "制定地方性法规。" }
      | NOUN "地方性法规" => use_term constitutionalSupremacy.localRegulationTerm as instrument =>
          { explanation := "本款制定的文种。" }
      , { formalization := fun node =>
          model nonConflictAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) actor territory draft standard =>
              if provinceLegislation.standards.contains standard then
                (facts.answer provinceLegislation.conflict [(⟨"role.author"⟩, actor), (⟨"role.place"⟩, territory),
                  (⟨"role.draft"⟩, draft), (⟨"role.standard"⟩, standard)]).map provinceLegislation.negate
              else none) => node }
    | PUNCT "，"
    | VERB .conj  -- AI 层级原文：动词短语｜报全国人民代表大会常务委员会备案
      | VERB "报" =>
          model submit : ObjectId := ⟨"cn.action.submitLocalRegulation"⟩ =>
            { explanation := "须区分报送目的与接收机关。" }
      | PROPN "全国人民代表大会常务委员会" =>
          use_term standing.npcscTerm =>
            model recipient := CnLaw.Semantics.OrganizationAuthority.npcscOrgId =>
              { explanation := "备案机关。" }
      | VERB "备案" => model file : ObjectId := ⟨"cn.action.fileForRecord"⟩ => { explanation := "备案不等同批准。" }
      , { formalization := fun node =>
          model procedure :=
            (fun (area : ObjectId) (actor : ObjectRef ⊕ ObjectId) =>
              if provinceLegislation.areas.contains area &&
                 [Sum.inl provinceLegislation.congress, Sum.inr provinceLegislation.committee].contains actor then
                some (provinceLegislation.discretion, provinceLegislation.enact, provinceLegislation.instrument,
                  provinceLegislation.submit, provinceLegislation.recipient, provinceLegislation.file)
              else none) => node }
    | PUNCT "。"

  | S cityLegislation source "2" retained_from .amended2018
    -- AI 层级原文：句子｜设区的市的人民代表大会和它们的常务委员会，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以依照法律规定制定地方性法规，报本省、自治区人民代表大会常务委员会批准后施行。
    | NOUN  -- AI 层级原文：名词短语｜设区的市的人民代表大会和它们的常务委员会
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜设区的市的
        | NOUN as eligibleCity
          | VERB .adjunction .acl
            | VERB "设" => model partition := localElection.partition => { explanation := "设区须按实际证据确认。" }
            | NOUN "区" .obj => model districts := localElection.districts => { explanation := "市所设的区。" }
            | PART "的", { explanation := "只限定本款所指的市。" }
          | NOUN "市" => model city := localElection.city => { explanation := "保留实际设区限定，不能仅凭市名识别。" }
        | PART "的", { explanation := "限定人大，也限定其常委会的所属。", value := .term cityLegislation.congress }
      | NOUN  -- AI 层级原文：名词短语｜人民代表大会和它们的常务委员会
        | NOUN "人民代表大会" => model congress := ordinaryLocal.congress => { explanation := "制定机关之一。" }
        | CCONJ "和"
        | NOUN .conj  -- AI 层级原文：名词短语｜它们的常务委员会
          | PRON "它们的" => model owners := cityLegislation.congress => { explanation := "回指本款各人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "制定机关也可以是该人大常委会。" }
    | PUNCT "，"
    | VERB
      -- AI 层级原文：动词短语｜在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以依照法律规定制定地方性法规
      | ADP .adjunction
        -- AI 层级原文：介词短语·修饰｜在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下
        | ADP "在", { explanation := "引出制定前提。", value := .term cityLegislation.premise }
        | VERB  -- AI 层级原文：动词短语｜不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触
          | ADV "不" => model negate := Bool.not => { explanation := "否定抵触，缺证不等于不抵触。" }
          | ADP "同", { explanation := "引出比较对象。", value := .term cityLegislation.conflict }
          | NOUN as standards  -- AI 层级原文：名词短语｜宪法、法律、行政法规和本省、自治区的地方性法规
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "比较基准。" }
            | PUNCT "、"
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm as law =>
                  { explanation := "不得抵触法律。" }
            | PUNCT "、"
            | NOUN "行政法规" .conj => use_term constitutionalSupremacy.administrativeRegulationTerm as admin =>
                { explanation := "行政法规与法律分列。" }
            | CCONJ "和"
            | NOUN .conj  -- AI 层级原文：名词短语｜本省、自治区的地方性法规
              | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜本省、自治区的
                | DET "本" =>
                    model own : ObjectId := ⟨"cn.scope.ownProvinceOrRegion"⟩ =>
                      { explanation := "限本市所属的省或自治区。" }
                | NOUN as superiors  -- AI 层级原文：名词短语｜省、自治区
                  | NOUN "省" => model province := divisionOutline.kindProvince => { explanation := "本省。" }
                  | PUNCT "、"
                  | NOUN "自治区" .conj =>
                      use_term divisionOutline.autonomousRegionTerm as region =>
                        { explanation := "本自治区。" }
                | PART "的", { explanation := "限定比较基准的制定区域。", value := .term cityLegislation.own }
              | NOUN "地方性法规" => use_term constitutionalSupremacy.localRegulationTerm as superiorLaw =>
                  { explanation := "上级地方性法规。" }
          | VERB "相抵触" =>
              model conflict := constitutionalSupremacy.conflict =>
                { explanation := "逐项核实抵触事实。" }
        | NOUN "的前提下" =>
            model premise : ObjectId := ⟨"cn.condition.nonConflict"⟩ =>
              { explanation := "前提不等于施行手续。" }
      | PUNCT "，"
      | AUX "可以" => model discretion := (.permission : NKind) => { explanation := "制定许可，不证明已制定。" }
      | ADP "依照法律规定" .obl =>
          model basis := constitutionalSupremacy.nationalLaw =>
            { explanation := "本款另要求法律依据。" }
      | VERB "制定" =>
          model enact : ObjectId := ⟨"cn.action.enactLocalRegulation"⟩ =>
            { explanation := "制定地方性法规。" }
      | NOUN "地方性法规" => use_term constitutionalSupremacy.localRegulationTerm as instrument =>
          { explanation := "本款制定的文种。" }
      , { formalization := fun node =>
          model nonConflictAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) actor territory draft standard
              (superior : Option (ObjectId × ObjectId)) =>
              if cityLegislation.standards.any (fun entry => entry.1 == standard &&
                  match superior with
                  | none => entry.2.isEmpty
                  | some (kind, _) => entry.2.head? == some cityLegislation.own && (entry.2.drop 1).contains kind) then
                (facts.answer cityLegislation.conflict ([(⟨"role.author"⟩, actor), (⟨"role.place"⟩, territory),
                  (⟨"role.draft"⟩, draft), (⟨"role.standard"⟩, standard)] ++
                  match superior with
                  | none => []
                  | some (kind, regionId) => [(cityLegislation.own, regionId), (⟨"role.regionKind"⟩, kind)])).map cityLegislation.negate
              else none) => node }
    | PUNCT "，"
    | VERB .conj  -- AI 层级原文：动词短语｜报本省、自治区人民代表大会常务委员会批准后施行
      | VERB "报" =>
          model submit : ObjectId := ⟨"cn.action.submitLocalRegulation"⟩ =>
            { explanation := "须区分报送目的与接收机关。" }
      | NOUN  -- AI 层级原文：名词短语｜本省、自治区人民代表大会常务委员会
        | DET "本" => model home := cityLegislation.own => { explanation := "本市所属区域。" }
        | NOUN as receivingAreas  -- AI 层级原文：名词短语｜省、自治区
          | NOUN "省" =>
              model receivingProvince := divisionOutline.kindProvince =>
                { explanation := "由省人大常委会批准。" }
          | PUNCT "、"
          | NOUN "自治区" .conj =>
              use_term divisionOutline.autonomousRegionTerm as receivingRegion =>
                { explanation := "由自治区人大常委会批准。" }
        | NOUN "人民代表大会" => model parentBody := ordinaryLocal.congress => { explanation := "接收机关的所属人大。" }
        | NOUN "常务委员会" =>
            use_term localStanding.localCommitteeTerm as recipient =>
              { explanation := "须核上级而非制定方的常委会。" }
      | VERB "批准" => model approval := powers.approvePlan => { explanation := "批准不能由备案代替。" }
      | ADP "后" => model after : ObjectId := ⟨"relation.time.after"⟩ => { explanation := "施行在批准之后。" }
      | VERB "施行" =>
          model implement : ObjectId := ⟨"cn.action.bringIntoEffect"⟩ =>
            { explanation := "获准不表示已施行。" }
    | PUNCT "。"


end CnLaw.Semantics.Constitution.LocalLegislation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«100-LocalLegislation»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalLegislation
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article100.reviewProjection.get.sentences
  rows.length == 7 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_216.rules.map (·.kind) == [.permission] && i_217.rules.map (·.kind) == [.permission] &&
    rows.all fun r =>
      let rules := if r.source.provision.paragraph == "1" then i_216.rules else i_217.rules
      String.join (rules.map (·.quote)) == String.join r.tree.tokens
#guard
  let dates := [CnLaw.Semantics.Constitution.Edition.enacted1982, .amended1988, .amended1993,
    .amended1999, .amended2004, .amended2018]
  dates.filter (fun e => (cityLegislation.modelAt e).isSome) == [.amended2018] &&
    dates.all (fun e => (provinceLegislation.modelAt e).isSome)
-- The actual selected nominal carries its own relative predicate. The
-- caller observes that predicate; the law does not supply a boolean fact.
private def qualification100 (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding)
    (area : ObjectId) (district : Option Bool) : Option CnLaw.Organization.FactStatus := do
  let [member] ← tree.nominalMembersFor? ``cityLegislation.eligibleCity | none
  let .ok plan := member.prepareQualification tree | none
  let [.predication group] := plan.observations | none
  let [frame] := group.predicates | none
  guard (frame.predicate == some cityLegislation.partition &&
    frame.membersAt? .obj == some [cityLegislation.districts])
  let facts := QualifiedNominalSelectionCase.forObservedPredicate area
    cityLegislation.partition cityLegislation.districts .obj
    ((district.map CnLaw.Organization.FactStatus.ofBool).getD .undetermined)
  return (facts.assessPrepared plan).status

private def citySource100 (edition : CnLaw.Semantics.Constitution.Edition) : Option NativeSentenceSource := do
  let [source] := (article100.nativeSourcesAt edition).filter
    (·.reading.source.provision.paragraph == "2") | none
  return source

-- Read a named occurrence from this exact selected tree. Its value and
-- category come from the same native source binding used by other queries.
private def selectedBinding100 (tree : ClauseTree CnLaw.LegalModel.ReviewTypeBinding)
    (field : Lean.Name) : Option (SourceBinding (Option ObjectId)) := do
  let some (path,node) := tree.fieldOccurrence? field | none
  sourceBindingOfNamed path field node.value

-- This is a caller-side projection of the selected legal source (not a
-- second authored rule). The existing qualified-nominal evaluator selects
-- an eligible city before the actual actor and parent-area fields are used.
private def cityProcedure100 (source : NativeSentenceSource)
    (edition : CnLaw.Semantics.Constitution.Edition)
    (area : ObjectId) (district : Option Bool) (actor : ObjectRef ⊕ ObjectId) (parent : ObjectId) := do
  let selected ← cityLegislation.modelAt edition
  guard (source.hasSelectedProvision && source.tree.matchesReading source.reading &&
    source.reading.source == selected.reading.source)
  guard (source.tree.nominalFrameFor? ``cityLegislation.eligibleCity == some selected.expected.eligibleCity)
  let status ← qualification100 source.tree area district
  let binding := selectedBinding100 source.tree
  let congress ← (binding ``cityLegislation.congress).bind (·.reference?)
  let committee ← (binding ``cityLegislation.committee).bind (·.value)
  guard (status == CnLaw.Organization.FactStatus.established && selected.expected.receivingAreas.contains parent &&
    [Sum.inl congress, Sum.inr committee].contains actor)
  let some (.modality discretion) := (binding ``cityLegislation.discretion).bind (·.meaning) | none
  let basis ← (binding ``cityLegislation.basis).bind (·.value)
  let enact ← (binding ``cityLegislation.enact).bind (·.value)
  let instrument ← (binding ``cityLegislation.instrument).bind (·.value)
  let submit ← (binding ``cityLegislation.submit).bind (·.value)
  let home ← (binding ``cityLegislation.home).bind (·.value)
  let recipient ← (binding ``cityLegislation.recipient).bind (·.value)
  let approval ← (binding ``cityLegislation.approval).bind (·.value)
  let after ← (binding ``cityLegislation.after).bind (·.value)
  let implement ← (binding ``cityLegislation.implement).bind (·.value)
  return (discretion, basis, enact, instrument, submit, home, parent, recipient, approval, after, implement)

#guard (citySource100 .amended2018).any fun source =>
  qualification100 source.tree divisionOutline.kindCity (some true) == some .established &&
  qualification100 source.tree divisionOutline.kindCity (some false) == some .negated &&
  qualification100 source.tree divisionOutline.kindCity none == some .undetermined &&
  qualification100 source.tree divisionOutline.kindMunicipality (some true) == some .negated &&
  (let wrong : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := source.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .acl then node.withDependency .obj else node
   source.tree.components.map (·.text) == wrong.components.map (·.text) &&
   qualification100 wrong divisionOutline.kindCity (some true) == none)

#guard
  let body : ObjectRef ⊕ ObjectId := .inl (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩)
  let committee : ObjectId := ⟨"cn.organ.localCongress.standingCommittee"⟩
  let filing := fun area organ => (provinceLegislation.procedure area organ).map fun r => r.2.2.2.2
  let consent := fun flag actor parent =>
    (citySource100 .amended2018).bind fun source =>
      (cityProcedure100 source .amended2018 divisionOutline.kindCity flag actor parent).map fun r => r.2.2.2.2.2.2.2
  let target := some (committee, (⟨"cn.action.approve"⟩ : ObjectId),
    (⟨"relation.time.after"⟩ : ObjectId), (⟨"cn.action.bringIntoEffect"⟩ : ObjectId))
  filing divisionOutline.kindProvince body == some (⟨"cn-npcsc"⟩, ⟨"cn.action.fileForRecord"⟩) &&
    filing divisionOutline.kindMunicipality (.inr committee) == filing divisionOutline.kindProvince body &&
    filing divisionOutline.kindAutonomousRegion body == none &&
    consent (some true) (.inr committee) divisionOutline.kindProvince == target &&
    consent (some true) body divisionOutline.kindAutonomousRegion == target &&
    consent none body divisionOutline.kindProvince == none &&
    consent (some false) body divisionOutline.kindProvince == none &&
    consent (some true) body divisionOutline.kindMunicipality == none &&
    consent (some true) (.inr ⟨"cn-npcsc"⟩) divisionOutline.kindProvince == none &&
    (citySource100 .amended2018).any (fun source =>
      (cityProcedure100 source .amended2018 divisionOutline.kindMunicipality (some true) body divisionOutline.kindProvince).isNone &&
      (cityProcedure100 source .enacted1982 divisionOutline.kindCity (some true) body divisionOutline.kindProvince).isNone) &&
    (article100.nativeSourcesAt .amended2018).any (fun source =>
      source.reading.source.provision.paragraph == "1" &&
      (cityProcedure100 source .amended2018 divisionOutline.kindCity (some true) body divisionOutline.kindProvince).isNone)
#guard
  let actor : ObjectId := ⟨"test.local"⟩
  let city : ObjectId := ⟨"test.city"⟩
  let regionId : ObjectId := ⟨"test.region"⟩
  let draft : ObjectId := ⟨"test.draft"⟩
  let law : ObjectId := ⟨"cn.constitution.art5.localRegulation"⟩
  let pred : ObjectId := ⟨"cn.constitution.art5.constitutionalConflict"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.author"⟩, actor), (⟨"role.place"⟩, city),
    (⟨"role.draft"⟩, draft), (⟨"role.standard"⟩, law),
    (⟨"cn.scope.ownProvinceOrRegion"⟩, regionId), (⟨"role.regionKind"⟩, divisionOutline.kindProvince)]
  let reading := cityLegislation.model.reading
  let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨draft, [], [⟨draft, pred, false, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let query := cityLegislation.nonConflictAt ⟨20201201, [⟨pred, [reading], []⟩], [row], fun _ _ => true⟩ actor city
  query draft law (some (divisionOutline.kindProvince, regionId)) == some true &&
    query draft law none == none &&
    query draft law (some (divisionOutline.kindProvince, city)) == none &&
    query draft law (some (divisionOutline.kindAutonomousRegion, regionId)) == none &&
    query city law (some (divisionOutline.kindProvince, regionId)) == none

-- The selected sentence must expose the same operations as its named nodes.
example : (provinceLegislation.modelAt .amended2018).map (·.expected.nonConflictAt) = some provinceLegislation.nonConflictAt := rfl
example : (provinceLegislation.modelAt .amended2018).map (·.expected.procedure) = some provinceLegislation.procedure := rfl
-- nonConflictAt is an independently named actual relation declaration,
-- not a member of the sentence's selected structural collection record.
#guard (citySource100 .amended2018).any fun source =>
  (cityLegislation.modelAt .amended2018).any fun model =>
    source.reading.source == model.reading.source &&
    (source.tree.fieldOccurrence? ``cityLegislation.nonConflictAt).isSome &&
    source.tree.nominalFrameFor? ``cityLegislation.eligibleCity == some model.expected.eligibleCity &&
    model.expected.eligibleCity.headBinding.value == cityLegislation.city
CNLAW-END-TESTS -/
