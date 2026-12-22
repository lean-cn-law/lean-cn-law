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
  -- AI 层级原文：句子｜省、直辖市的人民代表大会和它们的常务委员会，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规，报全国人民代表大会常务委员会备案。
  | S provinceLegislation source "1"
    -- AI 层级原文：名词短语｜省、直辖市的人民代表大会和它们的常务委员会
    | NOUN
      -- AI 层级原文：名词短语·修饰｜省、直辖市的
      | NOUN .adjunction
        -- AI 层级原文：名词短语｜省、直辖市
        | NOUN collect areas
          | NOUN "省" =>
              model province := divisionOutline.kindProvince =>
                { explanation := "沿用第三十条的省类别。" }
          | PUNCT "、"
          | NOUN "直辖市" .conj =>
              use_term divisionOutline.municipalityTerm as municipality =>
                { explanation := "沿用第三十条的直辖市类别。" }
        | PART "的", { explanation := "限定人大，也限定其常委会的所属。", value := .term provinceLegislation.congress }
      -- AI 层级原文：名词短语｜人民代表大会和它们的常务委员会
      | NOUN
        | NOUN "人民代表大会" =>
            model congress := ordinaryLocal.congress =>
              { explanation := "制定机关之一。" }
        | CCONJ "和"
        -- AI 层级原文：名词短语｜它们的常务委员会
        | NOUN .conj
          | PRON "它们的" =>
              model owners := provinceLegislation.congress =>
                { explanation := "回指本款各人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "制定机关也可以是该人大常委会。" }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规
    | VERB
      -- AI 层级原文：介词短语·修饰｜在不同宪法、法律、行政法规相抵触的前提下
      | ADP .adjunction
        | ADP "在", { explanation := "引出制定前提。", value := .term provinceLegislation.premise }
        -- AI 层级原文：动词短语｜不同宪法、法律、行政法规相抵触
        | VERB
          | ADV "不" =>
              model negate := Bool.not =>
                { explanation := "否定抵触，缺证不等于不抵触。" }
          | ADP "同", { explanation := "引出比较对象。", value := .term provinceLegislation.conflict }
          -- AI 层级原文：名词短语｜宪法、法律、行政法规
          | NOUN collect standards
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "比较基准。" }
            | PUNCT "、"
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm as law =>
                  { explanation := "不得抵触法律。" }
            | PUNCT "、"
            | NOUN "行政法规" .conj =>
                use_term constitutionalSupremacy.administrativeRegulationTerm =>
                  model admin := constitutionalSupremacy.administrativeRegulation =>
                    { explanation := "行政法规与法律分列。" }
          | VERB "相抵触" =>
              model conflict := constitutionalSupremacy.conflict =>
                { explanation := "逐项核实抵触事实。" }
        | NOUN "的前提下" =>
            model premise : ObjectId := ⟨"cn.condition.nonConflict"⟩ =>
              { explanation := "前提不等于施行手续。" }
      | PUNCT "，"
      | AUX "可以" =>
          model discretion := (.permission : NKind) =>
            { explanation := "制定许可，不证明已制定。" }
      | VERB "制定" =>
          model enact : ObjectId := ⟨"cn.action.enactLocalRegulation"⟩ =>
            { explanation := "制定地方性法规。" }
      | NOUN "地方性法规" =>
          use_term constitutionalSupremacy.localRegulationTerm =>
            model instrument := constitutionalSupremacy.localRegulation =>
              { explanation := "本款制定的文种。" }
      , { formalization := fun node =>
          model root_field nonConflictAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) actor territory draft standard =>
              if provinceLegislation.standards.contains standard then
                (facts.answer provinceLegislation.conflict [(⟨"role.author"⟩, actor), (⟨"role.place"⟩, territory),
                  (⟨"role.draft"⟩, draft), (⟨"role.standard"⟩, standard)]).map provinceLegislation.negate
              else none) => node }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜报全国人民代表大会常务委员会备案
    | VERB .conj
      | VERB "报" =>
          model submit : ObjectId := ⟨"cn.action.submitLocalRegulation"⟩ =>
            { explanation := "须区分报送目的与接收机关。" }
      | PROPN "全国人民代表大会常务委员会" =>
          use_term standing.npcscTerm =>
            model recipient := standing.committeeInstitution.id =>
              { explanation := "备案机关。" }
      | VERB "备案" =>
          model file : ObjectId := ⟨"cn.action.fileForRecord"⟩ =>
            { explanation := "备案不等同批准。" }
      , { formalization := fun node =>
          model root_field procedure :=
            (fun (area actor : ObjectId) =>
              if provinceLegislation.areas.contains area &&
                 [ObjectId.ofString provinceLegislation.congress.key, provinceLegislation.committee].contains actor then
                some (provinceLegislation.discretion, provinceLegislation.enact, provinceLegislation.instrument,
                  provinceLegislation.submit, provinceLegislation.recipient, provinceLegislation.file)
              else none) => node }
    | PUNCT "。"

  -- AI 层级原文：句子｜设区的市的人民代表大会和它们的常务委员会，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以依照法律规定制定地方性法规，报本省、自治区人民代表大会常务委员会批准后施行。
  | S cityLegislation source "2" retained_from .amended2018
    -- AI 层级原文：名词短语｜设区的市的人民代表大会和它们的常务委员会
    | NOUN
      -- AI 层级原文：名词短语·修饰｜设区的市的
      | NOUN .adjunction
        | NOUN "设区的市" =>
            model city := localElection.city =>
              { explanation := "保留设区限定，不能仅凭市名识别。" }
        | PART "的", { explanation := "限定人大，也限定其常委会的所属。", value := .term cityLegislation.congress }
      -- AI 层级原文：名词短语｜人民代表大会和它们的常务委员会
      | NOUN
        | NOUN "人民代表大会" =>
            model congress := ordinaryLocal.congress =>
              { explanation := "制定机关之一。" }
        | CCONJ "和"
        -- AI 层级原文：名词短语｜它们的常务委员会
        | NOUN .conj
          | PRON "它们的" =>
              model owners := cityLegislation.congress =>
                { explanation := "回指本款各人大。" }
          | NOUN "常务委员会" =>
              use_term localStanding.localCommitteeTerm as committee =>
                { explanation := "制定机关也可以是该人大常委会。" }
    | PUNCT "，"
    -- AI 层级原文：动词短语｜在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以依照法律规定制定地方性法规
    | VERB
      -- AI 层级原文：介词短语·修饰｜在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下
      | ADP .adjunction
        | ADP "在", { explanation := "引出制定前提。", value := .term cityLegislation.premise }
        -- AI 层级原文：动词短语｜不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触
        | VERB
          | ADV "不" =>
              model negate := Bool.not =>
                { explanation := "否定抵触，缺证不等于不抵触。" }
          | ADP "同", { explanation := "引出比较对象。", value := .term cityLegislation.conflict }
          -- AI 层级原文：名词短语｜宪法、法律、行政法规和本省、自治区的地方性法规
          | NOUN collect standards
            | NOUN "宪法" =>
                use_term constitutionalSupremacy.constitutionTerm as constitution =>
                  { explanation := "比较基准。" }
            | PUNCT "、"
            | NOUN "法律" .conj =>
                use_term constitutionalSupremacy.nationalLawTerm as law =>
                  { explanation := "不得抵触法律。" }
            | PUNCT "、"
            | NOUN "行政法规" .conj =>
                use_term constitutionalSupremacy.administrativeRegulationTerm =>
                  model admin := constitutionalSupremacy.administrativeRegulation =>
                    { explanation := "行政法规与法律分列。" }
            | CCONJ "和"
            -- AI 层级原文：名词短语｜本省、自治区的地方性法规
            | NOUN .conj
              -- AI 层级原文：名词短语·修饰｜本省、自治区的
              | NOUN .adjunction
                | DET "本" =>
                    model own : ObjectId := ⟨"cn.scope.ownProvinceOrRegion"⟩ =>
                      { explanation := "限本市所属的省或自治区。" }
                -- AI 层级原文：名词短语｜省、自治区
                | NOUN collect superiors
                  | NOUN "省" =>
                      model province := divisionOutline.kindProvince =>
                        { explanation := "本省。" }
                  | PUNCT "、"
                  | NOUN "自治区" .conj =>
                      use_term divisionOutline.autonomousRegionTerm as region =>
                        { explanation := "本自治区。" }
                | PART "的", { explanation := "限定比较基准的制定区域。", value := .term cityLegislation.own }
              | NOUN "地方性法规" =>
                  use_term constitutionalSupremacy.localRegulationTerm =>
                    model superiorLaw := constitutionalSupremacy.localRegulation =>
                      { explanation := "上级地方性法规。" }
          | VERB "相抵触" =>
              model conflict := constitutionalSupremacy.conflict =>
                { explanation := "逐项核实抵触事实。" }
        | NOUN "的前提下" =>
            model premise : ObjectId := ⟨"cn.condition.nonConflict"⟩ =>
              { explanation := "前提不等于施行手续。" }
      | PUNCT "，"
      | AUX "可以" =>
          model discretion := (.permission : NKind) =>
            { explanation := "制定许可，不证明已制定。" }
      | ADP "依照法律规定" .obl =>
          model basis := constitutionalSupremacy.nationalLaw =>
            { explanation := "本款另要求法律依据。" }
      | VERB "制定" =>
          model enact : ObjectId := ⟨"cn.action.enactLocalRegulation"⟩ =>
            { explanation := "制定地方性法规。" }
      | NOUN "地方性法规" =>
          use_term constitutionalSupremacy.localRegulationTerm =>
            model instrument := constitutionalSupremacy.localRegulation =>
              { explanation := "本款制定的文种。" }
      , { formalization := fun node =>
          model root_field nonConflictAt :=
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
    -- AI 层级原文：动词短语｜报本省、自治区人民代表大会常务委员会批准后施行
    | VERB .conj
      | VERB "报" =>
          model submit : ObjectId := ⟨"cn.action.submitLocalRegulation"⟩ =>
            { explanation := "须区分报送目的与接收机关。" }
      -- AI 层级原文：名词短语｜本省、自治区人民代表大会常务委员会
      | NOUN
        | DET "本" =>
            model home := cityLegislation.own =>
              { explanation := "本市所属区域。" }
        -- AI 层级原文：名词短语｜省、自治区
        | NOUN collect receivingAreas
          | NOUN "省" =>
              model receivingProvince := divisionOutline.kindProvince =>
                { explanation := "由省人大常委会批准。" }
          | PUNCT "、"
          | NOUN "自治区" .conj =>
              use_term divisionOutline.autonomousRegionTerm as receivingRegion =>
                { explanation := "由自治区人大常委会批准。" }
        | NOUN "人民代表大会" =>
            model parentBody := ordinaryLocal.congress =>
              { explanation := "接收机关的所属人大。" }
        | NOUN "常务委员会" =>
            use_term localStanding.localCommitteeTerm as recipient =>
              { explanation := "须核上级而非制定方的常委会。" }
      | VERB "批准" =>
          model approval := powers.approvePlan.id =>
            { explanation := "批准不能由备案代替。" }
      | ADP "后" =>
          model after : ObjectId := ⟨"relation.time.after"⟩ =>
            { explanation := "施行在批准之后。" }
      | VERB "施行" =>
          model implement : ObjectId := ⟨"cn.action.bringIntoEffect"⟩ =>
            { explanation := "获准不表示已施行。" }
      , { formalization := fun node =>
          model root_field procedure :=
            (fun (area : ObjectId) (districts : Option Bool) (actor parent : ObjectId) =>
              if (area, districts) == cityLegislation.city && cityLegislation.receivingAreas.contains parent &&
                [ObjectId.ofString cityLegislation.congress.key, cityLegislation.committee].contains actor then
                some (cityLegislation.discretion, cityLegislation.basis, cityLegislation.enact,
                  cityLegislation.instrument, cityLegislation.submit, cityLegislation.home, parent,
                  cityLegislation.recipient, cityLegislation.approval, cityLegislation.after, cityLegislation.implement)
              else none) => node }
    | PUNCT "。"


end CnLaw.Semantics.Constitution.LocalLegislation

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«100-LocalLegislation»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution.LocalLegislation
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article100.reviewProjection.sentences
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
#guard
  let body : ObjectId := ⟨"prc.local_people_congress"⟩
  let committee : ObjectId := ⟨"cn.organ.localCongress.standingCommittee"⟩
  let filing := fun area organ => (provinceLegislation.procedure area organ).map fun r => r.2.2.2.2
  let consent := fun flag actor parent =>
    (cityLegislation.procedure divisionOutline.kindCity flag actor parent).map fun r => r.2.2.2.2.2.2.2
  let target := some (committee, (⟨"cn.action.approve"⟩ : ObjectId),
    (⟨"relation.time.after"⟩ : ObjectId), (⟨"cn.action.bringIntoEffect"⟩ : ObjectId))
  filing divisionOutline.kindProvince body == some (⟨"cn-npcsc"⟩, ⟨"cn.action.fileForRecord"⟩) &&
    filing divisionOutline.kindMunicipality committee == filing divisionOutline.kindProvince body &&
    filing divisionOutline.kindAutonomousRegion body == none &&
    consent (some true) committee divisionOutline.kindProvince == target &&
    consent (some true) body divisionOutline.kindAutonomousRegion == target &&
    consent none body divisionOutline.kindProvince == none &&
    consent (some false) body divisionOutline.kindProvince == none &&
    consent (some true) body divisionOutline.kindMunicipality == none &&
    consent (some true) ⟨"cn-npcsc"⟩ divisionOutline.kindProvince == none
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
CNLAW-END-TESTS -/
