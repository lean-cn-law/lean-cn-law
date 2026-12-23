import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»

/-! # 地方机关的设立与法律保留 -/
namespace CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.CongressLegislativeReservation

formalized_article article95
  retained_from .enacted1982
  source 95
  where
  | S ordinaryLocal source "1"
    -- AI 层级原文：句子｜省、直辖市、县、市、市辖区、乡、民族乡、镇设立人民代表大会和人民政府。
    | NOUN collect areas  -- AI 层级原文：名词短语｜省、直辖市、县、市、市辖区、乡、民族乡、镇
      | NOUN "省" => model province := divisionOutline.kindProvince => { explanation := "沿用第三十条的省类别。" }
      | PUNCT "、"
      | NOUN "直辖市" .conj =>
          use_term divisionOutline.municipalityTerm as municipality =>
            { explanation := "沿用第三十条的直辖市类别。" }
      | PUNCT "、"
      | NOUN "县" .conj => model county := divisionOutline.kindCounty => { explanation := "沿用第三十条的县类别。" }
      | PUNCT "、"
      | NOUN "市" .conj =>
          model city := divisionOutline.kindCity =>
            { explanation := "仅指本处未加限定的市，不推定设区情况或行政级别。" }
      | PUNCT "、"
      | NOUN "市辖区" .conj =>
          model district := cityDivision.district =>
            { explanation := "市辖的区，承接第三十条市分为区的区类。" }
      | PUNCT "、"
      | NOUN "乡" .conj => model township := divisionOutline.kindTownship => { explanation := "沿用第三十条的乡类别。" }
      | PUNCT "、"
      | NOUN "民族乡" .conj =>
          use_term divisionOutline.ethnicTownshipTerm as ethnicTownship =>
            { explanation := "列在本组，不作为自治县。" }
      | PUNCT "、"
      | NOUN "镇" .conj => model town := divisionOutline.kindTown => { explanation := "沿用第三十条的镇类别。" }
    | VERB  -- AI 层级原文：动词短语｜设立人民代表大会和人民政府
      | VERB "设立" export_term establishLocalTerm =>
          model establish : ObjectId := ⟨"cn.action.establishLocalOrgan"⟩ =>
            { explanation := "规定当地设立机关，不证明某地已经完成设立。" }
      | NOUN collect bodies  -- AI 层级原文：名词短语｜人民代表大会和人民政府
        | NOUN "人民代表大会" =>
            model congress := powerOrgans.localCongress =>
              { explanation := "本地的人大，不指全国人大。" }
        | CCONJ "和"
        | NOUN "人民政府" .conj export_term governmentTerm =>
            model government := autonomousComposition.government =>
              { explanation := "与人大并列的政府类别，不把自治地方的限定移入。" }
      , { formalization := fun node =>
          model root_field required :=
            (fun (system area : ObjectId) body =>
              system == divisionOutline.system && ordinaryLocal.areas.contains area &&
                ordinaryLocal.bodies.contains body) =>
          model establishedAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
                system area body place =>
              do
                guard (ordinaryLocal.required system area body)
                let .category organSystem kind := body | none
                facts.answer ordinaryLocal.establish [(⟨"role.place"⟩, place), (⟨"role.areaKind"⟩, area),
                  (⟨"role.organSystem"⟩, organSystem), (⟨"role.organKind"⟩, kind)]) => node }
    | PUNCT "。"

  | S localOrganization source "2"  -- AI 层级原文：句子｜地方各级人民代表大会和地方各级人民政府的组织由法律规定。
    | NOUN  -- AI 层级原文：名词短语｜地方各级人民代表大会和地方各级人民政府的组织
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜地方各级人民代表大会和地方各级人民政府的
        | NOUN collect organs  -- AI 层级原文：名词短语｜地方各级人民代表大会和地方各级人民政府
          | NOUN "地方各级人民代表大会" =>
              use_term powerOrgans.localCongressTerm as congress =>
                { explanation := "地方各级的人大，取机关类别核对组织规定。" }
          | CCONJ "和"
          | NOUN "地方各级人民政府" .conj export_term localGovernmentTerm =>
              model government := ordinaryLocal.government =>
                { explanation := "地方各级政府，与前项共同受组织规则约束。" }
        | PART "的", { explanation := "组织同时归属于两类机关。", value := .term localOrganization.organs }
      | NOUN "组织" =>
          model structureOf := reservation.organization =>
            { explanation := "机关的组织事项，不是某一组织实体，也未写工作程序。" }
    | VERB  -- AI 层级原文：动词短语｜由法律规定
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由法律
        | ADP "由", { explanation := "限定规范形式。", value := .term localOrganization.statute }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm as statute =>
              { explanation := "第五条所指法律。" }
      | VERB "规定" =>
          model prescribe := reservation.prescribe =>
            { explanation := "复用第七十八条的规定行为，不带入全国人大的组织范围。" }
      , { formalization := fun node =>
          model root_field reserved :=
            (fun body (matter form : ObjectId) =>
              localOrganization.organs.contains body && matter == localOrganization.structureOf &&
                form == localOrganization.statute) =>
          model provisionAt :=
            (fun (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day) body matter form provision =>
              do
                guard (localOrganization.reserved body matter form)
                let .category organSystem kind := body | none
                facts.answer localOrganization.prescribe [(⟨"role.provision"⟩, provision),
                  (⟨"role.organSystem"⟩, organSystem), (⟨"role.organKind"⟩, kind), (⟨"role.subject"⟩, matter)]) => node }
    | PUNCT "。"

  | S autonomousLocal source "3"  -- AI 层级原文：句子｜自治区、自治州、自治县设立自治机关。
    | NOUN collect areas  -- AI 层级原文：名词短语｜自治区、自治州、自治县
      | NOUN "自治区" =>
          use_term divisionOutline.autonomousRegionTerm as autonomousRegion =>
            { explanation := "沿用第三十条的自治区类别。" }
      | PUNCT "、"
      | NOUN "自治州" .conj =>
          use_term divisionOutline.autonomousPrefectureTerm as autonomousPrefecture =>
            { explanation := "沿用第三十条的自治州类别。" }
      | PUNCT "、"
      | NOUN "自治县" .conj =>
          use_term divisionOutline.autonomousCountyTerm as autonomousCounty =>
            { explanation := "沿用第三十条的自治县类别。" }
    | VERB  -- AI 层级原文：动词短语｜设立自治机关
      | VERB "设立" =>
          use_term ordinaryLocal.establishLocalTerm as establish =>
            { explanation := "自治机关的设立，与一般地方机关的设立分开核对。" }
      | NOUN "自治机关" =>
          use_term regionalAutonomy.autonomousOrganTerm as organ =>
              { explanation := "自治机关的具体组成另见第一百一十二条。" }
      , { formalization := fun node =>
          model required :=
            (fun (system area : ObjectId) (body : ObjectRef) =>
              system == divisionOutline.system && autonomousLocal.areas.contains area &&
                body == autonomousLocal.organ) => node }
    | PUNCT "。"

  | S autonomyReservation source "3"
    -- AI 层级原文：句子｜自治机关的组织和工作根据宪法第三章第五节、第六节规定的基本原则由法律规定。
    | NOUN  -- AI 层级原文：名词短语｜自治机关的组织和工作
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜自治机关的
        | NOUN "自治机关" =>
            use_term regionalAutonomy.autonomousOrganTerm as organ =>
                { explanation := "承接本款前句的自治机关。" }
        | PART "的", { explanation := "同时限定组织与工作。", value := .term autonomyReservation.organ }
      | NOUN collect subjects  -- AI 层级原文：名词短语｜组织和工作
        | NOUN "组织" => model structureOf := localOrganization.structureOf => { explanation := "机关组织。" }
        | CCONJ "和"
        | NOUN "工作" .conj =>
            model work : ObjectId := ⟨"cn.subject.autonomousOrgan.work"⟩ =>
              { explanation := "本款还包括工作，不限于工作程序。" }
    | VERB  -- AI 层级原文：动词短语｜根据宪法第三章第五节、第六节规定的基本原则由法律规定
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜根据宪法第三章第五节、第六节规定的基本原则
        | ADP "根据", { explanation := "制定法律所依的基本原则。", value := .term autonomyReservation.principles }
        | NOUN  -- AI 层级原文：名词短语｜宪法第三章第五节、第六节规定的基本原则
          | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜宪法第三章第五节、第六节规定的
            | NOUN  -- AI 层级原文：名词短语｜宪法第三章第五节、第六节
              | NOUN "宪法" =>
                  use_term constitutionalSupremacy.constitutionTerm as constitution =>
                    { explanation := "宪法中的两节，不是其他法律的同号章节。" }
              | NUM "第三章" =>
                  model chapter : Nat := 3 => { explanation := "两节共属第三章。" }
              | NOUN collect sections  -- AI 层级原文：名词短语｜第五节、第六节
                | NOUN "第五节" =>
                    model localSection : Nat := 5 => { explanation := "地方人大和政府。" }
                | PUNCT "、"
                | NOUN "第六节" .conj =>
                    model autonomySection : Nat := 6 => { explanation := "民族自治地方的自治机关。" }
            | VERB "规定" =>
                model specify := localOrganization.prescribe =>
                  { explanation := "本处是两节规定原则，主句是法律规定组织与工作。" }
            | PART "的", { explanation := "把原则限定于上述两节。", value := .term autonomyReservation.sections }
          | ADJ "基本" .amod =>
              model basic : ObjectId := ⟨"property.basic"⟩ => { explanation := "限定所据的原则。" }
          | NOUN "原则" =>
              model principles : ObjectId := ⟨"cn.subject.constitutionalPrinciples"⟩ =>
                { explanation := "指两节规定的基本原则，不能把每一规定都视为基本原则。" }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由法律
        | ADP "由", { explanation := "法律是作出规定的规范形式。", value := .term autonomyReservation.statute }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm as statute =>
              { explanation := "组织和工作都由法律规定。" }
      | VERB "规定" => model prescribe := localOrganization.prescribe => { explanation := "本句的规范规定行为。" }
      , { formalization := fun node =>
          model root_field bases :=
            (autonomyReservation.sections.map fun part =>
              (autonomyReservation.constitution, autonomyReservation.chapter, part,
               autonomyReservation.specify, autonomyReservation.basic, autonomyReservation.principles)) =>
          model conforms :=
            (fun (body : ObjectRef) (subject form provision : ObjectId)
                (check : ObjectId → ObjectId → ObjectRef → ObjectId →
                  (ObjectId × Nat × Nat × ObjectId × ObjectId × ObjectId) → FactStatus) =>
              if body == autonomyReservation.organ && autonomyReservation.subjects.contains subject &&
                  form == autonomyReservation.statute then
                (autonomyReservation.bases.map (check provision autonomyReservation.prescribe body subject)).foldl
                  FactStatus.and .established
              else .undetermined) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalInstitutions

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLawNational.N.Constitution.S001

#guard
  let rows := article95.reviewProjection.sentences
  let quotes := (i_205.rules ++ i_206.rules ++ i_207.rules).map (·.quote)
  rows.length == 24 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all fun r =>
      let same := rows.filter fun x => x.source.provision.edition == r.source.provision.edition
      ["1", "2", "3"].map (fun p => String.join ((same.filter
        fun x => x.source.provision.paragraph == p).map fun x => String.join x.tree.tokens)) == quotes

#guard ordinaryLocal.areas == [divisionOutline.kindProvince, divisionOutline.kindMunicipality,
  divisionOutline.kindCounty, divisionOutline.kindCity, cityDivision.district,
  divisionOutline.kindTownship, divisionOutline.kindEthnicTownship, divisionOutline.kindTown]
#guard
  let system := divisionOutline.system
  let other := autonomousLocal.required system
  ordinaryLocal.areas.all (fun area =>
    ordinaryLocal.required system area powerOrgans.localCongress &&
    ordinaryLocal.required system area (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩) &&
    !other area autonomousLocal.organ) &&
  !ordinaryLocal.required system ordinaryLocal.city (.category system ⟨"prc.local_people_congress"⟩) &&
  !ordinaryLocal.required ⟨"other.system"⟩ ordinaryLocal.city ordinaryLocal.congress &&
  autonomousLocal.areas == [divisionOutline.kindAutonomousRegion,
    divisionOutline.kindAutonomousPrefecture, divisionOutline.kindAutonomousCounty] &&
  autonomousLocal.areas.all (fun area => other area (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩) &&
    !other area (.category system ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩) &&
    !other area powerOrgans.localCongress) && autonomousLocal.establish == ordinaryLocal.establish
#guard
  let place : ObjectId := ⟨"fixture.locality"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.place"⟩, place),
    (⟨"role.areaKind"⟩, divisionOutline.kindCity), (⟨"role.organSystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"role.organKind"⟩, ⟨"prc.local_people_congress"⟩)]
  let reading := ordinaryLocal.model.reading
  let act : ObjectId := ⟨"cn.action.establishLocalOrgan"⟩
  let row : CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨place, [], [⟨place, act, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let query := fun day => ordinaryLocal.establishedAt
    ⟨day, [⟨act, [reading], []⟩], [row], fun _ _ => true⟩ divisionOutline.system
  query 20201201 ordinaryLocal.city ordinaryLocal.congress place == some true &&
    query 20201202 ordinaryLocal.city ordinaryLocal.congress place == none &&
    query 20201201 ordinaryLocal.municipality ordinaryLocal.congress place == none &&
    query 20201201 ordinaryLocal.city ordinaryLocal.government place == none &&
    query 20201201 ordinaryLocal.city ordinaryLocal.congress ⟨"fixture.other"⟩ == none
#guard
  let form := localOrganization.statute
  let query := localOrganization.reserved
  let org := localOrganization.structureOf
  let body := autonomousLocal.organ
  let work := autonomyReservation.work
  let check := fun subject => autonomyReservation.conforms body subject form ⟨"fixture.provision"⟩
  ordinaryLocal.bodies.all (fun b => query b org form && !query b work form) &&
    !query ordinaryLocal.congress org autonomyReservation.constitution &&
    autonomyReservation.bases.map (fun b => (b.2.1, b.2.2.1)) == [(3,5),(3,6)] &&
    [org,work].all fun subject =>
      check subject (fun _ _ _ _ _ => .established) == .established &&
      check subject (fun _ _ _ _ b => if b.2.2.1 == 5 then .established else .undetermined) == .undetermined &&
      check subject (fun _ _ _ _ b => if b.2.2.1 == 6 then .established else .negated) == .negated

-- The shared verb belongs to paragraph 2 even when used in paragraph 3.
#guard
  let ref := localOrganization.prescribeRef
  article95.retainedEditions.all fun e =>
    (autonomyReservation.modelAt e).any fun m =>
      let source := m.reading.source
      source.provision.paragraph == "3" &&
        (ref.resolve? { source with provision.edition := "missing" }).isNone &&
        (ref.resolve? source).any fun link =>
          link.target.provision.paragraph == "2" &&
          link.target.provision.edition == source.provision.edition &&
          link.value == autonomyReservation.prescribe && ref.tokenCount == 1

-- The selected sentence must expose the same operations as its named nodes.
example : (autonomousLocal.modelAt .amended2018).map (·.expected.required) = some autonomousLocal.required := rfl
CNLAW-END-TESTS -/
