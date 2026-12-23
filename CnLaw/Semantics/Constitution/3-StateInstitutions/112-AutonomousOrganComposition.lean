import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»

namespace CnLaw.Semantics.Constitution.StateInstitution

open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple

formalized_article article112
  retained_from .enacted1982
  source 112
  where
  | S autonomousComposition source "1"
    -- AI 层级原文：句子｜民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。
    | NOUN  -- AI 层级原文：名词短语｜民族自治地方的自治机关
      | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜民族自治地方的
        | NOUN "民族", { explanation := "复用第三十条的民族自治地方分类。", value := .term autonomousAreas.ethnic }
        | ADJ "自治", { explanation := "修饰地方类别。", value := .term autonomousAreas.autonomy }
        | NOUN "地方", { explanation := "自治机关所属的法定地方类别。", value := .term autonomousAreas.place }
        | PART "的", { explanation := "把民族自治地方限定在所属关系的一侧。", value := .term autonomousAreas.placeKind }
      | ADJ "自治", { explanation := "限定机关在该制度中的角色。", value := .term autonomousAreas.autonomy }
      | NOUN "机关" =>
          model root_field autonomyOrganRole : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩) =>
            { explanation := "本句定义这类角色的组成，不另设第三种机关。" }
    | VERB  -- AI 层级原文：动词短语｜是自治区、自治州、自治县的人民代表大会和人民政府
      | AUX "是" => model composition : NKind := .definition => { explanation := "后面的两类机关共同构成前述角色。" }
      | NOUN  -- AI 层级原文：名词短语｜自治区、自治州、自治县的人民代表大会和人民政府
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜自治区、自治州、自治县的
          | NOUN collect areas  -- AI 层级原文：名词短语｜自治区、自治州、自治县
            | NOUN "自治区" => model region := autonomousAreas.regionKind => { explanation := "第一种属地。" }
            | PUNCT "、"
            | NOUN "自治州" .conj =>
                model prefecture := autonomousAreas.prefectureKind =>
                  { explanation := "第二种属地。" }
            | PUNCT "、"
            | NOUN "自治县" .conj => model county := autonomousAreas.countyKind => { explanation := "第三种属地。" }
          | PART "的",
              { explanation := "三类属地共同限定后面并列的两类机关。", value := .term autonomousComposition.areas }
        | NOUN collect members  -- AI 层级原文：名词短语｜人民代表大会和人民政府
          | NOUN "人民代表大会" =>
              model congress := powerOrgans.localCongress =>
                { explanation := "所列自治地方的人大。" }
          | CCONJ "和", { explanation := "两类机关共同组成自治机关。" }
          | NOUN "人民政府" .conj =>
              model government : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩) =>
                { explanation := "所列自治地方的人民政府。" }
        , { formalization := fun node =>
              model root_field membersFor : (ObjectId → List ObjectRef) :=
                (fun area => if autonomousComposition.areas.contains area then autonomousComposition.members else []) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»

open CnLaw CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution

private def expected : List ObjectRef :=
  [(.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩), (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩)]

#guard ([divisionOutline.kindAutonomousRegion, divisionOutline.kindAutonomousPrefecture, divisionOutline.kindAutonomousCounty] : List ObjectId).all
  fun area => autonomousComposition.membersFor area == expected
#guard autonomousComposition.membersFor divisionOutline.kindEthnicTownship == []
#guard autonomousComposition.membersFor divisionOutline.kindCounty == []
#guard autonomousComposition.membersFor divisionOutline.kindAutonomousCounty != [(.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩)]
#guard !((autonomousComposition.membersFor divisionOutline.kindAutonomousCounty).contains (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩))
#guard !(autonomousComposition.membersFor divisionOutline.kindAutonomousCounty).contains
  (.category divisionOutline.system ⟨"prc.local_people_congress"⟩)
CNLAW-END-TESTS -/
