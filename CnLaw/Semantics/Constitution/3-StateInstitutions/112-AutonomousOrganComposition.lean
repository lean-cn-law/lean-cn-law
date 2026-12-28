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
          model autonomyOrganRole : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩) =>
            { explanation := "本句定义这类角色的组成，不另设第三种机关。" }
    | VERB  -- AI 层级原文：动词短语｜是自治区、自治州、自治县的人民代表大会和人民政府
      | AUX "是" => model composition : NKind := .definition => { explanation := "后面的两类机关共同构成前述角色。" }
      | NOUN as memberGroup  -- AI 层级原文：名词短语｜自治区、自治州、自治县的人民代表大会和人民政府
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜自治区、自治州、自治县的
          , { description := "三类属地分配到两个实际机关成员。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜自治区、自治州、自治县
            | NOUN "自治区" => model region := autonomousAreas.regionKind => { explanation := "第一种属地。" }
            | PUNCT "、"
            | NOUN "自治州" .conj =>
                model prefecture := autonomousAreas.prefectureKind =>
                  { explanation := "第二种属地。" }
            | PUNCT "、"
            | NOUN "自治县" .conj => model county := autonomousAreas.countyKind => { explanation := "第三种属地。" }
          | PART "的" .case,
              { explanation := "三类属地共同限定后面并列的两类机关。" }
        | NOUN  -- AI 层级原文：名词短语｜人民代表大会和人民政府
          | NOUN "人民代表大会" =>
              model congress := powerOrgans.localCongress =>
                { explanation := "所列自治地方的人大。" }
          | CCONJ "和", { explanation := "两类机关共同组成自治机关。" }
          | NOUN "人民政府" .conj =>
              model government : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩) =>
                { explanation := "所列自治地方的人民政府。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.GroupedNominalCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution

-- The actual selected source's two organ categories carry all three
-- independently bound territorial modifiers. Missing source is not an empty list.
private def actualAutonomousMembers? (edition : Edition) (area : ObjectId) : Option (List ObjectRef) := do
  let [source] := article112.nativeSourcesAt edition | none
  guard (source.hasSelectedProvision && source.tree.matchesReading source.reading)
  let members ← source.tree.nominalMembersFor? ``autonomousComposition.memberGroup
  members.filterMapM fun member => do
    let head ← member.headBinding
    let ref ← head.reference?
    guard (member.resolution == .complete)
    let owners ← (member.ownersAtChecked head .nmod).toOption
    let areas ← owners.mapM (·.value)
    return if areas.contains area then some ref else none

private def expected : List ObjectRef :=
  [(.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩), (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩)]

#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  ([divisionOutline.kindAutonomousRegion, divisionOutline.kindAutonomousPrefecture, divisionOutline.kindAutonomousCounty] : List ObjectId).all
    (fun area => actualAutonomousMembers? edition area == some expected) &&
  actualAutonomousMembers? edition divisionOutline.kindEthnicTownship == some [] &&
  actualAutonomousMembers? edition divisionOutline.kindCounty == some [] &&
  actualAutonomousMembers? edition divisionOutline.kindAutonomousCounty !=
    some [(.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩)] &&
  (actualAutonomousMembers? edition divisionOutline.kindAutonomousCounty).any fun members =>
    !members.contains (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩) &&
    !members.contains (.category divisionOutline.system ⟨"prc.local_people_congress"⟩)
CNLAW-END-TESTS -/
