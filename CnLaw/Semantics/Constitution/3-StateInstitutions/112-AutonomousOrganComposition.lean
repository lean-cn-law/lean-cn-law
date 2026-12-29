import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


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
        | PART "的" .case, { explanation := "把民族自治地方限定在所属关系的一侧。" }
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
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»

open CnLaw CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def database := registryFor [article2, article30, article112]

private def expected : List ObjectRef :=
  [.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩,
    .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩]

private def areas : List ObjectId :=
  [⟨"cn.category.administrative-division.autonomous-region"⟩,
    ⟨"cn.category.administrative-division.autonomous-prefecture"⟩,
    ⟨"cn.category.administrative-division.autonomous-county"⟩]

-- Read one selected source and its real distributed attachment. A missing
-- source, unresolved member or incomplete modifier group is not an empty list.
private def membersAt (edition : Edition) : Option (List (ObjectRef × List ObjectId)) := do
  let db ← database.toOption
  let ref ← articlePreparedWindows.referenceFor? edition
  let source ← (select db (article112.key `autonomousComposition) (.unique edition ref)).toOption
  let memberGroup ← (query source `autonomousComposition.memberGroup).toOption
  let group ← memberGroup.cursor.projectedGroup
  group.members.mapM fun member => do
    let binding ← member.binding
    let referent ← binding.referent.orElse (fun _ => binding.identity.map ObjectRef.object)
    let [modifier] ← group.modifiersFor member | none
    let sub ← modifier.projectedGroup
    let memberAreas ← sub.members.mapM Cursor.identity
    guard (memberAreas == areas)
    return (referent, memberAreas)

#guard supportedEditions.all fun edition =>
  (membersAt edition).any fun rows =>
    let members (area : ObjectId) := (rows.filter (fun row => row.2.contains area)).map (·.1)
    areas.all (fun area => members area == expected) &&
      members ⟨"cn.category.administrative-division.ethnic-township"⟩ == [] &&
      members ⟨"cn.category.administrative-division.county"⟩ == [] &&
      members ⟨"cn.category.administrative-division.autonomous-county"⟩ !=
        [.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩] &&
      !(members ⟨"cn.category.administrative-division.autonomous-county"⟩).contains
        (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩) &&
      !(members ⟨"cn.category.administrative-division.autonomous-county"⟩).contains
        (.category ⟨"cn.classification.administrative-division"⟩ ⟨"prc.local_people_congress"⟩)
CNLAW-END-TESTS -/
