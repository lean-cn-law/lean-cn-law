import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

/-!
# 全国人民代表大会及其常设机关

第一句确定全国人大的地位。第二句「它」回指全国人大，常设机关与所属机关不能互换。
这里不判定任何一项具体职权或其行使。
-/

namespace CnLaw.Semantics.Constitution.CongressStatus
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature powerOrgans)

formalized_article article57
  retained_from .enacted1982
  where
  | S highest source 57 "1"  -- AI 层级原文：句子｜中华人民共和国全国人民代表大会是最高国家权力机关。
    | PROPN  -- AI 层级原文：专名短语｜中华人民共和国全国人民代表大会
      | PROPN "中华人民共和国" => use_term stateNature.prcTerm as country =>
          { explanation := "全国人大法定全称中的国名。" }
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm =>
          model congress := powerOrgans.npc =>
          { explanation := "第二条列明的全国人民代表大会。" }
    | VERB  -- AI 层级原文：动词短语｜是最高国家权力机关
      | VERB "是" => model classification : NKind := .definition => { explanation := "界定机关地位，不授予具体权限。" }
      | NOUN  -- AI 层级原文：名词短语｜最高国家权力机关
        | ADJ "最高" .amod =>
            model rank : ObjectId := ⟨"cn.constitution.art57.highest"⟩ =>
              { explanation := "限定国家权力机关的地位。" }
        | NOUN  -- AI 层级原文：名词短语｜国家权力机关
          | NOUN "国家权力" =>
              use_term powerOrgans.statePowerTerm =>
                model power := powerOrgans.statePower =>
                  { explanation := "第二条的国家权力，限定机关类别。" }
          | NOUN "机关" =>
              model category := powerOrgans.organKind =>
                { explanation := "承接第二条行使国家权力的机关。" }
      , { formalization := fun node =>
          model status :
            (PropertyAttribution CnLaw.Objects.ObjectRef (NKind × ObjectId × ObjectId × ObjectId)) :=
            ⟨highest.congress, highest.classification, highest.rank, highest.power, highest.category⟩ =>
          model holds := (fun (actor : CnLaw.Objects.ObjectRef) => actor == status.subject) => node }
    | PUNCT "。"
  | S standing source 57 "1"  -- AI 层级原文：句子｜它的常设机关是全国人民代表大会常务委员会。
    | NOUN  -- AI 层级原文：名词短语｜它的常设机关
      | PRON .adjunction  -- AI 层级原文：PRON·修饰｜它的
        | PRON "它" => model principal := highest.status.subject => { explanation := "回指上句全国人大。" }
        | PART "的", { explanation := "限定常设机关所属的机关。", value := .term standing.principal }
      | NOUN  -- AI 层级原文：名词短语｜常设机关
        | ADJ "常设" .amod =>
            model permanent : ObjectId := ⟨"cn.constitution.art57.standing"⟩ =>
              { explanation := "常设关系不包含全部权力的移转。" }
        | NOUN "机关" =>
            model organ : ObjectId := ⟨"cn.constitution.art57.organ"⟩ =>
              { explanation := "所指是常设机关，不沿用上句最高地位。" }
    | VERB  -- AI 层级原文：动词短语｜是全国人民代表大会常务委员会
      | VERB "是" => model identification : NKind := .definition => { explanation := "明定常设机关的身份。" }
      | PROPN "全国人民代表大会常务委员会" export_term npcscTerm =>
          model committeeInstitution : ObjectId := (CnLaw.Organization.named ⟨"cn-npcsc"⟩) =>
            { explanation := "沿用已有全国人大常委会标识。" }
      , { formalization := fun node =>
          model committee : CnLaw.Objects.ObjectRef := (.object standing.committeeInstitution) =>
          model relation :
            (PropertyAttribution CnLaw.Objects.ObjectRef (NKind × ObjectId × ObjectId × CnLaw.Objects.ObjectRef)) :=
            ⟨standing.committee, standing.identification, standing.permanent, standing.organ,
              standing.principal⟩ =>
          model standingOf := (fun (body owner : CnLaw.Objects.ObjectRef) =>
            body == relation.subject && owner == relation.property.2.2.2) => node }
    | PUNCT "。"
end CnLaw.Semantics.Constitution.CongressStatus

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLawNational.N.Constitution.S001.Part001
open CnLaw CnLaw.Organization CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CongressStatus
#guard standing.committeeInstitution.key == "cn-npcsc"
#guard standing.committee == .object standing.committeeInstitution

private def rows57 := article57.reviewProjection.sentences
#guard rows57.length == 12
#guard (rows57.map (·.source.provision.edition)).eraseDups.length == 6
#guard rows57.all fun row =>
  let src := row.source.provision
  let same := rows57.filter (·.source.provision.edition == src.edition)
  src.paragraph == "1" && same.length == 2
-- “它”回指前一句确定的机关。核对谓语整体的定位和同一版次的指称。
#guard highest.statusRef.firstToken == some 2 && highest.statusRef.tokenCount == 4 &&
  highest.statusRef.span == some (15, 24)
#guard
  let uses := rows57.filter (·.source.quotation == "它的常设机关是全国人民代表大会常务委员会。")
  uses.length == 6 && uses.all fun row =>
    (highest.statusRef.resolve? row.source).any fun use =>
      use.target.provision.edition == row.source.provision.edition &&
      use.target.quotation == "中华人民共和国全国人民代表大会是最高国家权力机关。" &&
      use.value.subject == standing.principal && use.value.subject == .object npcOrgId
-- Keep the property unchanged and substitute only the subject of the supplied record.
#guard
  let m := highest.model.expected
  let altered := { m with status := { m.status with subject := standing.committee } }
  let select := highest.statusRef.field.select
  (select m).subject == .object npcOrgId && (select altered).subject == .object npcscOrgId

#guard highest.holds (.object npcOrgId) && !(highest.holds (.object npcscOrgId))
#guard standing.standingOf (.object npcscOrgId) (.object npcOrgId) &&
  !(standing.standingOf (.object npcOrgId) (.object npcscOrgId)) &&
  !(standing.standingOf (.object npcscOrgId) (.object npcscOrgId))
#guard CnLawNational.N.Constitution.S001.i_125.rules.all fun r =>
  match highest.status.subject, standing.relation.subject, standing.relation.property.2.2.2 with
  | .object h, .object s, .object p =>
    statePowerRelationProjection.decode r.what == some [.highest h,.standingOf s p]
  | _,_,_ => false
#guard rows57.all fun row =>
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ CnLaw.Syntax.Tree.tokens)
  if row.source.quotation.startsWith "中华人民共和国" then
    parts.contains ["中华人民共和国全国人民代表大会","是最高国家权力机关","。"] &&
    parts.contains ["最高","国家权力机关"] && parts.contains ["国家权力","机关"]
  else
    parts.contains ["它的常设机关","是全国人民代表大会常务委员会","。"] &&
    parts.contains ["它的","常设机关"] && parts.contains ["它","的"] &&
    parts.contains ["常设","机关"]

#guard highest.model.expected.status.property ==
  (.definition, ⟨"cn.constitution.art57.highest"⟩, GeneralPrinciple.powerOrgans.statePower,
    GeneralPrinciple.powerOrgans.organKind)
#guard standing.model.expected.relation.property ==
  (.definition, ⟨"cn.constitution.art57.standing"⟩, ⟨"cn.constitution.art57.organ"⟩,
    GeneralPrinciple.powerOrgans.npc)
#guard highest.country == GeneralPrinciple.stateNature.subject
#guard !highest.holds .unidentified && !standing.standingOf .unidentified GeneralPrinciple.powerOrgans.npc
#guard statePowerRelations.expected == [.highest npcOrgId,.standingOf npcscOrgId npcOrgId]
#guard statePowerRelationProjection.decode "是最高国家权力机关；它的常设机关是全国人民代表大会" == none
example : highestOrganOfStatePower npcOrgId := rfl
example : isStandingOrganOf npcscOrgId npcOrgId := ⟨rfl,rfl⟩
example : ¬ isStandingOrganOf npcOrgId npcscOrgId := by
  unfold isStandingOrganOf highestOrganOfStatePower
  decide
CNLAW-END-TESTS -/
