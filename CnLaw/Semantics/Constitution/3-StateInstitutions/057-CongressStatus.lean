import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
import CnLaw.Semantics.Constitutional.Organization.Authority
/-!
# 全国人民代表大会及其常设机关

第一句确定全国人大的地位。第二句「它」回指全国人大，常设机关与所属机关不能互换。
这里不判定任何一项具体职权或其行使。
-/

namespace CnLaw.Semantics.Constitution.CongressStatus
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article57
  retained_from .enacted1982
  where
  | S highest source 57 "1" model frame  -- AI 层级原文：句子｜中华人民共和国全国人民代表大会是最高国家权力机关。
    | PROPN .nsubj  -- AI 层级原文：专名短语｜中华人民共和国全国人民代表大会
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "全国人大法定全称中的国名。" }
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm =>
          model congress := powerOrgans.npc =>
          { explanation := "第二条列明的全国人民代表大会。" }
    | AUX "是" .cop => model classification : NKind := .definition => { explanation := "界定机关地位，不授予具体权限。" }
    | NOUN  -- AI 层级原文：名词短语｜最高国家权力机关
      | ADJ "最高" .amod =>
          model rank : ObjectId := ⟨"cn.constitution.art57.highest"⟩ =>
            { explanation := "限定国家权力机关的地位。" }
      | NOUN  -- AI 层级原文：名词短语｜国家权力机关
        | NOUN "国家权力" .nmod =>
            use_term powerOrgans.statePowerTerm =>
              model power := powerOrgans.statePower =>
                { explanation := "第二条的国家权力，限定机关类别。" }
        | NOUN "机关" =>
            model category := powerOrgans.organKind =>
              { explanation := "承接第二条行使国家权力的机关。" }
    | PUNCT "。"
  | S standing source 57 "1" model frame  -- AI 层级原文：句子｜它的常设机关是全国人民代表大会常务委员会。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜它的常设机关
      | PRON .adjunction .nmod  -- AI 层级原文：PRON·修饰｜它的
        | PRON "它" => model principal := highest.congress => { explanation := "回指上句全国人大。" }
        | PART "的" .case, { explanation := "限定常设机关所属的机关。" }
      | NOUN  -- AI 层级原文：名词短语｜常设机关
        | ADJ "常设" .amod =>
            model permanent : ObjectId := ⟨"cn.constitution.art57.standing"⟩ =>
              { explanation := "常设关系不包含全部权力的移转。" }
        | NOUN "机关" =>
            model organ : ObjectId := ⟨"cn.constitution.art57.organ"⟩ =>
              { explanation := "所指是常设机关，不沿用上句最高地位。" }
    | AUX "是" .cop => model identification : NKind := .definition => { explanation := "明定常设机关的身份。" }
    | PROPN "全国人民代表大会常务委员会" export_term npcscTerm =>
        model committee : CnLaw.Objects.ObjectRef :=
          (.object CnLaw.Semantics.OrganizationAuthority.npcscOrgId) =>
            { explanation := "沿用已有全国人大常委会标识。" }
    | PUNCT "。"
end CnLaw.Semantics.Constitution.CongressStatus

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLawNational.N.Constitution.S001.Part001
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.LegalModel CnLaw.Semantics.Constitution CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.CongressStatus
#guard npcscOrgId.key == "cn-npcsc"
#guard standing.committee == .object npcscOrgId
#guard npcscNames.decode "全国人民代表大会常务委员会" == some npcscOrgId &&
  standing.termEntries.get.any (fun entry =>
    entry.declaresTerm && entry.term == standing.npcscTerm &&
      entry.spelling == "全国人民代表大会常务委员会")
example : standing.npcscTerm.exportedModel.value = standing.committee := rfl

private def rows57 := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
    [article57] article57).getD []
#guard rows57.length == 12
#guard (rows57.map (·.source.provision.edition)).eraseDups.length == 6
#guard rows57.all fun row =>
  let src := row.source.provision
  let same := rows57.filter (·.source.provision.edition == src.edition)
  src.paragraph == "1" && same.length == 2
-- The two native predications and the pronoun resolve in each selected edition.
private def highestFrameValid (f : SourcePredicateFrame) : Bool :=
  f.subjectBinding?.bind (·.referent) == some highest.congress &&
  f.predicate == some highest.category &&
  f.modality? == some .definition &&
  f.nominalHead.any (fun head =>
    [highest.rank, highest.power].all (fun value => head.attachments.any (fun edge =>
      edge.governedSource == head.headSource &&
      match edge.facet with | some (.bound b) => b.value == some value | _ => false)))

private def standingFrameValid (f : SourcePredicateFrame) : Bool :=
  f.headBinding.bind (·.referent) == some standing.committee &&
  f.modality? == some .definition &&
  (f.argumentAt? .nsubj).any (fun arg => arg.nominalStructure.any (fun head =>
    head.headBinding.bind (·.value) == some standing.organ &&
    head.attachments.any (fun edge => edge.role == .amod &&
      match edge.facet with | some (.bound b) => b.value == some standing.permanent | _ => false) &&
    head.attachments.any (fun edge => edge.role == .nmod &&
      match edge.facet with | some (.bound b) => b.referent == some standing.principal | _ => false)))

#guard highestFrameValid highest.frame && standingFrameValid standing.frame
#guard [Edition.enacted1982, .amended1988, .amended1993, .amended1999, .amended2004, .amended2018].all fun edition =>
  (highest.frame.queryAt edition).any (fun q =>
    (q.evaluate SourceNodeCase.selected).toOption.any fun r => highestFrameValid r.model.expected) &&
  (standing.frame.queryAt edition).any (fun q =>
    (q.evaluate SourceNodeCase.selected).toOption.any fun r => standingFrameValid r.model.expected) &&
  (standing.principal.queryAt edition).any fun pronoun =>
    (highest.congress.queryAt edition).any fun antecedent =>
      pronoun.value == antecedent.value && pronoun.referencesExactly antecedent &&
      (standing.committee.queryAt edition).any fun other =>
        !pronoun.referencesExactly other &&
        !(pronoun.withReference other).referencesExactly antecedent
#guard
  let tree := standing.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .nmod then node.withDependency .obj else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    !(changed.predicateFrameFor? ``standing.frame).any standingFrameValid
#guard CnLawNational.N.Constitution.S001.i_125.rules.all fun r =>
  match highest.frame.subjectBinding?.bind (·.referent), standing.frame.headBinding.bind (·.referent),
      standing.principal with
  | some (.object h), some (.object s), .object p =>
    statePowerRelationProjection.decode r.what == some [.highest h,.standingOf s p]
  | _,_,_ => false
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
    [article57] article57 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    if site.source.quotation.startsWith "中华人民共和国" then
      parts.contains ["中华人民共和国全国人民代表大会","是","最高国家权力机关","。"] &&
      parts.contains ["最高","国家权力机关"] && parts.contains ["国家权力","机关"]
    else
      parts.contains ["它的常设机关","是","全国人民代表大会常务委员会","。"] &&
      parts.contains ["它的","常设机关"] && parts.contains ["它","的"] &&
      parts.contains ["常设","机关"]
)).isSome

#guard highest.country == GeneralPrinciple.stateNature.subject
#guard highest.congress == .object npcOrgId && standing.principal == .object npcOrgId &&
  standing.committee == .object npcscOrgId && standing.principal != standing.committee
#guard statePowerRelations.expected == [.highest npcOrgId,.standingOf npcscOrgId npcOrgId]
#guard statePowerRelationProjection.decode "是最高国家权力机关；它的常设机关是全国人民代表大会" == none
example : highestOrganOfStatePower npcOrgId := rfl
example : isStandingOrganOf npcscOrgId npcOrgId := ⟨rfl,rfl⟩
example : ¬ isStandingOrganOf npcOrgId npcscOrgId := by
  unfold isStandingOrganOf highestOrganOfStatePower
  decide
CNLAW-END-TESTS -/
