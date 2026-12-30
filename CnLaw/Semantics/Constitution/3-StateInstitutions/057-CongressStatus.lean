import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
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
          (.object ⟨"cn-npcsc"⟩) =>
            { explanation := "沿用已有全国人大常委会标识。" }
    | PUNCT "。"
end CnLaw.Semantics.Constitution.CongressStatus

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»

namespace CheckOrg57
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence CongressStatus

private def registry57 := (History.registryFor [GeneralPrinciple.article1,GeneralPrinciple.article2,CongressStatus.article57]).toOption
private def npc57 : ObjectId := ⟨"cn-npc"⟩
private def committee57 : ObjectId := ⟨"cn-npcsc"⟩
private def exported57 (e : Edition) : Option ObjectRef := do
  let db ← (History.registryFor [article57]).toOption
  let s ← (db.atEdition (article57.key `standing) e).toOption
  let c ← loc s `standing.committee
  guard (c.node.row.exports.contains `standing.npcscTerm)
  refAt c

#guard ObjectId.key committee57 == "cn-npcsc"
#guard exported57 .amended2018 == some (.object committee57)
#guard (show Option Bool from do
  let db ← registry57
  let selected ← (db.atEdition (article57.key `standing) .amended2018).toOption
  let term ← (selected.term `standing.npcscTerm).toOption
  return term.spelling == "全国人民代表大会常务委员会" && refAt term.origin == some (.object committee57)).getD false &&
  History.supportedEditions.all fun e => exported57 e == some (.object committee57)
example : exported57 .amended2018 = some (.object committee57) := by decide +kernel
private def rows57 := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
    [article57] article57).getD []
#guard rows57.length == 12
#guard (rows57.map (·.source.provision.edition)).eraseDups.length == 6
#guard rows57.all fun row =>
  let src := row.source.provision
  let same := rows57.filter (·.source.provision.edition == src.edition)
  src.paragraph == "1" && same.length == 2
-- The two native predications and the pronoun resolve in each selected edition.

private def standing57 {db : Registry Edition} {k : ProvisionId} (s : Selected db k) : Option Bool := do
  let root ← loc s `standing
  let body ← root.role .nsubj
  let owner ← qualifier body .nmod
  let pronoun ← loc s `standing.principal
  let committee ← loc s `standing.committee
  guard ((← owner.nominalHead.toOption).id == pronoun.id &&
    (pronoun.node.row.grammar.references.any fun link =>
      match link with | .alias _ name _ => name == `highest.congress | _ => false))
  return (← root.role .cop).modality == some .definition &&
    idAt body == some ⟨"cn.constitution.art57.organ"⟩ &&
    idAt (← qualifier body .amod) == some ⟨"cn.constitution.art57.standing"⟩ &&
    refAt pronoun == some (.object npc57) && refAt committee == some (.object committee57) &&
    refAt committee != refAt pronoun

private def status57 (e : Edition) (alter := false) : Option Bool := do
  let db ← registry57
  let h ← (db.atEdition (article57.key `highest) e).toOption
  let s ← (db.atEdition (article57.key `standing) e).toOption
  let root ← loc h `highest
  let [org,cop,title,_] ← root.children | none
  guard ((← root.role .nsubj).id == org.id && cop.modality == some .definition &&
    idAt (← qualifier org .nmod) == some ⟨"cn-prc"⟩ && refAt org == some (.object npc57) &&
    idAt title == some ⟨"cn.constitution.statePowerOrgan"⟩ &&
    idAt (← qualifier title .amod) == some ⟨"cn.constitution.art57.highest"⟩ &&
    idAt (← qualifier title .nmod) == some ⟨"cn.constitution.statePower"⟩)
  guard (standing57 s == some true)
  if alter then
    let subject ← (← loc s `standing).role .nsubj
    guard (← changedLabel (← qualifier subject .nmod) (fun g => {g with dependency := some .obj}) standing57)
    let pronoun ← loc s `standing.principal
    return ← changedLabel pronoun (fun g => {g with references := g.references.map fun link =>
      match link with
      | .alias name _ view => .alias name `standing.committee view
      | other => other}) standing57
  return true

#guard status57 .amended2018 == some true
#guard History.supportedEditions.all fun e => status57 e == some true
#guard History.supportedEditions.all fun e => status57 e true == some true
-- One test-only view of actual copular source rows; no authority import.
private def powerRows57 (e : Edition) : Option (List (String × (ObjectId × Option ObjectId))) := do
  let db ← registry57
  let h ← (db.atEdition (article57.key `highest) e).toOption
  let s ← (db.atEdition (article57.key `standing) e).toOption
  guard (status57 e == some true)
  let high ← loc h `highest
  let stand ← loc s `standing
  let [p] ← high.copularPredications.toOption | none
  let [q] ← stand.copularPredications.toOption | none
  let subject ← p.subject
  let owner ← q.subject
  let principal ← (qualifier owner .nmod)
  let a ← subject.objectId.toOption
  let c ← q.head.objectId.toOption
  let b ← principal.objectId.toOption
  return [(p.copula.spelling ++ p.nominal.spelling,(a,none)),
    (owner.spelling ++ q.copula.spelling ++ q.nominal.spelling,(c,some b))]
private def decode57 (text : String) : Option (List (ObjectId × Option ObjectId)) := do
  let rows ← powerRows57 .amended2018
  CnLaw.LegalModel.decodeCoveredClauses "；" (fun clause => (rows.find? (·.1 == clause)).map (fun row => [row.2])) text
#guard CnLawNational.N.Constitution.S001.i_125.rules.all fun r =>
  decode57 r.what == some [(npc57,none),(committee57,some npc57)]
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

#guard rows57.all fun row => row.source.provision.article == .ordinary 57
#guard npc57 != committee57 && exported57 .enacted1982 == some (.object committee57)
#guard (powerRows57 .amended2018).map (List.map Prod.snd) == some [(npc57,none),(committee57,some npc57)]
#guard decode57 "是最高国家权力机关；它的常设机关是全国人民代表大会" == none
-- The three original positive/reverse-negative proofs now quantify over
-- the actual selected rows rather than the removed constant-only model.
private theorem actualPower57 : (powerRows57 .amended2018).map (List.map Prod.snd) =
    some [(npc57,none),(committee57,some npc57)] := by decide +kernel
example : ((powerRows57 .amended2018).map (List.map Prod.snd)).map (·.contains (npc57,none)) = some true := by
  rw [actualPower57]
  decide
example : ((powerRows57 .amended2018).map (List.map Prod.snd)).map (·.contains (committee57,some npc57)) = some true := by
  rw [actualPower57]
  decide
example : ((powerRows57 .amended2018).map (List.map Prod.snd)).map (·.contains (npc57,some committee57)) = some false := by
  rw [actualPower57]
  decide
end CheckOrg57
CNLAW-END-TESTS -/
