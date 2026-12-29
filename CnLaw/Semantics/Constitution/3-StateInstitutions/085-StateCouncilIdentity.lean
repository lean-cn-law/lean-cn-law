import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 国务院身份、执行关系与行政地位

国务院即中央人民政府。其机关身份、对最高国家权力机关的执行关系、最高国家行政机关地位分别建模。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilIdentity
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article85
  retained_from .enacted1982
  where
  | S identity source 85 "1"
    -- AI 层级原文：句子｜中华人民共和国国务院，即中央人民政府，是最高国家权力机关的执行机关，是最高国家行政机关。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国国务院，即中央人民政府
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定中华人民共和国。" }
      | PROPN "国务院" export_term cabinetTerm =>
          model cabinet := CnLaw.Semantics.Constitution.StateInstitution.powers.premierInstitution =>
            { explanation := "沿用第六十二条的国务院机关身份。" }
      | PUNCT "，"
      | NOUN .appos  -- AI 层级原文：名词短语｜即中央人民政府
        | ADV "即" .advmod =>
            model identityReading : CnLaw.Interpretation.AppositionReading := .identifies =>
              { explanation := "后接同一机关的法定名称。" }
        | PROPN "中央人民政府" export_term centralGovernmentTerm =>
            model centralGovernment := identity.cabinet =>
              { explanation := "国务院与中央人民政府同一。" }
    | PUNCT "，"
    | S as status  -- AI 层级原文：句子｜是最高国家权力机关的执行机关，是最高国家行政机关
      | S  -- AI 层级原文：句子｜是最高国家权力机关的执行机关
        | AUX "是" .cop, { explanation := "系词，引出机关身份。" }
        | NOUN  -- AI 层级原文：名词短语｜最高国家权力机关的执行机关
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜最高国家权力机关的
            | ADJ "最高" .amod => model rank := highest.rank => { explanation := "引用第五十七条的最高地位。" }
            | NOUN "国家权力机关" =>
                model principal := highest.congress =>
                  { explanation := "第五十七条认定的全国人大。" }
            | PART "的" .case, { explanation := "限定执行关系的相对机关。" }
          | NOUN "执行机关" =>
              model executive : ObjectId := ⟨"cn.constitution.art85.executive"⟩ =>
                { explanation := "指出国务院是该机关的执行机关。" }
      | PUNCT "，"
      | S .conj  -- AI 层级原文：句子｜是最高国家行政机关
        | AUX "是" .cop, { explanation := "系词，引出行政机关地位。" }
        | NOUN  -- AI 层级原文：名词短语｜最高国家行政机关
          | ADJ "最高" .amod =>
              model administrativeRank : ObjectId := ⟨"cn.constitution.art85.administrativeRank"⟩ =>
                { explanation := "这里的最高属于行政层级。" }
          | NOUN "国家行政机关" =>
              model administration : CnLaw.Objects.ObjectRef :=
                (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩) =>
                { explanation := "行政机关类别，与国务院的具体机关身份分别表示。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilIdentity

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»

namespace CheckOrg85
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence StateCouncilIdentity

private def registry85 := (History.registryFor [GeneralPrinciple.article1,GeneralPrinciple.article2,GeneralPrinciple.article3,CongressStatus.article57,StateInstitution.article62,StateCouncilIdentity.article85]).toOption
namespace SelectedScope85
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open StateCouncilIdentity GeneralPrinciple

private def categories (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article3,article85]).toOption
  let first ← (db.atEdition (article3.key `stateOrganAccountability) epoch).toOption
  let second ← (db.atEdition (article85.key `identity) epoch).toOption
  let one ← (← (query first `stateOrganAccountability.administration).toOption).cursor.binding
  let two ← (← (query second `identity.administration).toOption).cursor.binding
  let some (.category domain category) := one.referent | none
  guard (domain.key == "cn.classification.state-organ" && category.key == "prc.state_administrative_organ")
  guard (one.referent == two.referent && first.record.site != second.record.site)
  guard (two.referent != some (.object category))
  guard (two.referent != some (.category ⟨"classification.compatibility.organization-type"⟩ category))
  guard (two.referent != some (.category domain ⟨"prc.state-administrative-organ"⟩))
  return true
#guard History.supportedEditions.all fun e => categories e == some true
end SelectedScope85
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article85] article85).getD []
private def reference := CnLawNational.N.Constitution.S001.i_175.rules
#guard rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.definition]
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article85] article85 (fun _ index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun node => node.parent == some (index.nodes.size-1) &&
      (geo.text node).startsWith "中华人民共和国国务院" &&
      geo.positions.any (fun child => child.parent == some node.id &&
        (index.nodes[child.id]?).any (fun occurrence => occurrence.row.grammar.dependency == some .appos) &&
        geo.text child == "即中央人民政府"))).isSome

private def check85 {db : Registry Edition} {k : ProvisionId} (s : Selected db k) : Option Bool := do
  let root ← loc s `identity
  let subj ← root.role .nsubj
  let aliasNode ← subj.role .appos
  let marker ← aliasNode.role .advmod
  let cabinet ← loc s `identity.cabinet
  let other ← loc s `identity.centralGovernment
  guard ((← marker.binding).meaning == some (.appositionReading .identifies) &&
    (← aliasNode.nominalHead.toOption).id == other.id && other.id != cabinet.id &&
    (← idAt cabinet) == (← idAt other) && idAt cabinet == some ⟨"cn-state-council"⟩)
  let status ← loc s `identity.status
  let [first,_,second] ← status.children | none
  guard ((← status.role .conj).id == second.id && (← status.parent?).id == root.id &&
    (first.role .nsubj).isNone)
  let [_,execute] ← first.children | none
  let [_,admin] ← second.children | none
  return (second.role .nsubj).isNone && (first.role .cop).isSome && (second.role .cop).isSome &&
    idAt execute == some ⟨"cn.constitution.art85.executive"⟩ &&
    idAt (← qualifier execute .nmod) == some ⟨"cn-npc"⟩ &&
    idAt (← qualifier admin .amod) == some ⟨"cn.constitution.art85.administrativeRank"⟩ &&
    refAt admin == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.state_administrative_organ"⟩)

private def test85 (e : Edition) (alter := false) : Option Bool := do
  let db ← registry85
  let s ← (db.atEdition (article85.key `identity) e).toOption
  if alter then
    return ← changedLabel (← (← loc s `identity.status).role .conj)
      (fun g => {g with dependency := some .ccomp}) check85
  check85 s

#guard test85 .amended2018 == some true
#guard History.supportedEditions.all fun e => test85 e == some true
#guard History.supportedEditions.all fun e => test85 e true == some true
end CheckOrg85
CNLAW-END-TESTS -/
