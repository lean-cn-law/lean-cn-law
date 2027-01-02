import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.CivilCommercial.CivilCode.Editions

namespace CnLaw.Semantics.CivilCommercial.CivilCode.Brokerage
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article article965 retained_from .«enacted2020-05-28» where
  | S brokerage source 965 "1"
    | NOUN "委托人" .nsubj => model client : ObjectId := ⟨"cn.civilCode.client"⟩
    | VERB
      | S .conditional
        | ADP .adjunction .advmod
          | ADP "在"
          | VERB .adjunction .advcl condition accepted
            | VERB "接受" => model accepted : ObjectId := ⟨"cn.action.accept"⟩
            | NOUN .obj
              | NOUN "中介人" .nmod => model broker : ObjectId := ⟨"cn.civilCode.broker"⟩
              | PART "的" .case
              | NOUN "服务" => model service : ObjectId := ⟨"cn.civilCode.intermediaryService"⟩
          | ADP "后" .case => model afterAcceptance : Tense.Connective.Relation := .after
        | PUNCT "，"
        | VERB
          | VERB "利用" => model useContribution : ObjectId := ⟨"cn.action.use"⟩
          | NOUN .obj
            | VERB .adjunction .acl
              | NOUN "中介人" .nsubj => model providingBroker := brokerage.broker
              | VERB "提供" => model provide : ObjectId := ⟨"cn.action.provide"⟩
              | PART "的"
              , { adjunctDistribution := .distributive }
            | NOUN .any condition
              | NOUN "交易机会" => model opportunity : ObjectId := ⟨"cn.civilCode.tradingOpportunity"⟩
              | CCONJ "或者" .any
              | NOUN "媒介服务" .conj => model mediation : ObjectId := ⟨"cn.civilCode.mediationService"⟩
        | PUNCT "，"
        | VERB condition bypassed
          | VERB "绕开" => model bypassed : ObjectId := ⟨"cn.action.bypass"⟩
          | NOUN "中介人" .obj => model bypassedBroker := brokerage.broker
        | VERB condition concluded
          | ADV "直接" .advmod => model directly : ObjectId := ⟨"cn.action.directly"⟩
          | VERB "订立" => model concluded : ObjectId := ⟨"cn.action.concludeContract"⟩
          | NOUN "合同" .obj => model contract : ObjectId := ⟨"cn.civilCode.contract"⟩
        | PART "的" .mark
      | PUNCT "，"
      | AUX "应当" .aux => model duty : NKind := .duty
      | ADP .adjunction .obl
        | ADP "向"
        | NOUN "中介人" .obl => model payee := brokerage.broker
      | VERB "支付" => model pay : ObjectId := ⟨"cn.action.pay"⟩
      | NOUN "报酬" .obj => model remuneration : ObjectId := ⟨"cn.civilCode.remuneration"⟩
    | PUNCT "。"

end CnLaw.Semantics.CivilCommercial.CivilCode.Brokerage

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.CivilCommercial.CivilCode.«3-Contracts».«965-Brokerage»
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Corpus
import CnLaw.Generated.Corpus.National.cn_03_001
import CnLawNational.N.CivilCommercial.S001.Part011

open CnLaw CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.CivilCommercial.CivilCode in
private def sourceRule965 : Option Bool := do
  let item := CnLawNational.N.CivilCommercial.S001.i_1329
  let [norm] := item.rules | none
  let article := Brokerage.article965
  let key := article.key `brokerage
  -- The complete registered Civil Code archive independently verifies all
  -- member-file pins (contracts SHA256 364c933616570b699df229b796c8f6aa85d89587c9963d4c97fba6b80aa97363).
  let archive := CnLaw.Generated.Corpus.National.cn_03_001.archive
  let db ← (Corpus.registryFor archive editionFamily.reference? [article]).toOption
  let selected ← (db.atEdition key .«enacted2020-05-28»).toOption
  let root ← (query selected `brokerage).toOption
  let pay ← (query selected `brokerage.pay).toOption
  let person : ObjectId := ⟨"test.client"⟩
  let rule ← (root.conditionalPredicateRule pay.cursor (1 : Nat) person .established).toOption
  return Corpus.coversDocument archive [article] .«enacted2020-05-28» (.ordinary 965) &&
    selected.record.site.position.sha256 == "326230a203be22abd8c7f14235a117b80018bbdb9f97288c69f5c0345b9cdbe5" &&
    selected.record.site.position.path == [1,1] &&
    selected.record.site.source.quotation == norm.quote &&
    rule.activeStatus [] == .undetermined &&
    (match rule.conclusion [] with | .error .undetermined => true | _ => false)

#guard sourceRule965 == some true
CNLAW-END-TESTS -/
