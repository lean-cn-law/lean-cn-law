import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 国家副主席协助工作与受委托代行

协助工作与代理执行部分职权分别取证。具体代行须有来自主席并及于该职权的委托。
-/

namespace CnLaw.Semantics.Constitution.VicePresidentialDuties
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article82
  retained_from .enacted1982
  where
  | S assistance source 82 "1"
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as viceState
      | NOUN "副主席" =>
          model vice := election.electVicePresident
    | VERB model dutyKind : NKind := .duty
      | VERB "协助" =>
          model assist : ObjectId := ⟨"cn.constitution.art82.assist"⟩ =>
            { explanation := "副主席具有协助主席工作的职责。" }
      | S .ccomp
        | NOUN "主席" .nsubj =>
            model principal := election.electPresident
        | VERB "工作" =>
            model work : ObjectId := ⟨"cn.constitution.art82.work"⟩ =>
              { explanation := "协助指向主席的工作。" }

    | PUNCT "。"
  | S delegation source 82 "2"
    | NOUN .nsubj
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as viceState
      | NOUN "副主席" => model vice := election.electVicePresident
    | VERB as delegationFrame
      | VERB .adjunction .advcl
        , { description := "实际接受委托是代行的前提；受委托者为本句副主席。", controlledSubject := true }
        | VERB "受" =>
            model receiveMandate : ObjectId := ⟨"cn.constitution.art82.receiveMandate"⟩ =>
              { explanation := "接受委托与代行行为各自核实。" }
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN "主席" => model principal := election.electPresident
            | PART "的" .case
          | NOUN "委托" => model entrust : ObjectId := ⟨"cn.constitution.art82.entrust"⟩ =>
              { explanation := "须有针对本次代行的委托。" }
      | PUNCT "，"
      | AUX "可以" .aux => model permissionKind : NKind := .permission =>
          { explanation := "经委托才有本项代行许可。" }
      | VERB "代行" => model perform : ObjectId := ⟨"cn.constitution.art82.perform"⟩ =>
          { explanation := "代行不同于协助或承继职位。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "主席" => model powerOwner := election.electPresident
          | PART "的" .case
        | DET "部分" .det => model partialExtent : ObjectId := ⟨"cn.constitution.art82.partial"⟩ =>
            { explanation := "仅限此次委托所覆盖的部分，不预设范围。" }
        | NOUN "职权" => model power : ObjectId := ⟨"cn.constitution.art82.power"⟩ =>
            { explanation := "核具体职权是否在此次委托范围内。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.VicePresidentialDuties

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ClauseEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«082-VicePresidentialDuties»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CheckOffice82
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution VicePresidentialDuties Tests.ClauseEvidence

private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article82] article82).getD []
private def reference := CnLawNational.N.Constitution.S001.i_169.rules ++ CnLawNational.N.Constitution.S001.i_170.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.duty, .permission]

private def exactCountrySourceMissing (e : CnLaw.Semantics.Constitution.Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [GeneralPrinciple.article1,PresidentialElection.article79,article82]).toOption
  let selected ← (db.atEdition (article82.key `delegation) e).toOption
  let country := (← (query selected `delegation.viceState).toOption).cursor
  let relay ← (country.resolve `stateNature.prcTerm).toOption
  let .error .missingEvidence := relay.origin.resolve `preamble.paragraph5.sentence1.prcTerm | none
  return country.objectId.toOption.isNone

#guard HistoricalCorpus.supportedEditions.all fun e => exactCountrySourceMissing e == some true

private def check82 : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,GeneralPrinciple.article1,PresidentialElection.article79,article82]).toOption
  let vice : ObjectId := ⟨"cn.office.vicePresident"⟩
  let president : ObjectId := ⟨"cn.office.president"⟩
  let mandate : ObjectId := ⟨"commission"⟩
  let delegated : ObjectId := ⟨"power"⟩
  for e in HistoricalCorpus.supportedEditions do
    let help ← (db.atEdition (article82.key `assistance) e).toOption
    guard (assistanceCases help [vice] ⟨"cn.constitution.art82.assist"⟩ president
      ⟨"cn.constitution.art82.work"⟩ == some true)
    let s ← (db.atEdition (article82.key `delegation) e).toOption
    let p ← (← (query s `delegation.perform).toOption).cursor.predication.toOption
    let a ← p.delegatedAction.toOption
    let receipt ← (query s `delegation.receiveMandate).toOption
    guard (a.holder == vice && a.principal == president && a.receipt.id == receipt.id &&
      (← p.subject.nominalOwner.toOption) == some ⟨"cn-prc"⟩ &&
      a.prerequisite == ⟨"cn.constitution.art82.receiveMandate"⟩ &&
      a.grant == ⟨"cn.constitution.art82.entrust"⟩ && a.exercise == ⟨"cn.constitution.art82.perform"⟩ &&
      a.extent == ⟨"cn.constitution.art82.partial"⟩ && a.target == ⟨"cn.constitution.art82.power"⟩)
    let (r,c) := a.demands event person mandate delegated
    guard (r.occurrence == receipt.id && c.occurrence == p.predicate.id && r.occurrence != c.occurrence)
    for received in states do
      for covered in states do
        let rows := [(r,received),(c,covered)]
        let test := a.assess event vice president person mandate
        guard (test delegated rows == received.and covered &&
          test other rows == received.and .undetermined &&
          test delegated ((r,received)::rows) == FactStatus.undetermined.and covered &&
          a.assess event vice vice person mandate delegated rows == .negated &&
          a.assess event president president person mandate delegated rows == .negated &&
          a.assess other vice president person mandate delegated rows == .undetermined &&
          a.assess event vice president person other delegated rows == .undetermined &&
          a.assess event vice president other mandate delegated rows == FactStatus.undetermined.and covered)
  return true
#guard check82 == some true

end CheckOffice82
CNLAW-END-TESTS -/
