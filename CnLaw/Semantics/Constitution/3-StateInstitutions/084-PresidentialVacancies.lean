import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 主席、副主席缺位及补选前代理

主席单缺、副主席单缺及两职同时缺位分别核验。共同缺位下的补选机关和暂时代理职务不同。
-/

namespace CnLaw.Semantics.Constitution.PresidentialVacancies
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article84
  retained_from .enacted1982
  where
  | S succession source 84 "1"
    -- AI 层级原文：句子｜中华人民共和国主席缺位的时候，由副主席继任主席的职位。
    | NOUN .adjunction .advmod
      | VERB .adjunction .acl
        | NOUN .nsubj
          | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as vacantOfficeState =>
              { explanation := "限定中华人民共和国。" }
          | NOUN "主席" => model vacantOffice := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。" }
        | VERB "缺位" => model vacancy : ObjectId := ⟨"cn.constitution.art84.vacancy"⟩ =>
            { explanation := "核相应职务缺位。" }
        | PART "的" .mark
      | NOUN "时候" => model vacancyTime : PredicativeNominalContent := .duringEvent =>
          { explanation := "限于实际缺位时。" }
    | PUNCT "，"
    | VERB as successionFrame
      | ADP .adjunction .obl
        | ADP "由", { explanation := "引出实际行为承担者。" }
        | NOUN "副主席" .obl => model successor := election.electVicePresident =>
            { explanation := "沿用第七十九条的国家职务。" }
      | VERB "继任" => model succeed : ObjectId := ⟨"cn.constitution.art84.succeed"⟩ =>
          { explanation := "副主席依缺位规则继任主席。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "主席" => model target := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。" }
          | PART "的" .case
        | NOUN "职位" => model position : ObjectId := ⟨"cn.constitution.art84.position"⟩ =>
            { explanation := "职位与具体持有人分开。" }
    | PUNCT "。"

  | S electVice source 84 "2"
    -- AI 层级原文：句子｜中华人民共和国副主席缺位的时候，由全国人民代表大会补选。
    | NOUN .adjunction .advmod
      | VERB .adjunction .acl
        | NOUN .nsubj
          | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as vacantOfficeState =>
              { explanation := "限定中华人民共和国。" }
          | NOUN "副主席" => model vacantOffice := election.electVicePresident =>
              { explanation := "沿用第七十九条的国家职务。" }
        | VERB "缺位" => model vacancy := succession.vacancy =>
            { explanation := "本句核相应职务缺位。" }
        | PART "的" .mark
      | NOUN "时候" => model vacancyTime : PredicativeNominalContent := .duringEvent =>
          { explanation := "限于实际缺位时。" }
    | PUNCT "，"
    | VERB as electionFrame
      | ADP .adjunction .obl
        | ADP "由", { explanation := "引出实际行为承担者。" }
        | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as elector =>
            { explanation := "沿用第二条的全国人民代表大会。" }
      | VERB "补选" => model byElection : ObjectId := ⟨"cn.constitution.art84.byElection"⟩ =>
          { explanation := "本款为副主席缺位的补选。" }
    | PUNCT "。"

  | S jointVacancy source 84 "3"
    -- AI 层级原文：句子｜中华人民共和国主席、副主席都缺位的时候，由全国人民代表大会补选；在补选以前，由全国人民代表大会常务委员会委员长暂时代理主席职位。
    | NOUN .adjunction .advmod
      , { description := "实际共同缺位条件分别适用于补选和补选前代理。", adjunctDistribution := .distributive }
      | VERB .adjunction .acl
        | NOUN .nsubj
          | PROPN .adjunction .nmod
            , { description := "国家分别限定两个职位。", adjunctDistribution := .distributive }
            | PROPN "中华人民共和国" => use_term stateNature.prcTerm as vacantOfficesState =>
                { explanation := "限定中华人民共和国。" }
          | NOUN
            | NOUN "主席" => model vacantOfficesPresident := election.electPresident =>
                { explanation := "沿用第七十九条的国家职务。" }
            | PUNCT "、"
            | NOUN "副主席" .conj => model vacantOfficesVice := election.electVicePresident =>
                { explanation := "沿用第七十九条的国家职务。" }
        | ADV "都" .advmod => model allVacant : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "同一事件两职均须缺位。" }
        | VERB "缺位" => model vacancy := succession.vacancy =>
            { explanation := "同一事件中两职均缺位。" }
        | PART "的" .mark
      | NOUN "时候" => model vacancyTime : PredicativeNominalContent := .duringEvent =>
          { explanation := "条件支配补选与补选前临时代理。" }
    | PUNCT "，"
    | VERB as jointFrames
      | VERB
        | ADP .adjunction .obl
          | ADP "由", { explanation := "引出实际行为承担者。" }
          | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as elector =>
              { explanation := "沿用第二条的全国人民代表大会。" }
        | VERB "补选" => model byElection := electVice.byElection =>
            { explanation := "本款补选两职。" }
      | PUNCT "；"
      | VERB .conj
        | ADP .adjunction .advmod
          | ADP "在", { explanation := "引出实际时间范围。" }
          | VERB "补选" => model pendingElection := jointVacancy.byElection =>
              { explanation := "回指本次两职补选；实际是否已经补选仍另行取证。" }
          | ADP "以前" .case => model pending : PredicativeNominalContent := .beforeEvent =>
              { explanation := "后置时间界标，仅限本次补选以前。" }
        | PUNCT "，"
        | ADP .adjunction .obl
          | ADP "由", { explanation := "引出实际行为承担者。" }
          | NOUN .obl
            | PROPN "全国人民代表大会常务委员会" .nmod => use_term standing.npcscTerm as committee =>
                { explanation := "沿用第五十七条的全国人大常委会。" }
            | NOUN "委员长" => use_term offices.chairTerm as chair =>
                { explanation := "沿用第六十五条的委员长职务。" }
        | ADV "暂时" .advmod => model temporary : ObjectId := ⟨"cn.constitution.art84.temporary"⟩ =>
            { explanation := "只规定过渡代理。" }
        | VERB "代理" => model act : ObjectId := ⟨"cn.constitution.art84.act"⟩ =>
            { explanation := "暂时代理不同于继任。" }
        | NOUN .obj
          | NOUN "主席" .nmod => model actingOffice := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。" }
          | NOUN "职位" => model position := succession.position =>
              { explanation := "代理主席职位。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialVacancies

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«084-PresidentialVacancies»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002

namespace DelegationTest84
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence PresidentialVacancies
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  RuleOfLaw.article5,
  CongressStatus.article57,
  StateInstitution.article62,
  StandingCommitteeComposition.article65,
  PresidentialElection.article79,
  PresidentialVacancies.article84]
private def registry := (History.registryFor inputs).toOption
private def npc : ObjectRef := .object ⟨"cn-npc"⟩
private def committee : ObjectRef := .object ⟨"cn-npcsc"⟩
private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article84] article84).getD []
private def reference := CnLawNational.N.Constitution.S001.i_172.rules ++ CnLawNational.N.Constitution.S001.i_173.rules ++ CnLawNational.N.Constitution.S001.i_174.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  (reference.take 3).map (·.quote)
#guard reference.map (·.kind) == [.procedure, .procedure, .procedure, .procedure]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
private def event : ObjectId := ⟨"joint-case"⟩

private def vacancy {db : Registry Edition} {k : ProvisionId} (s : Selected db k)
    (root : Lean.Name) : Option (List ObjectId) := do
  let period ← (← loc s root).role .advmod
  let eventClause ← period.role .acl
  let offices ← (pieces (← eventClause.role .nsubj)).mapM idAt
  let predicate ← loc s (root ++ `vacancy)
  guard ((← (← period.nominalHead.toOption).binding).meaning == some (.predicativeContent .duringEvent) &&
    (← predicate.parent?).id == eventClause.id && idAt predicate == some ⟨"cn.constitution.art84.vacancy"⟩ &&
    offices.eraseDups == offices)
  if offices.length > 1 then
    guard (period.node.row.grammar.distribution == .distributive &&
      (← (← eventClause.role .advmod).binding).meaning == some (.quantifier .universal))
  return offices

private def agentOf {db : Registry Edition} {k : ProvisionId} {s : Selected db k}
    (verb : Cursor s) : Option (Cursor s) := do
  let (_,agent) ← (← (← verb.parent?).role .obl).adposition .obl
  return agent

private def vacancyCases (e : Edition) : Option (Bool × Bool) := do
  let db ← registry
  let first ← (db.atEdition (article84.key `succession) e).toOption
  let second ← (db.atEdition (article84.key `electVice) e).toOption
  let both ← (db.atEdition (article84.key `jointVacancy) e).toOption
  let single ← vacancy first `succession
  let alternate ← vacancy second `electVice
  let joint ← vacancy both `jointVacancy
  guard (single ++ alternate == joint && single.length == 1 && alternate.length == 1)
  let succeed ← loc first `succession.succeed
  let successor ← idAt (← agentOf succeed)
  let target ← idAt (← (← (← succeed.parent?).role .obj).role .nmod)
  let elect ← loc second `electVice.byElection
  let byElection ← loc both `jointVacancy.byElection
  let agent ← loc both `jointVacancy.act
  let chamber ← agentOf agent
  let acting ← agent.parent?
  let [before] := (← acting.children).filter (fun child => child.node.row.grammar.adjunction &&
    child.node.row.grammar.dependency == some .advmod) | none
  let [_,pending,marker] ← before.children | none
  let some (.predicativeContent mode) := (← marker.binding).meaning | none
  let act ← idAt byElection
  guard (mode == .beforeEvent && marker.node.row.grammar.dependency == some .case &&
    idAt pending == some act && idAt elect == some act &&
    idAt succeed == some ⟨"cn.constitution.art84.succeed"⟩ &&
    idAt agent == some ⟨"cn.constitution.art84.act"⟩ &&
    (← (← byElection.parent?).parent?).id == (← acting.parent?).id &&
    (← acting.parent?).id == (← loc both `jointVacancy.jointFrames).id)
  let elector ← refAt (← agentOf elect)
  let jointElector ← refAt (← agentOf byElection)
  let authority ← refAt (← chamber.role .nmod)
  let title ← idAt chamber
  let seat ← idAt (← (← acting.role .obj).role .nmod)
  let head : ObjectId := ⟨"cn.office.president"⟩
  let deputy : ObjectId := ⟨"cn.office.vicePresident"⟩
  let scope := single == [head] && successor == deputy && target == head &&
    alternate == [deputy] && elector == npc && joint == [head,deputy] &&
    jointElector == npc && act == ⟨"cn.constitution.art84.byElection"⟩ &&
    authority == committee && title == (⟨"cn.constitution.art65.chair"⟩ : ObjectId) && seat == head
  let results := states.all fun president => states.all fun vice => states.all fun waiting =>
    let vacant := fun caseId office =>
      if caseId != event then .undetermined
      else if office == (⟨"cn.office.president"⟩ : ObjectId) then president else vice
    let pending (caseId : ObjectId) (body : ObjectRef) (action : ObjectId) (period : PredicativeNominalContent) :=
      if (caseId,body,action,period) == (event,npc,
          ⟨"cn.constitution.art84.byElection"⟩,.beforeEvent)
      then waiting else .undetermined
    let status (offices : List ObjectId) (applies : Bool) :=
      let remaining := joint.filter (fun office => !offices.contains office)
      FactStatus.all ([.ofBool applies] ++ offices.map (vacant event) ++
        remaining.map (fun office => (vacant event office).not))
    let temporary (key : ObjectId) (body : ObjectRef) (role office : ObjectId) :=
      FactStatus.all [.ofBool ((body,role,office) == (authority,title,seat)),
        FactStatus.all (joint.map (vacant key)),pending key jointElector act mode]
    status single (successor == ⟨"cn.office.vicePresident"⟩) == president.and vice.not &&
      status single (successor == ⟨"cn.office.president"⟩) == .negated &&
      status alternate (elector == npc) == vice.and president.not &&
      status joint (jointElector == npc) == president.and vice &&
      status joint (jointElector == committee) == .negated &&
    temporary event committee (⟨"cn.constitution.art65.chair"⟩ : ObjectId) ⟨"cn.office.president"⟩ ==
      FactStatus.all [president,vice,waiting] &&
    temporary event committee (⟨"cn.constitution.art65.secretaryGeneral"⟩ : ObjectId) ⟨"cn.office.president"⟩ == .negated &&
    temporary event committee (⟨"cn.constitution.art65.chair"⟩ : ObjectId) ⟨"cn.office.vicePresident"⟩ == .negated &&
    temporary ⟨"different.case"⟩ committee (⟨"cn.constitution.art65.chair"⟩ : ObjectId)
      ⟨"cn.office.president"⟩ == .undetermined
  return (scope,results)

private def reports := History.supportedEditions.map vacancyCases
#guard reports.all fun report => report.any Prod.fst
#guard reports.all fun report => report.any Prod.snd

end DelegationTest84
CNLAW-END-TESTS -/
