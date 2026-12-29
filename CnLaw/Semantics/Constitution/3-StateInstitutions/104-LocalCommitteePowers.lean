import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-! # 地方人大常委会六组职权 -/
namespace CnLaw.Semantics.Constitution.LocalCommitteePowers
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article104
  retained_from .enacted1982
  source 104
  where

  | S standingPowers source "1"
    -- AI 层级原文：句子｜县级以上的地方各级人民代表大会常务委员会讨论、决定本行政区域内各方面工作的重大事项；监督本级人民政府、人民法院和人民检察院的工作；撤销本级人民政府的不适当的决定和命令；撤销下一级人民代表大会的不适当的决议；依照法律规定的权限决定国家机关工作人员的任免；在本级人民代表大会闭会期间，罢免和补选上一级人民代表大会的个别代表。
      ({ conclusion := "县级以上地方人大常委会依各分句的对象和条件行使职权。",
         scopeNote := "机关层级、事项及行为均须匹配，最后一组另限本级人大闭会期间。" })
    | NOUN .nsubj  -- AI 层级原文：名词短语｜县级以上的地方各级人民代表大会常务委员会
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜县级以上的
        | NOUN "县级" => use_term localStanding.countyRankTerm as threshold => { explanation := "限县级以上。" }
        | ADP "以上" .nmod => model inclusive := localStanding.inclusive => { explanation := "包含本级。" }
        | PART "的", { explanation := "限定行权机关。", value := .term localStanding.threshold }
      | NOUN "地方各级人民代表大会" .nmod =>
          use_term powerOrgans.localCongressTerm as congress =>
            { explanation := "常委会所属人大。" }
      | NOUN "常务委员会" =>
          use_term localStanding.localCommitteeTerm as committee =>
            { explanation := "本句六组职权的主体。" }
    | VERB as powerFrames model powerKind : NKind := .power
      | VERB
        -- AI 层级原文：动词短语｜讨论、决定本行政区域内各方面工作的重大事项
        | VERB  -- AI 层级原文：动词短语｜讨论、决定
          | VERB "讨论" => model discuss : ObjectId := ⟨"cn.action.discuss"⟩ => { explanation := "讨论与决定分列。" }
          | PUNCT "、"
          | VERB "决定" .conj => model decide := localGuarantee.decide => { explanation := "针对重大事项。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜本行政区域内各方面工作的重大事项
          | NOUN "本行政区域内" .nmod => model territory := localGuarantee.area => { explanation := "限本区域。" }
          | NOUN "各方面工作的" .nmod =>
              model fields : ObjectId := ⟨"cn.scope.allWorkAreas"⟩ =>
                { explanation := "各方面不排除重大性限制。" }
          | ADJ "重大" .amod =>
              model significant : ObjectId := ⟨"cn.qualifier.major"⟩ =>
                { explanation := "不扩大到所有琐细事项。" }
          | NOUN "事项" =>
              model issues : ObjectId := ⟨"cn.subject.workMatters"⟩ =>
                { explanation := "讨论与决定的共同对象。" }
      | PUNCT "；"
      | VERB .conj
        -- AI 层级原文：动词短语｜监督本级人民政府、人民法院和人民检察院的工作
        | VERB "监督" =>
            model inspect : ObjectId := ⟨"cn.action.superviseAgencyWork"⟩ =>
              { explanation := "监督工作不等于有权撤销该机关任意文件。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜本级人民政府、人民法院和人民检察院的工作
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本级人民政府、人民法院和人民检察院的
            | NOUN .adjunction .nmod
              | NOUN "本级" => model same := executiveHeads.same => { explanation := "修饰整组机关。" }
              , { description := "本级共同限定列举机关。", adjunctDistribution := .distributive }
            | NOUN  -- AI 层级原文：名词短语｜人民政府、人民法院和人民检察院
              | NOUN "人民政府" =>
                  use_term ordinaryLocal.governmentTerm as government =>
                    { explanation := "本级政府。" }
              | PUNCT "、"
              | NOUN "监察委员会" .conj retained_from .amended2018 =>
                  model commission := stateOrganAccountability.supervisionCommission =>
                    { explanation := "本款自二〇一八年明列。" }
              | PUNCT "、" retained_from .amended2018
              | NOUN "人民法院" .conj =>
                  model court := stateOrganAccountability.court =>
                    { explanation := "监督其工作。" }
              | CCONJ "和", { explanation := "检察院与前列机关同受监督。", value := .term standingPowers.inspect }
              | NOUN "人民检察院" .conj =>
                  model prosecution := stateOrganAccountability.procuratorate =>
                    { explanation := "不等同法院。" }
            | PART "的", { explanation := "各机关工作。", value := .term standingPowers.inspect }
          | NOUN "工作" => model work : ObjectId := ⟨"cn.subject.agencyWork"⟩ => { explanation := "监督的对象。" }
      | PUNCT "；"
      | VERB .conj as governmentCancellation  -- AI 层级原文：动词短语｜撤销本级人民政府的不适当的决定和命令
        | VERB "撤销" => model revoke := powers.revokeBinding => { explanation := "撤销本级政府的决定和命令。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜本级人民政府的不适当的决定和命令
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜本级人民政府的
            , { description := "本级政府限定两类文件。", adjunctDistribution := .distributive }
            | NOUN "本级" .nmod => model sameLevel := executiveHeads.same => { explanation := "限定政府。" }
            | NOUN "人民政府" =>
                use_term ordinaryLocal.governmentTerm as governmentIssuer =>
                  { explanation := "决定或命令的发布方。" }
            | PART "的", { explanation := "政府的两类文件。", value := .term standingPowers.governmentIssuer }
          | ADJ .adjunction .amod
            | ADJ "不适当的" => model unsuitable := countyOversight.defect => { explanation := "两个文种均要求不适当。" }
            , { description := "不适当分别限定两类文件。", adjunctDistribution := .distributive }
          | NOUN  -- AI 层级原文：名词短语｜决定和命令
            | NOUN "决定" => model decision : ObjectId := ⟨"cn.qualifier.decision"⟩ => { explanation := "此处为文件。" }
            | CCONJ "和"
            | NOUN "命令" .conj =>
                model order : ObjectId := ⟨"cn.qualifier.order"⟩ =>
                  { explanation := "不能换成下一级人大决议。" }
      | PUNCT "；"
      | VERB .conj as congressCancellation  -- AI 层级原文：动词短语｜撤销下一级人民代表大会的不适当的决议
        | VERB "撤销" => model rescind := powers.revokeBinding => { explanation := "限下一级人大决议。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜下一级人民代表大会的不适当的决议
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜下一级人民代表大会的
            | NOUN "下一级" .nmod => model lower := localElection.immediatelyBelow => { explanation := "不及所有下级。" }
            | NOUN "人民代表大会" =>
                model congressIssuer := ordinaryLocal.congress =>
                  { explanation := "不延及下一级政府。" }
            | PART "的", { explanation := "限定决议。", value := .term standingPowers.congressIssuer }
          | ADJ "不适当的" .amod =>
              model inappropriate := countyOversight.defect =>
                { explanation := "仍须核定不适当。" }
          | NOUN "决议" => model resolution := localGuarantee.resolution => { explanation := "仅此文种。" }
      | PUNCT "；"
      | VERB .conj
        -- AI 层级原文：动词短语｜依照法律规定的权限决定国家机关工作人员的任免
        | ADP .adjunction .obl
          | ADP "依照", { explanation := "只支配决定任免。" }
          | NOUN .obl
            | ADJ "法律规定的" .amod => model statutory := localGuarantee.statutory => { explanation := "须有法律依据。" }
            | NOUN "权限" => model competence := localGuarantee.authority => { explanation := "只在法定权限内。" }
        | VERB "决定" => model determine := localGuarantee.decide => { explanation := "决定任免。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜国家机关工作人员的任免
          | NOUN .adjunction .nmod
            | NOUN "国家机关" .nmod =>
                use_term complianceDuty.stateAuthorityTerm =>
                  model stateBody := complianceDuty.stateOrgans =>
                    { explanation := "工作人员须任职于国家机关。" }
            | NOUN "工作人员" => model staff := accountableAdministration.staff => { explanation := "限定任免对象。" }
            | PART "的" .case, { explanation := "对应人员。" }
          | NOUN "任免" =>
              model appointRemove : ObjectId := ⟨"cn.action.appointRemove"⟩ =>
                { explanation := "权限范围由法律确定。" }
      | PUNCT "；"
      | VERB .conj as deputyAction
        | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜在本级人民代表大会闭会期间
          | ADP "在", { explanation := "仅最后一组的期间。" }
          | NOUN .obl
            | NOUN .adjunction .nmod
              | NOUN "本级" .nmod => model own := executiveHeads.same => { explanation := "不是上一级人大。" }
              | NOUN "人民代表大会" =>
                  model recessBody := ordinaryLocal.congress =>
                    { explanation := "须核本级人大的会议状态。" }
            | NOUN "闭会期间" =>
                model recess : ObjectId := ⟨"cn.condition.localCongressRecess"⟩ =>
                  { explanation := "无闭会证据不代作成立。" }
        | PUNCT "，"
        | VERB  -- AI 层级原文：动词短语｜罢免和补选
          | VERB "罢免" => model remove := executiveHeads.remove => { explanation := "罢免个别代表。" }
          | CCONJ "和"
          | VERB "补选" .conj =>
              model byElection : ObjectId := ⟨"cn.action.byElection"⟩ =>
                { explanation := "补选另核。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜上一级人民代表大会的个别代表
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜上一级人民代表大会的
            | NOUN "上一级" .nmod =>
                model higher : ObjectId := ⟨"relation.administration.immediateHigher"⟩ =>
                  { explanation := "仅直接上一级。" }
            | NOUN "人民代表大会" =>
                model targetBody : ObjectId := ⟨"cn.organ.peopleCongress"⟩ =>
                  { explanation := "相对层级，不能把上一级一律限定为地方人大。" }
            | PART "的", { explanation := "限定代表。", value := .term standingPowers.targetBody }
          | ADJ "个别" .amod =>
              model individual : ObjectId := ⟨"cn.qualifier.individual"⟩ =>
                { explanation := "不构成整届改选权限。" }
          | NOUN "代表" =>
              model seat : ObjectId := ⟨"cn.role.peopleCongress.deputy"⟩ =>
                { explanation := "需另核上一级人大的具体身份和代表资格，不预设属于地方或全国人大。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalCommitteePowers

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«027-PublicService»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«058-LegislativePower»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«063-CongressRemoval»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«067-StandingCommitteePowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«096-LocalCongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«097-LocalDeputyElections»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«099-LocalCongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«101-LocalPersonnel»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«104-LocalCommitteePowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Tree.Predication

namespace AssemblyTest104
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence LocalCommitteePowers
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  GeneralPrinciple.article3,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  PublicService.article27,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  LegislativePower.article58,
  StateInstitution.article62,
  StateInstitution.article63,
  StandingCommitteePowers.article67,
  CongressLegislativeReservation.article78,
  PresidentialElection.article79,
  LocalInstitutions.article95,
  LocalCongressStatus.article96,
  LocalDeputyElections.article97,
  LocalCongressPowers.article99,
  LocalPersonnel.article101,
  LocalCommitteePowers.article104,
  StateInstitution.article112]
private def registry := (History.registryFor inputs).toOption
open CnLawNational.N.Constitution.S001

#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article104] article104 | return false
  return rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    i_225.rules.length == 6 && i_225.rules.all (fun r => r.kind == .power) &&
    rows.any fun r => r.source.quotation == String.join (i_225.rules.map (·.quote))

private def cancellation {db : Registry Edition} {k : ProvisionId} {s : Selected db k}
    (p : Predication s) (organ : ObjectRef) (level instrument : ObjectId) : Bool :=
  (show Option Bool from do
    let issuer ← p.object.role .nmod
    let defect ← p.object.role .amod
    return idAt p.predicate == some ⟨"cn.action.revoke"⟩ &&
      (← (pieces p.object).mapM idAt).contains instrument &&
      idAt defect == some ⟨"cn.qualifier.inappropriate"⟩ &&
      refAt issuer == some organ && idAt (← issuer.role .nmod) == some level) == some true

private def period {db : Registry Edition} {k : ProvisionId} {s : Selected db k}
    (verb : Cursor s) : Option (Cursor s) := do
  let content ← (verb.predicateContentFor none).toOption
  let [adp] := content.obliques | none
  let (_,target) ← adp.adposition .obl
  return target

#guard History.supportedEditions.all fun e => (show Option Bool from do
    let s ← ((← registry).atEdition (article104.key `standingPowers) e).toOption
    let frames ← [`standingPowers.discuss,`standingPowers.decide,`standingPowers.inspect,
        `standingPowers.revoke,`standingPowers.rescind,`standingPowers.determine,
        `standingPowers.remove,`standingPowers.byElection].mapM fun name => do
      (← loc s name).predication.toOption
    let [discuss,decide,oversight,revokeGovernment,revokeCongress,staffing,removal,election] := frames | none
    let government : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩
    let congress : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩
    let same : ObjectId := ⟨"cn.relation.sameLevel"⟩
    let lower : ObjectId := ⟨"relation.administration.immediateLower"⟩
    let resolution : ObjectId := ⟨"cn.subject.localResolution"⟩
    let order : ObjectId := ⟨"cn.qualifier.order"⟩
    let decision : ObjectId := ⟨"cn.qualifier.decision"⟩
    let agencies := [government] ++
      (if e == .amended2018 then [.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.supervision_organ"⟩] else []) ++
      [.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_court"⟩,
       .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.people_procuratorate"⟩]
    let authority ← loc s `standingPowers.powerFrames
    let rank ← loc s `standingPowers.threshold
    let group ← oversight.object.role .nmod
    let [level,organs,particle] ← group.children | none
    guard (level.node.row.grammar.dependency == some .nmod && idAt level == some same &&
      particle.node.row.grammar.category == .lex .PART &&
      (← (pieces organs).mapM refAt) == agencies &&
      idAt oversight.object == some ⟨"cn.subject.agencyWork"⟩)
    let validMajor := [discuss,decide].all fun p => (show Option Bool from do
      let qualifiers ← (p.object.nominalDependents (· == .nmod)).toOption
      return idAt (← p.object.role .amod) == some ⟨"cn.qualifier.major"⟩ &&
        (← qualifiers.mapM idAt).contains ⟨"cn.scope.ownAdministrativeArea"⟩ &&
        idAt p.object == some ⟨"cn.subject.workMatters"⟩) == some true
    let validSubject := frames.all fun f =>
      f.modality == some .power && f.modal.map (·.id) == some authority.id &&
      idAt f.subject == some ⟨"cn.organ.localCongress.standingCommittee"⟩ &&
      f.subject.node.start <= rank.id && rank.id < f.subject.id &&
      idAt rank == some ⟨"cn.rank.local.county"⟩
    let validDeputies := [removal,election].all fun f => (show Option Bool from do
      let owner ← f.object.role .nmod
      return idAt (← period f.predicate) == some ⟨"cn.condition.localCongressRecess"⟩ &&
        idAt (← owner.role .nmod) == some ⟨"relation.administration.immediateHigher"⟩ &&
        idAt (← f.object.role .amod) == some ⟨"cn.qualifier.individual"⟩ &&
        idAt f.object == some ⟨"cn.role.peopleCongress.deputy"⟩) == some true
    let revoke := fun organ level instrument =>
      [revokeGovernment,revokeCongress].any (fun f => cancellation f organ level instrument)
    return validSubject && validMajor && validDeputies &&
      [discuss,decide].map (fun f => idAt f.predicate) == [some ⟨"cn.action.discuss"⟩,some ⟨"cn.action.decide"⟩] &&
      idAt (← period staffing.predicate) == some ⟨"cn.scope.competence"⟩ &&
      idAt staffing.object == some ⟨"cn.action.appointRemove"⟩ &&
      revoke government same order && revoke government same decision &&
      revoke congress lower resolution && !revoke government lower order &&
      !revoke congress same resolution && !revoke congress lower order &&
      !revoke government same resolution) == some true

#guard History.supportedEditions.all fun e => (show Option Bool from do
    let s ← ((← registry).atEdition (article104.key `standingPowers) e).toOption
    let reading := stated s
    let event : ObjectId := ⟨"test.session"⟩
    let body : ObjectId := ⟨"test.congress"⟩
    let recess : ObjectId := ⟨"cn.condition.localCongressRecess"⟩
    let roles : List (ObjectId × ObjectId) := [(⟨"role.session"⟩, event), (⟨"role.body"⟩, body),
      (⟨"role.ownerSystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"cn.relation.sameLevel"⟩, ⟨"prc.local_people_congress"⟩)]
    let row : RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
      ⟨fun role => roles.lookup role,
        ⟨event, [], [⟨event, recess, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
    let clause ← loc s `standingPowers.deputyAction
    let verbs ← (pieces (← (← clause.head).parent?)).mapM idAt
    let premise ← period (← loc s `standingPowers.byElection)
    let owner ← premise.role .nmod
    let .category sys kind ← refAt owner | none
    let same ← idAt (← owner.role .nmod)
    let condition ← idAt premise
    let query (d : Nat) (b action : ObjectId) : Option Bool := do
      guard (verbs.contains action)
      let facts : RelationClaims.EvidenceAt Nat :=
        ⟨d,[⟨recess,[reading],[]⟩],[row],fun _ _ => true⟩
      facts.answer condition [(⟨"role.session"⟩,event),(⟨"role.body"⟩,b),
        (⟨"role.ownerSystem"⟩,sys),(same,kind)]
    return query 20201201 body ⟨"cn.action.byElection"⟩ == some true &&
      query 20201201 body ⟨"cn.action.remove"⟩ == some true &&
      query 20201201 ⟨"other.body"⟩ ⟨"cn.action.remove"⟩ == none &&
      query 20201202 body ⟨"cn.action.byElection"⟩ == none &&
      query 20201201 body ⟨"cn.action.revoke"⟩ == none) == some true

end AssemblyTest104
CNLAW-END-TESTS -/
