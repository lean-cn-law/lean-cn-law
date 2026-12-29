import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 公民维护祖国安全、荣誉和利益的义务与禁令

两次「祖国的」分别统摄其后三项。维护的履行与危害行为各凭证据判断，
未履行不直接证明有危害行为，未查明危害行为也不证明已经履行。
本条没有给出具体处罚。第四十条的通信检查事由不能代替本条的行为事实。
-/

namespace CnLaw.Semantics.Constitution.Motherland
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article54
  retained_from .enacted1982
  where
  | S safeguardHomeland source 54 "1"
    -- AI 层级原文：句子｜中华人民共和国公民有维护祖国的安全、荣誉和利益的义务，不得有危害祖国的安全、荣誉和利益的行为。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定两分句共用的公民主体。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "公民个人的义务，不引入武装力量的主体条件。" }
    | VERB  -- AI 层级原文：动词短语｜有维护祖国的安全、荣誉和利益的义务，不得有危害祖国的安全、荣誉和利益的行为
      | VERB as positive
        -- AI 层级原文：动词短语｜有维护祖国的安全、荣誉和利益的义务
        | VERB "有" => model ascription : NormativeAscription := .ascribes => { explanation := "义务归于前述公民。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜维护祖国的安全、荣誉和利益的义务
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜维护祖国的安全、荣誉和利益的
            | VERB as maintainedFrame  -- AI 层级原文：动词短语｜维护祖国的安全、荣誉和利益
              | VERB "维护" =>
                  model maintain : ObjectId := ⟨"cn.constitution.art54.maintain"⟩ =>
                    { explanation := "对每个对象分别判断维护行为。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜祖国的安全、荣誉和利益
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜祖国的
                  | NOUN "祖国" export_term homelandTerm =>
                      model homeland := constitutionalMissions.homeland =>
                        { explanation := "复用第二十九条保卫祖国的对象，不移入其行为或主体。" }
                  | PART "的" .case, { explanation := "共同限定安全、荣誉和利益。" }
                  , { description := "所有归属限定分别作用三项。", adjunctDistribution := .distributive }
                | NOUN  -- AI 层级原文：名词短语｜安全、荣誉和利益
                  | NOUN "安全" =>
                      model security : ObjectId := ⟨"cn.constitution.art54.security"⟩ =>
                        { explanation := "安全由祖国限定，不直接套用通信检查的国家安全事由。" }
                  | PUNCT "、"
                  | NOUN "荣誉" .conj =>
                      model honor : ObjectId := ⟨"cn.constitution.art54.honor"⟩ =>
                        { explanation := "荣誉与安全、利益分别取证。" }
                  | CCONJ "和", { explanation := "三项并列，连接后两项。" }
                  | NOUN "利益" .conj =>
                      model interest := protectOverseas.interest =>
                        { explanation := "利益归属祖国，不是公民的个人利益。" }
            | PART "的" .case, { explanation := "整个动宾短语给出义务内容。" }
          | NOUN "义务" => model obligation : NKind := .duty => { explanation := "维护三方面是本条的肯定义务。" }
      | PUNCT "，"
      | VERB .conj as negative
        -- AI 层级原文：动词短语｜不得有危害祖国的安全、荣誉和利益的行为
        | AUX "不得" .aux =>
            model ban : NKind := .prohibition =>
              { explanation := "否定有危害行为，未限定为已经造成实际损失。" }
        | VERB "有", { explanation := "禁令指向有该类行为。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜危害祖国的安全、荣誉和利益的行为
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜危害祖国的安全、荣誉和利益的
            | VERB as endangeredFrame  -- AI 层级原文：动词短语｜危害祖国的安全、荣誉和利益
              | VERB "危害" =>
                  model endanger : ObjectId := ⟨"cn.constitution.art54.endanger"⟩ =>
                    { explanation := "对每个对象分别判断危害行为。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜祖国的安全、荣誉和利益
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜祖国的
                  | NOUN "祖国" =>
                      use_term safeguardHomeland.homelandTerm as endangered =>
                        { explanation := "与前分句的归属者相同。" }
                  | PART "的" .case, { explanation := "共同限定安全、荣誉和利益。" }
                  , { description := "所有归属限定分别作用三项。", adjunctDistribution := .distributive }
                | NOUN  -- AI 层级原文：名词短语｜安全、荣誉和利益
                  | NOUN "安全" =>
                      model riskSecurity := safeguardHomeland.security =>
                        { explanation := "安全由祖国限定，不直接套用通信检查的国家安全事由。" }
                  | PUNCT "、"
                  | NOUN "荣誉" .conj =>
                      model riskHonor := safeguardHomeland.honor =>
                        { explanation := "荣誉与安全、利益分别取证。" }
                  | CCONJ "和", { explanation := "三项并列，连接后两项。" }
                  | NOUN "利益" .conj =>
                      model riskInterest := safeguardHomeland.interest =>
                        { explanation := "利益归属祖国，不是公民的个人利益。" }
            | PART "的" .case, { explanation := "整个动宾短语限定行为。" }
          | NOUN "行为" => model conductContent : PredicativeNominalContent := .conduct => { explanation := "以危害行为本身为核对单位，不从义务未履行反推。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Motherland

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«054-Motherland»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«040-CommunicationsProtection»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«029-NationalDefense»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«050-OverseasChinese»

namespace CheckSelected54
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence Motherland
private def registry54 := (History.registryFor [GeneralPrinciple.article1,PrivateProperty.article13,NationalDefense.article29,CommunicationsProtection.article40,OverseasChinese.article50,Motherland.article54]).toOption
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article54] article54).getD []
#guard sentences.length == 6
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
-- 独立记录按分句拆出两个模态，不给出六个对象分支各自的证据。
private def national54 := CnLawNational.N.Constitution.S001.i_121.rules
#guard (sentences.map (·.source.quotation)).eraseDups ==
  [String.intercalate "，" (national54.map (·.quote))]

private structure Content where
  country : ObjectId
  citizen : ObjectId
  kind : NKind
  action : ObjectId
  owner : ObjectId
  targets : List ObjectId

private def content {db : Registry Edition} {k : ProvisionId}
    (s : Selected db k) : Option (List Content) := do
  let root ← loc s `safeguardHomeland
  let holder ← root.role .nsubj
  let country ← idAt (← holder.role .nmod)
  let citizen ← idAt holder
  let [_,predicate,_] ← root.children | none
  let [positive,_,negative] ← predicate.children | none
  let [assertion,duty] ← positive.children | none
  let [ban,_,conduct] ← negative.children | none
  guard ((← assertion.binding).meaning == some (.ascription .ascribes) &&
    (← (← conduct.nominalHead.toOption).binding).meaning == some (.predicativeContent .conduct) &&
    ban.node.row.grammar.dependency == some .aux)
  let owed ← (← duty.nominalHead.toOption).modality
  let prohibited ← ban.modality
  [(duty,owed),(conduct,prohibited)].mapM fun (obj,kind) => do
    guard (obj.node.row.grammar.dependency == some .obj)
    let acl ← obj.role .acl
    let [frame,_] ← acl.children | none
    let [verb,arg] ← frame.children | none
    guard (acl.node.row.grammar.adjunction && arg.node.row.grammar.dependency == some .obj)
    let group ← arg.projectedGroup
    let [shared] := group.modifiers | none
    guard (shared.node.row.grammar.dependency == some .nmod && shared.node.row.grammar.adjunction)
    let [owner,_] ← shared.children | none
    return ⟨country,citizen,kind,← idAt verb,← idAt owner,← group.members.mapM idAt⟩

private def read54 (e : Edition) := do
  let db ← registry54
  content (← (db.atEdition (article54.key `safeguardHomeland) e).toOption)

#guard national54.map (·.kind) == [NKind.duty,NKind.prohibition] &&
  History.supportedEditions.all fun e => (read54 e).any fun rows => rows.map (·.kind) == national54.map (·.kind)
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article54] article54 (fun _ index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    parts.contains ["中华人民共和国公民","有维护祖国的安全、荣誉和利益的义务，不得有危害祖国的安全、荣誉和利益的行为","。"] &&
    parts.contains ["有维护祖国的安全、荣誉和利益的义务","，","不得有危害祖国的安全、荣誉和利益的行为"] &&
    parts.contains ["不得","有","危害祖国的安全、荣誉和利益的行为"] &&
    parts.contains ["维护","祖国的安全、荣誉和利益"] &&
    parts.contains ["危害","祖国的安全、荣誉和利益"] &&
    parts.count ["祖国的","安全、荣誉和利益"] == 2 && parts.count ["祖国","的"] == 2 &&
    parts.count ["安全","、","荣誉","和","利益"] == 2
)).isSome

private def event54 : ObjectId := ⟨"event"⟩
private def person54 : ObjectId := ⟨"person"⟩
private def other54 : ObjectId := ⟨"other"⟩
private def statuses54 : List FactStatus := [.established,.negated,.undetermined]
private def objects54 : List ObjectId :=
  [⟨"cn.constitution.art54.security"⟩,⟨"cn.constitution.art54.honor"⟩,(⟨"cn.constitution.art50.interest"⟩ : ObjectId)]
private def actions54 : List (NKind × ObjectId) :=
  [(.duty, ⟨"cn.constitution.art54.maintain"⟩), (.prohibition, ⟨"cn.constitution.art54.endanger"⟩)]

#guard History.supportedEditions.all fun e => (read54 e).any fun rows =>
  rows.map (fun r => (r.kind,r.action)) == actions54 && rows.all (·.targets == objects54)
#guard History.supportedEditions.all fun e => (read54 e).any fun rows =>
  rows.length == 2 && rows.all (fun r => r.owner == ⟨"cn.constitution.art29.protectHomeland"⟩)
private def member54 (s : FactStatus) (e p : ObjectId) (org : ObjectId) (group : ObjectId) :=
  if e == event54 && p == person54 && org == (⟨"cn-prc"⟩ : ObjectId) &&
    group == (⟨"cn.constitution.citizen"⟩ : ObjectId) then s else .undetermined
private def evidence54 (e p step owner item : ObjectId) (s : FactStatus)
    (event actor action recipient target : ObjectId) :=
  if (event,actor,action,recipient,target) == (e,p,step,owner,item) then s else .undetermined

private def assessNative54 (event person : ObjectId) (scope : FactStatus)
    (identity : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (observed : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) :
    List (NKind × ObjectId × FactStatus × FactStatus) :=

  (read54 .amended2018).getD [] |>.flatMap fun r =>
    let due := scope.and (identity event person r.country r.citizen)
    r.targets.map fun target =>
      (r.kind,target,due,observed event person r.action r.owner target)
-- 一次只提供一项证据；缺证、否定以及义务与禁令两侧不能彼此替代。
#guard actions54.all fun (_, step) => objects54.all fun item =>
  statuses54.all fun member => statuses54.all fun status =>
    assessNative54 event54 person54 .established (member54 member)
      (evidence54 event54 person54 step (⟨"cn.constitution.art29.protectHomeland"⟩ : ObjectId) item status) ==
      actions54.flatMap fun (kind, action) => objects54.map fun target =>
        (kind, target, member, if step == action && item == target then status else .undetermined)
#guard actions54.all fun (_, step) => objects54.all fun item =>
  [(other54,person54,(⟨"cn.constitution.art29.protectHomeland"⟩ : ObjectId)),(event54,other54,(⟨"cn.constitution.art29.protectHomeland"⟩ : ObjectId)),(event54,person54,other54)].all fun (e,p,owner) =>
    (assessNative54 event54 person54 .established (member54 .established)
      (evidence54 e p step owner item .established)).all
        (fun (_, _, applies, actual) => applies == .established && actual == .undetermined)
#guard (assessNative54 event54 person54 .negated (member54 .established)
  (fun _ _ _ _ _ => .undetermined)).all (fun (_, _, applies, _) => applies == .negated)

-- 第四十条的国家安全是通信检查的事由，不能仅凭该事由替代本条任一项行为证据。
#guard actions54.all fun (_, step) =>
  (assessNative54 event54 person54 .established (member54 .established)
    (evidence54 event54 person54 step (⟨"cn.constitution.art29.protectHomeland"⟩ : ObjectId)
      (⟨"cn.constitution.art28.nationalSecurity"⟩ : ObjectId) .established)).all
      (fun (_, _, _, actual) => actual == .undetermined)

#guard History.supportedEditions.all fun e => (do
  let db ← registry54
  let s ← (db.atEdition (article54.key `safeguardHomeland) e).toOption
  let holder ← (← loc s `safeguardHomeland).role .nsubj
  let rows ← content s
  guard (statuses54.all fun status => rows.length == 2 && rows.all fun r =>
    r.targets.length == 3 && member54 status event54 person54 r.country r.citizen == status)
  changedLabel holder (fun g => {g with dependency := some .obj})
    (fun edited => some (content edited).isSome) : Option Bool) == some true
end CheckSelected54
CNLAW-END-TESTS -/
