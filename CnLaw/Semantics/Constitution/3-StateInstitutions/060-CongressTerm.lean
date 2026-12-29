import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大任期与换届选举

沿用原有日历口径。届满日倒推两个公历月，含截止日。非常情况结束后不计当日，
一年末日计入，遇月末截取。非常情况是否导致不能选举，须就本次换届取证。
推迟选举与延长任期的许可不证明已经执行，也不适用于推迟一次会议。
-/

namespace CnLaw.Semantics.Constitution.CongressTerm
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel CnLaw.VotingThreshold


formalized_article article60
  retained_from .enacted1982
  where
  | S termLength source 60 "1"  -- AI 层级原文：句子｜全国人民代表大会每届任期五年。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会每届
      | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
          { explanation := "本条任期及换届所涉的全国人大。" }
      | DET "每届" .det =>
          model eachTerm : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "每届分别适用。" }
    | NOUN as duration : SourceMeasuredNominal  -- AI 层级原文：名词短语｜任期五年
      | NOUN "任期" export_term tenureTerm =>
          model tenure : ObjectId := ⟨"cn.constitution.art60.tenure"⟩ =>
            { explanation := "通常任期，不预断是否依法延长。" }
      | NOUN .nmod  -- AI 层级原文：名词短语｜五年
        | NUM "五" .nummod => model years : Nat := 5 => { explanation := "通常任期的数量。" }
        | NOUN "年" =>
            model year : CnLaw.Semantics.ComparisonConditions.Unit := .calendarYear =>
              { explanation := "按公历年计。" }

    | PUNCT "。"
  | S ordinary source 60 "2"
    -- AI 层级原文：句子｜全国人民代表大会任期届满的两个月以前，全国人民代表大会常务委员会必须完成下届全国人民代表大会代表的选举。
    | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜全国人民代表大会任期届满的两个月以前
      | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会任期届满的两个月
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜全国人民代表大会任期届满的
          | VERB  -- AI 层级原文：动词短语｜全国人民代表大会任期届满
            | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会任期
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
                  { explanation := "本条任期及换届所涉的全国人大。" }
              | NOUN "任期" => use_term termLength.tenureTerm as tenure => { explanation := "本届任期。" }
            | VERB "届满" =>
                model expiry : ObjectId := ⟨"cn.constitution.art60.expiry"⟩ =>
                  { explanation := "从届满日倒推。" }
          | PART "的", { explanation := "限定起算锚点。", value := .term ordinary.expiry }
        | NOUN  -- AI 层级原文：名词短语｜两个月
          | NUM "两" => model months : Nat := 2 => { explanation := "以月为单位倒推。" }
          | NOUN "个月", { explanation := "按公历月计算。", value := .term ordinary.months }
      | NOUN "以前", { explanation := "沿用旧接口，含截止日。", value := .term ordinary.expiry }
    | PUNCT "，"
    | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
        { explanation := "不将常委会替换为大会或其他机关。" }
    | VERB  -- AI 层级原文：动词短语｜必须完成下届全国人民代表大会代表的选举
      | AUX "必须" => model obligation : NKind := .duty => { explanation := "要求完成，不能以启动代替。" }
      | VERB "完成" =>
          model complete : ObjectId := ⟨"cn.constitution.art60.complete"⟩ =>
            { explanation := "完成下届代表选举。" }
      | NOUN  -- AI 层级原文：名词短语｜下届全国人民代表大会代表的选举
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜下届全国人民代表大会代表的
          | NOUN  -- AI 层级原文：名词短语｜下届全国人民代表大会代表
            | NOUN "下届" .nmod =>
                model nextTerm : ObjectId := ⟨"cn.constitution.art60.nextTerm"⟩ =>
                  { explanation := "指向下届，区别于延长任期的本届。" }
            | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as nextCongress =>
                  { explanation := "下届的全国人大。" }
              | NOUN "代表" =>
                  use_term composition.deputyTerm as deputy =>
                    { explanation := "沿用第五十九条的代表身份。" }
          | PART "的", { explanation := "限定选举对象。", value := .term ordinary.deputy }
        | NOUN "选举" =>
            use_term presiding.electionTerm as election =>
              { explanation := "第五十九条的全国人大代表选举。" }

    | PUNCT "。"
  | S exceptional source 60 "2"
    -- AI 层级原文：句子｜如果遇到不能进行选举的非常情况，由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过，可以推迟选举，延长本届全国人民代表大会的任期。
    | VERB
      | S .conditional
        | VERB .adjunction condition emergency  -- AI 层级原文：动词短语·修饰｜如果遇到不能进行选举的非常情况
          | ADV "如果", { explanation := "以下条件约束推迟选举和延长任期。", value := .term exceptional.emergency }
          | VERB "遇到", { explanation := "须有非常情况发生。", value := .term exceptional.emergency }
          | NOUN  -- AI 层级原文：名词短语｜不能进行选举的非常情况
            | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜不能进行选举的
              | VERB  -- AI 层级原文：动词短语｜不能进行选举
                | AUX "不能" =>
                    model prevent : ObjectId := ⟨"cn.constitution.art60.prevent"⟩ =>
                      { explanation := "须达到不能进行选举的程度，非仅有困难。" }
                | VERB "进行", { explanation := "不能进行的事项是选举。", value := .term exceptional.prevent }
                | NOUN "选举" =>
                    use_term presiding.electionTerm as election =>
                      { explanation := "不能选举的事实须关联本次换届。" }
              | PART "的", { explanation := "限定非常情况。", value := .term exceptional.prevent }
            | NOUN "非常情况" export_term emergencyTerm =>
                model emergency : ObjectId := ⟨"cn.constitution.art60.emergency"⟩ =>
                  { explanation := "须核实具体情形与不能进行本次选举的关系。" }
        | PUNCT "，"
        | VERB .adjunction as voteFrame condition approve
          -- AI 层级原文：动词短语·修饰｜由全国人民代表大会常务委员会以全体组成人员的三分之二以上的多数通过
          | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜由全国人民代表大会常务委员会
            | ADP "由", { explanation := "由常委会表决。", value := .term exceptional.committee }
            | PROPN "全国人民代表大会常务委员会" .obl => use_term standing.npcscTerm as committee =>
                { explanation := "不将常委会替换为大会或其他机关。" }
          | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜以全体组成人员的三分之二以上的多数
            | ADP "以", { explanation := "引入表决要求。", value := .term exceptional.approve }
            | NOUN .obl  -- AI 层级原文：名词短语｜全体组成人员的三分之二以上的多数
              | NOUN .nmod  -- AI 层级原文：名词短语·修饰｜全体组成人员的
                | NOUN  -- AI 层级原文：名词短语｜全体组成人员
                  | DET "全体" .det =>
                      model base : DenominatorBase := .totalEligible =>
                        { explanation := "以全体为分母，不以出席者为分母。" }
                  | NOUN "组成人员" =>
                      model members : ObjectId := ⟨"cn.constitution.art60.members"⟩ =>
                        { explanation := "这里限常委会组成人员。" }
                | PART "的", { explanation := "全体成员为计算基数。" }
              | NOUN .nummod  -- AI 层级原文：名词短语·修饰｜三分之二以上的
                | NOUN  -- AI 层级原文：名词短语｜三分之二以上
                  | NOUN .nmod
                    | NUM "三" => model ratioDenominator : Nat := 3 => { explanation := "法定分母的实际数词。" }
                    | PART "分之" .case => model ratioRole : RatioTokenRole := .division => { explanation := "真实分数关系。" }
                  | NUM "二" => model ratio : Nat := 2 => { explanation := "按整数交叉相乘核对比例。" }
                  | ADV "以上" .advmod => model inclusive : ThresholdKind := .ge => { explanation := "恰好达到门槛也通过。" }
                | PART "的", { explanation := "修饰多数。" }
              | NOUN "多数" => model majority : RatioTokenRole := .proportionHead => { explanation := "实际比例短语的名词中心，不提供独立门槛。" }
          | VERB "通过" =>
              model approve : ObjectId := ⟨"cn.constitution.art60.approve"⟩ =>
                { explanation := "表决必须针对本次换届的推迟与延任。" }
        | PUNCT "，"
      | VERB  -- AI 层级原文：动词短语｜可以推迟选举，延长本届全国人民代表大会的任期
        | AUX "可以" => model allowance : NKind := .permission => { explanation := "通过后的许可，不说明已经执行。" }
        | VERB  -- AI 层级原文：动词短语｜推迟选举，延长本届全国人民代表大会的任期
          | VERB  -- AI 层级原文：动词短语｜推迟选举
            | VERB "推迟" =>
                model deferElection : ObjectId := ⟨"cn.constitution.art60.deferElection"⟩ =>
                  { explanation := "对象为选举，不是大会会议。" }
            | NOUN "选举" .obj => use_term presiding.electionTerm as deferred => { explanation := "前述同一次选举。" }
          | PUNCT "，"
          | VERB .conj  -- AI 层级原文：动词短语｜延长本届全国人民代表大会的任期
            | VERB "延长" =>
                model extend : ObjectId := ⟨"cn.constitution.art60.extend"⟩ =>
                  { explanation := "延长本届任期，不能推出下届任期变更。" }
            | NOUN .obj  -- AI 层级原文：名词短语｜本届全国人民代表大会的任期
              | NOUN .nmod  -- AI 层级原文：名词短语·修饰｜本届全国人民代表大会的
                | NOUN  -- AI 层级原文：名词短语｜本届全国人民代表大会
                  | DET "本届" .det =>
                      model current : ObjectId := ⟨"cn.constitution.art60.current"⟩ =>
                        { explanation := "指向本届全国人大。" }
                  | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as congress =>
                      { explanation := "本条任期及换届所涉的全国人大。" }
                | PART "的", { explanation := "限定任期所属。" }
              | NOUN "任期" =>
                  use_term termLength.tenureTerm as tenure =>
                    { explanation := "本届任期，不推断延长的具体长度。" }
    | PUNCT "。"
  | S recovery source 60 "2"  -- AI 层级原文：句子｜在非常情况结束后一年内，必须完成下届全国人民代表大会代表的选举。
    | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在非常情况结束后一年内
      | ADP "在", { explanation := "以非常情况结束后的期间为限。", value := .term recovery.years }
      | NOUN  -- AI 层级原文：名词短语｜非常情况结束后一年内
        | NOUN  -- AI 层级原文：名词短语｜非常情况结束后
          | VERB  -- AI 层级原文：动词短语｜非常情况结束
            | NOUN "非常情况" =>
                use_term exceptional.emergencyTerm as emergency =>
                  { explanation := "回指导致不能选举的非常情况。" }
            | VERB "结束" =>
                model ended : ObjectId := ⟨"cn.constitution.art60.ended"⟩ =>
                  { explanation := "结束日为后续期限锚点。" }
          | NOUN "后", { explanation := "不计结束当天。", value := .term recovery.ended }
        | NOUN  -- AI 层级原文：名词短语｜一年
          | NUM "一" => model years : Nat := 1 => { explanation := "结束后一年。" }
          | NOUN "年" =>
              model year := termLength.year =>
                { explanation := "公历年，与通常届期的单位相同。" }
        | NOUN "内", { explanation := "含末日。", value := .term recovery.years }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜必须完成下届全国人民代表大会代表的选举
      | AUX "必须" => model obligation : NKind := .duty => { explanation := "按本款前句承接常委会的完成义务。" }
      | VERB "完成" => model complete := ordinary.complete => { explanation := "仍须完成选举，区别于许可推迟。" }
      | NOUN  -- AI 层级原文：名词短语｜下届全国人民代表大会代表的选举
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜下届全国人民代表大会代表的
          | NOUN  -- AI 层级原文：名词短语｜下届全国人民代表大会代表
            | NOUN "下届" .nmod =>
                model nextTerm := ordinary.nextTerm =>
                  { explanation := "指向下届，区别于延长任期的本届。" }
            | NOUN  -- AI 层级原文：名词短语｜全国人民代表大会代表
              | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as nextCongress =>
                  { explanation := "下届的全国人大。" }
              | NOUN "代表" =>
                  use_term composition.deputyTerm as deputy =>
                    { explanation := "沿用第五十九条的代表身份。" }
          | PART "的", { explanation := "限定选举对象。", value := .term recovery.deputy }
        | NOUN "选举" =>
            use_term presiding.electionTerm as election =>
              { explanation := "第五十九条的全国人大代表选举。" }

    | PUNCT "。"

end CnLaw.Semantics.Constitution.CongressTerm

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Tree.Grant
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

namespace AssemblyTest60
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence CongressTerm
private def inputs := [
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  GeneralPrinciple.article31,
  CongressStatus.article57,
  CongressComposition.article59,
  CongressTerm.article60]
private def registry := (History.registryFor inputs).toOption
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
    [article60] article60).getD []
#guard sentences.length == 24
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6

open CnLaw.TimePeriod (Ymd)
open CnLaw.VotingThreshold
open CnLaw.Semantics.OrganizationAuthority
open CnLawNational.N.Constitution.S001
open CnLaw.Semantics.Constitution.CongressComposition
private def national60 := i_130.rules ++ i_131.rules
#guard (sentences.map (·.source.quotation)).eraseDups == national60.map (·.quote)
#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun e =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSitesAt
    [article60] article60 e
    (fun site index =>
      (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
        let repeated := parts.count ["下届","全国人民代表大会代表"]
        if site.source.provision.paragraph == "1" then
          parts.contains ["全国人民代表大会每届","任期五年","。"] && repeated == 0
        else if site.source.quotation.startsWith "全国人民代表大会任期届满" then
          parts.contains ["全国人民代表大会任期届满的两个月以前","，","全国人民代表大会常务委员会",
            "必须完成下届全国人民代表大会代表的选举","。"] && repeated == 1
        else if site.source.quotation.startsWith "如果" then
          parts.contains ["不能进行选举的","非常情况"] &&
          parts.contains ["由全国人民代表大会常务委员会","以全体组成人员的三分之二以上的多数","通过"] &&
          parts.contains ["全体组成人员的","三分之二以上的","多数"] &&
          parts.contains ["全体组成人员","的"] && parts.contains ["全体","组成人员"] &&
          parts.contains ["三分之二以上","的"] &&
          parts.contains ["三分之","二","以上"] && parts.contains ["三","分之"] &&
          parts.contains ["本届","全国人民代表大会"] && parts.contains ["本届全国人民代表大会的","任期"] &&
          parts.contains ["不能","进行","选举"] &&
          parts.contains ["可以","推迟选举，延长本届全国人民代表大会的任期"] &&
          parts.contains ["推迟选举","，","延长本届全国人民代表大会的任期"] && repeated == 0
        else
          site.source.quotation.startsWith "在非常情况结束" &&
          parts.contains ["非常情况","结束"] &&
          parts.contains ["在非常情况结束后一年内","，","必须完成下届全国人民代表大会代表的选举","。"] &&
          repeated == 1)).any fun rows =>
    rows.map (·.source.provision.paragraph) == ["1","2","2","2"]

private def lengthFacts {db : Registry Edition} {k : ProvisionId} (s : Selected db k) : Option Bool := do
  let duration ← loc s `termLength.duration
  let term ← duration.nominalHead.toOption
  let m ← (← duration.role .nmod).measure.toOption
  return term.id == (← loc s `termLength.tenure).id && idAt term == some (⟨"cn.constitution.art60.tenure"⟩ : ObjectId) &&
    m.number.id == (← loc s `termLength.years).id && m.unit.id == (← loc s `termLength.year).id &&
    m.amount == Congress.ordinaryTermYears && m.scale == .calendarYear

#guard History.supportedEditions.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article60.key `termLength) e).toOption
  let subject ← (← loc s `termLength).role .nsubj
  let per ← subject.role .det
  return refAt subject == some (.object npcOrgId) && (← per.binding).meaning == some (.quantifier .universal) &&
    per.id == (← loc s `termLength.eachTerm).id && (← lengthFacts s)) == some true
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article60.key `termLength) e).toOption
  return refAt (← loc s `termLength.congress) == some (.object npcOrgId) && (← lengthFacts s)) == some true
#guard (show Option Bool from do
  let s ← ((← registry).atEdition (article60.key `termLength) .amended2018).toOption
  changedLabel (← loc s `termLength.years) (fun g => {g with dependency := some .amod}) lengthFacts) == some true
#guard i_130.rules.all fun r =>
  Congress.congressTermQuantityProjection.decode r.what == some [(Congress.ordinaryTermYears,.calendarYear)] &&
    Congress.congressTermOrganProjection.decode r.who == some [npcOrgId]
-- 快照对非常情况的结构化条件未列全体分母及表决门槛。只核对其实际记载。
#guard i_131.rules[1]?.any fun r =>
  r.kind == .procedure && r.who == "全国人民代表大会常务委员会" &&
    r.what == "可以推迟选举，延长本届全国人民代表大会的任期" &&
    r.cond == ["遇到不能进行选举的非常情况"] && r.amt == ""

private def event60 : ObjectId := ⟨"election-cycle"⟩
private def meeting60 : ObjectId := ⟨"third-session"⟩
private def completion60 (key : ObjectId) (date : Ymd)
    (ev : ObjectId) (actor : CnLaw.Objects.ObjectRef) (act next : ObjectId) (office : CnLaw.Objects.ObjectRef) (role subject : ObjectId) :=
  if ev == key && actor == .object npcscOrgId && act == ⟨"cn.constitution.art60.complete"⟩ &&
      next == ⟨"cn.constitution.art60.nextTerm"⟩ && office == .object npcOrgId &&
      role == (⟨"cn.constitution.art59.deputy"⟩ : ObjectId) && subject == (⟨"cn.constitution.art59.election"⟩ : ObjectId) then some date else none
private def expiry60 (date : Ymd) (ev : ObjectId) (body : CnLaw.Objects.ObjectRef) (tenure endpoint : ObjectId) :=
  if ev == event60 && body == .object npcOrgId && tenure == (⟨"cn.constitution.art60.tenure"⟩ : ObjectId) &&
      endpoint == ⟨"cn.constitution.art60.expiry"⟩ then some date else none
private def end60 (date : Ymd) (ev issue endpoint : ObjectId) :=
  if ev == event60 && issue == ⟨"cn.constitution.art60.emergency"⟩ &&
      endpoint == ⟨"cn.constitution.art60.ended"⟩ then some date else none

private def deadlines (e : Edition) : Option (Nat × Nat) := do
  let db ← registry
  let a ← (db.atEdition (article60.key `ordinary) e).toOption
  let b ← (db.atEdition (article60.key `recovery) e).toOption
  guard ((← (← loc a `ordinary.obligation).binding).meaning == some (.modality .duty) &&
    (← (← loc b `recovery.obligation).binding).meaning == some (.modality .duty) &&
    (← (← loc b `recovery.year).binding).meaning == some (.quantityUnit .calendarYear))
  let some (.quantityMagnitude months) := (← (← loc a `ordinary.months).binding).meaning | none
  let some (.quantityMagnitude years) := (← (← loc b `recovery.years).binding).meaning | none
  return (months,years)

#guard History.supportedEditions.all fun e => (deadlines e).isSome
#guard History.supportedEditions.all fun e => deadlines e == some (2,1)

private abbrev Completion := ObjectId → ObjectRef → ObjectId → ObjectId → ObjectRef → ObjectId → ObjectId → Option Ymd
private def onSchedule (event : ObjectId) (expiry : ObjectId → ObjectRef → ObjectId → ObjectId → Option Ymd)
    (complete : Completion) : Option Bool := do
  let db ← registry
  let s ← (db.atEdition (article60.key `ordinary) .amended2018).toOption
  let last ← expiry event (← refAt (← loc s `ordinary.congress)) (← idAt (← loc s `ordinary.tenure))
    (← idAt (← loc s `ordinary.expiry))
  let finished ← complete event (← refAt (← loc s `ordinary.committee)) (← idAt (← loc s `ordinary.complete))
    (← idAt (← loc s `ordinary.nextTerm)) (← refAt (← loc s `ordinary.nextCongress))
    (← idAt (← loc s `ordinary.deputy)) (← idAt (← loc s `ordinary.election))
  let limit ← last.subMonthsClamped? (← deadlines s.edition).1
  guard finished.valid
  return finished.le limit

private def afterEnd (event : ObjectId) (ended : ObjectId → ObjectId → ObjectId → Option Ymd)
    (complete : Completion) : Option Bool := do
  let db ← registry
  let s ← (db.atEdition (article60.key `recovery) .amended2018).toOption
  let a ← (db.atEdition (article60.key `ordinary) s.edition).toOption
  let last ← ended event (← idAt (← loc s `recovery.emergency)) (← idAt (← loc s `recovery.ended))
  let finished ← complete event (← refAt (← loc a `ordinary.committee)) (← idAt (← loc s `recovery.complete))
    (← idAt (← loc s `recovery.nextTerm)) (← refAt (← loc s `recovery.nextCongress))
    (← idAt (← loc s `recovery.deputy)) (← idAt (← loc s `recovery.election))
  let limit ← last.addYearsClamped? (← deadlines s.edition).2
  guard finished.valid
  return last.lt finished && finished.le limit

#guard [((⟨2024,4,30⟩ : Ymd),(⟨2024,2,29⟩ : Ymd),some true),
    (⟨2024,4,30⟩,⟨2024,3,1⟩,some false),(⟨2023,4,30⟩,⟨2023,2,28⟩,some true),
    (⟨2023,4,31⟩,⟨2023,2,28⟩,none),(⟨2023,4,30⟩,⟨2023,2,29⟩,none)].all fun (last,date,answer) =>
  onSchedule event60 (expiry60 last) (completion60 event60 date) == answer &&
    Congress.ordinaryElectionTimely last date == answer &&
    (onSchedule event60 (expiry60 last) (completion60 meeting60 date)).isNone
#guard [((⟨2024,2,29⟩ : Ymd),some false),(⟨2024,3,1⟩,some true),(⟨2025,2,28⟩,some true),
  (⟨2025,3,1⟩,some false),(⟨2025,2,29⟩,none)].all fun (date,answer) =>
  let last : Ymd := ⟨2024,2,29⟩
  afterEnd event60 (end60 last) (completion60 event60 date) == answer &&
    Congress.electionAfterEmergency last date == answer &&
    (afterEnd event60 (end60 last) (completion60 meeting60 date)).isNone &&
    (afterEnd event60 (fun _ _ _ => none) (completion60 event60 date)).isNone

private def blocked60 (key : ObjectId) (s : FactStatus) (ev issue condition target : ObjectId) :=
  if ev == key && issue == ⟨"cn.constitution.art60.emergency"⟩ &&
      condition == ⟨"cn.constitution.art60.prevent"⟩ && target == (⟨"cn.constitution.art59.election"⟩ : ObjectId) then s
  else .undetermined
private def ballot60 (key : ObjectId) (actor : ObjectId) (t : Tally)
    (ev : ObjectId) (who : CnLaw.Objects.ObjectRef) (members vote : ObjectId)
    (delay : ObjectId × ObjectId) (extension : ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId) :=
  if ev == key && who == .object actor && members == ⟨"cn.constitution.art60.members"⟩ &&
      vote == ⟨"cn.constitution.art60.approve"⟩ &&
      delay == (⟨"cn.constitution.art60.deferElection"⟩,(⟨"cn.constitution.art59.election"⟩ : ObjectId)) &&
      extension == (⟨"cn.constitution.art60.extend"⟩,⟨"cn.constitution.art60.current"⟩,
        .object npcOrgId,(⟨"cn.constitution.art60.tenure"⟩ : ObjectId))
  then some t else none
private def tally60 (yes : Nat) : Tally := {total := 30, present := 24, yes}
-- The old independently authored authorization tuple is gone. The
-- factual callbacks are kept as independent oracles, and the actual
-- ratio, source actor, outcome occurrences and condition plan are read.
private def permission60 (event : ObjectId)
    (blocked : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (ballot : ObjectId → CnLaw.Objects.ObjectRef → ObjectId → ObjectId →
      (ObjectId × ObjectId) → (ObjectId × ObjectId × CnLaw.Objects.ObjectRef × ObjectId) → Option Tally)
    (edition : Edition := .amended2018) : NKind × FactStatus :=
  let result : Option (NKind × FactStatus) := do
    let s ← ((← registry).atEdition (article60.key `exceptional) edition).toOption
    let q ← (query s `exceptional).toOption
    let plan ← (interpret q).toOption
    let frame ← loc s `exceptional.voteFrame
    let vote ← frame.vote.toOption
    let members ← loc s `exceptional.members
    let actor ← (← frame.role .obl).role .obl
    let approve ← loc s `exceptional.approve
    guard (plan.inputs == [`exceptional.emergency,`exceptional.approve] &&
      vote.population == .eligible .totalEligible && members.id >= vote.base.node.start &&
      members.id <= vote.base.id && approve.id == (← frame.head).id &&
      actor.id == (← loc s `exceptional.committee).id)
    let first := blocked event (← idAt (← loc s `exceptional.emergency))
      (← idAt (← loc s `exceptional.prevent)) (← idAt (← loc s `exceptional.election))
    let evidence := ballot event (← refAt actor) (← idAt members) (← idAt approve)
      (← idAt (← loc s `exceptional.deferElection), ← idAt (← loc s `exceptional.deferred))
      (← idAt (← loc s `exceptional.extend), ← idAt (← loc s `exceptional.current),
       ← refAt (← loc s `exceptional.congress), ← idAt (← loc s `exceptional.tenure))
    let second := (evidence.map vote.approvalStatus).getD .undetermined
    let some (.modality kind) := (← (← loc s `exceptional.allowance).binding).meaning | none
    return (kind, plan.evaluate fun name => if name == `exceptional.emergency then first else second)
  result.getD (.duty,.undetermined)

private def decide60 := permission60 event60 (blocked60 event60 .established)
#guard History.supportedEditions.all fun e => (show Option Bool from do
  let s ← ((← registry).atEdition (article60.key `exceptional) e).toOption
  let vote ← (← loc s `exceptional.voteFrame).vote.toOption
  return vote.threshold.value == atLeastTwoThirds && vote.population == .eligible .totalEligible) == some true
#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  permission60 event60 (blocked60 event60 .established)
    (ballot60 event60 npcscOrgId (tally60 20)) edition == (.permission,.established) &&
  permission60 event60 (blocked60 event60 .established)
    (ballot60 event60 npcscOrgId (tally60 19)) edition == (.permission,.negated) &&
  permission60 event60 (blocked60 meeting60 .established)
    (ballot60 event60 npcscOrgId (tally60 20)) edition == (.permission,.undetermined)
#guard (List.range 25).all fun yes =>
  let pass := yes >= 20
  decide60 (ballot60 event60 npcscOrgId (tally60 yes)) ==
      (.permission, if pass then .established else .negated) &&
    Congress.mayExtendTerm npcscOrgId true yes 30 == decide pass
#guard [tally60 25, {total := 0,present := 0,yes := 0},
  {total := 30,present := 31,yes := 20}, {tally60 19 with excluded := 2}].all fun t =>
    decide60 (ballot60 event60 npcscOrgId t) == (.permission,.undetermined)
#guard [npcOrgId,stateCouncilOrgId].all fun who =>
  decide60 (ballot60 event60 who (tally60 20)) == (.permission,.undetermined)
#guard permission60 event60 (blocked60 event60 .negated)
  (ballot60 event60 npcscOrgId (tally60 20)) == (.permission,.negated)
#guard permission60 event60 (blocked60 meeting60 .established)
  (ballot60 event60 npcscOrgId (tally60 20)) == (.permission,.undetermined)
-- 推迟本届第三次会议与推迟换届选举不同。下列票数仅用于假设的错事件测试。
#guard decide60 (ballot60 meeting60 npcscOrgId (tally60 20)) == (.permission,.undetermined)
#guard decide60 (fun _ _ _ _ _ _ => none) == (.permission,.undetermined)

-- Check the rule in the actual 1982 source window, independently of any vote.
#guard (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article60.key `exceptional) .enacted1982).toOption
  let lookup := (articlePreparedWindows.windowIndex article60.domain.editions).selectionAtLegalDay
  guard (s.active (lookup 19821204) && !s.active (lookup 19821203) && !s.active (lookup 19880412))
  let vote ← (← loc s `exceptional.voteFrame).vote.toOption
  return vote.threshold.value == atLeastTwoThirds) == some true

end AssemblyTest60
CNLAW-END-TESTS -/
