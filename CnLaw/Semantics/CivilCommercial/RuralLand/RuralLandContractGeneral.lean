import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 农村土地承包法总则与家庭承包发包方、承包方的权利义务

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日施行；
原文取自 `corpus/rural_land_contract_law.md`）第一章与第二章第一节。

## 覆盖条号

- 建模：第 5、6、11、13、14、15、16、17、18 条（9 条）。
- 第一章其余条文属立法目的、定义或原则：第 1、2、3、4、7、8、9、10 条；第 12 条为行政职责
  分工。盘点列为 declarative / external，本模块不为它们构造可判定谓词，只在文首说明范围。

## 建模口径

- 第 5、6 条：成员身份、本集体发包、剥夺或非法限制等事实由外部认定，本模块只判其组合。
- 第 11、18 条：非农建设须"依法批准"；批准状态为三值，批准未核定时不推定为违法、也不
  推定为合法。
- 第 13 条：按土地所有权归属三分列举候选发包主体，不判断个案中哪个组织实际适格。
- 第 14、15、17 条：明列权利、义务可判；"法律、行政法规规定的其他…"兜底项保留为待定，
  不臆造其内容。

零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.RuralLand.ContractGeneral

open CnLaw
open CnLaw.LegalModel
open CnLaw.LawSource
open CnLaw.Organization

/-! ## 法源 -/

@[legal_source] def art5Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 5, "1"⟩
  quotation := "农村集体经济组织成员有权依法承包由本集体经济组织发包的农村土地。"

@[legal_source] def art5p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 5, "2"⟩
  quotation := "任何组织和个人不得剥夺和非法限制农村集体经济组织成员承包土地的权利。"

@[legal_source] def art6Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 6, "1"⟩
  quotation := "农村土地承包，妇女与男子享有平等的权利。承包中应当保护妇女的合法权益，任何组织和个人不得剥夺、侵害妇女应当享有的土地承包经营权。"

@[legal_source] def art11Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 11, "1"⟩
  quotation := "农村土地承包经营应当遵守法律、法规，保护土地资源的合理开发和可持续利用。未经依法批准不得将承包地用于非农建设。"

@[legal_source] def art13Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 13, "1"⟩
  quotation := "农民集体所有的土地依法属于村农民集体所有的，由村集体经济组织或者村民委员会发包；已经分别属于村内两个以上农村集体经济组织的农民集体所有的，由村内各该农村集体经济组织或者村民小组发包。村集体经济组织或者村民委员会发包的，不得改变村内各集体经济组织农民集体所有的土地的所有权。"

@[legal_source] def art13p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 13, "2"⟩
  quotation := "国家所有依法由农民集体使用的农村土地，由使用该土地的农村集体经济组织、村民委员会或者村民小组发包。"

@[legal_source] def art14Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 14, "1"⟩
  quotation := "发包方享有下列权利：\n（一）发包本集体所有的或者国家所有依法由本集体使用的农村土地；\n（二）监督承包方依照承包合同约定的用途合理利用和保护土地；\n（三）制止承包方损害承包地和农业资源的行为；\n（四）法律、行政法规规定的其他权利。"

@[legal_source] def art15Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 15, "1"⟩
  quotation := "发包方承担下列义务：\n（一）维护承包方的土地承包经营权，不得非法变更、解除承包合同；\n（二）尊重承包方的生产经营自主权，不得干涉承包方依法进行正常的生产经营活动；\n（三）依照承包合同约定为承包方提供生产、技术、信息等服务；\n（四）执行县、乡（镇）土地利用总体规划，组织本集体经济组织内的农业基础设施建设；\n（五）法律、行政法规规定的其他义务。"

@[legal_source] def art16Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 16, "1"⟩
  quotation := "家庭承包的承包方是本集体经济组织的农户。"

@[legal_source] def art16p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 16, "2"⟩
  quotation := "农户内家庭成员依法平等享有承包土地的各项权益。"

@[legal_source] def art17Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 17, "1"⟩
  quotation := "承包方享有下列权利：\n（一）依法享有承包地使用、收益的权利，有权自主组织生产经营和处置产品；\n（二）依法互换、转让土地承包经营权；\n（三）依法流转土地经营权；\n（四）承包地被依法征收、征用、占用的，有权依法获得相应的补偿；\n（五）法律、行政法规规定的其他权利。"

@[legal_source] def art18Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 18, "1"⟩
  quotation := "承包方承担下列义务：\n（一）维持土地的农业用途，未经依法批准不得用于非农建设；\n（二）依法保护和合理利用土地，不得给土地造成永久性损害；\n（三）法律、行政法规规定的其他义务。"

/-! ## 第 5 条 集体经济组织成员的承包权 -/

/-- 成员身份与本集体发包同时成立时承包权成立；任一项否定则权利不成立，缺证为待定。 -/
@[legal_model] def memberContractRight (member ownCollective : FactStatus) : FactStatus :=
  member.and ownCollective

/-- 在承包权成立的基础上，剥夺或非法限制的事实成立时才成立本条第二款的干涉。 -/
@[legal_model] def memberRightInterference (member ownCollective deprives : FactStatus) : FactStatus :=
  (memberContractRight member ownCollective).and deprives

@[legal_model] def art5Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art5Text, methods := [.literal, .systematic]
     supporting := [⟨art5p2Text, .relatedProvision, "同条第二款禁止任何组织和个人剥夺、非法限制成员承包土地的权利。"⟩]
     conclusion := "本集体经济组织成员对本集体发包的农村土地享有承包权；剥夺或非法限制的事实连同权利基础成立时，构成第二款所禁止的干涉。"
     scopeNote := "只判权利基础与干涉是否成立，不判剥夺行为的具体法律责任，也不判成员身份确认标准（第六十九条授权）。"
     externalFacts := ["是否具有该农村集体经济组织成员身份", "发包土地是否属于本集体经济组织发包", "是否存在剥夺或非法限制及其非法性"] },
   memberRightInterference⟩

theorem memberContractRight_iff (m o : FactStatus) :
    memberContractRight m o = .established ↔ m = .established ∧ o = .established := by
  exact FactStatus.and_eq_established_iff m o

theorem memberRightInterference_iff (m o d : FactStatus) :
    memberRightInterference m o d = .established ↔
      m = .established ∧ o = .established ∧ d = .established := by
  cases m <;> cases o <;> cases d <;> decide

/-- 成员身份被否定时，无论发包与干涉事实如何，承包权不成立。 -/
theorem no_membership_no_right (o : FactStatus) :
    memberContractRight .negated o = .negated := by
  cases o <;> rfl

/-- 干涉事实未核定时，结果为待定，不能径行认定成立或不成立。 -/
theorem interference_boundary :
    memberRightInterference .established .established .undetermined = .undetermined ∧
    memberRightInterference .established .established .negated = .negated ∧
    memberRightInterference .established .established .established = .established := by
  decide

/-! ## 第 6 条 妇女平等承包权 -/

/-- 妇女、应有权益、剥夺或侵害三项事实同时成立时，成立本条禁止的侵害。 -/
@[legal_model] def womanProtectionBreach (woman entitled deprived : FactStatus) : FactStatus :=
  (woman.and entitled).and deprived

@[legal_model] def art6Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art6Text, methods := [.literal]
     conclusion := "妇女在承包中与男子平等享有权利；妇女、其土地承包经营权以及剥夺、侵害事实均成立时，成立本条禁止的侵害。"
     scopeNote := "仅判禁止性分支；平等权的具体实现与救济由其他条文调整，不在此作裁判。"
     externalFacts := ["承包人是否为妇女", "妇女是否依法享有相应土地承包经营权", "是否存在剥夺或侵害行为"] },
   womanProtectionBreach⟩

theorem womanProtectionBreach_iff (w e d : FactStatus) :
    womanProtectionBreach w e d = .established ↔
      w = .established ∧ e = .established ∧ d = .established := by
  cases w <;> cases e <;> cases d <;> decide

/-- 主体非妇女时，本条特别保护分支不成立。 -/
theorem not_woman_no_special_breach (e d : FactStatus) :
    womanProtectionBreach .negated e d = .negated := by
  cases e <;> cases d <;> rfl

theorem womanProtectionBreach_boundary :
    womanProtectionBreach .established .established .undetermined = .undetermined ∧
    womanProtectionBreach .established .established .established = .established := by
  decide

/-! ## 第 11 条 承包经营与农地用途 -/

/-- 第一项为未经依法批准进行非农建设的禁止状态，第二项为已获批准的状态。 -/
@[legal_model] def nonAgriStatus (use approval : FactStatus) : FactStatus × FactStatus :=
  let forbidden := use.and approval.not
  let permitted := use.and approval
  (forbidden, permitted)

@[legal_model] def art11Binding : LegalModel
    (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := art11Text, methods := [.literal]
     conclusion := "承包地用于非农建设且未取得依法批准时，落入未经批准不得非农建设的禁止；同时具备用途与批准事实时为获准状态。"
     scopeNote := "只判用途与批准两项事实的组合；合法用途本身、保护义务与第二款鼓励条款不在此判。"
     externalFacts := ["承包地是否实际用于非农建设", "是否已依法取得批准及其效力"] },
   nonAgriStatus⟩

theorem nonAgri_forbidden_iff (u a : FactStatus) :
    (nonAgriStatus u a).1 = .established ↔ u = .established ∧ a = .negated := by
  cases u <;> cases a <;> decide

theorem nonAgri_permitted_iff (u a : FactStatus) :
    (nonAgriStatus u a).2 = .established ↔ u = .established ∧ a = .established := by
  cases u <;> cases a <;> decide

/-- 同一用途与批准状态下，禁止与获准不能同时成立。 -/
theorem nonAgri_exclusive (u a : FactStatus) :
    (nonAgriStatus u a).1 = .established → (nonAgriStatus u a).2 ≠ .established := by
  cases u <;> cases a <;> decide

/-- 批准事实未核定时，禁止与获准均为待定，不作有罪或无罪推定。 -/
theorem nonAgri_pending :
    (nonAgriStatus .established .undetermined).1 = .undetermined ∧
    (nonAgriStatus .established .undetermined).2 = .undetermined := by
  decide

/-! ## 第 13 条 发包方的确定 -/

/-- 第十三条区分的三种土地所有权归属形态。 -/
@[legal_auxiliary "第十三条土地所有权归属形态的分类标签，仅用于定位发包方，本身不作法律判断"]
inductive LandOwnership where
  | village
  | internalCollectives
  | stateUsed
  deriving DecidableEq, Repr

/-- 第十三条列明的发包主体类别。 -/
@[legal_auxiliary "第十三条发包主体的分类标签，仅作文本分类，本身不作法律判断"]
inductive Issuer where
  | villageEconomy
  | villagersCommittee
  | villagersGroup
  | internalEconomy
  | stateUserEconomy
  deriving DecidableEq, Repr

/-- 按所有权归属形态列举候选发包方；不判断个案中具体哪个组织实际发包。 -/
@[legal_model] def statutoryIssuers : LandOwnership → List Issuer
  | .village => [.villageEconomy, .villagersCommittee]
  | .internalCollectives => [.internalEconomy, .villagersGroup]
  | .stateUsed => [.stateUserEconomy, .villagersCommittee, .villagersGroup]

@[legal_model] def art13Binding : LegalModel (LandOwnership → List Issuer) :=
  ⟨{ source := art13Text, methods := [.literal, .systematic]
     supporting := [⟨art13p2Text, .relatedProvision, "第二款规定国家所有依法由农民集体使用的农村土地的候选发包方。"⟩]
     conclusion := "村农民集体所有的，候选为村集体经济组织或村民委员会；村内两个以上集体经济组织的农民集体所有的，候选为各该集体经济组织或村民小组；国家所有依法由农民集体使用的，候选为使用该土地的集体经济组织、村民委员会或村民小组。"
     scopeNote := "只列候选主体；村集体经济组织或村民委员会发包不得改变村内各集体所有权这一禁止以说明承载，不构造独立判断。"
     externalFacts := ["土地的所有权归属形态", "村内是否存在两个以上集体经济组织", "国有土地的实际使用主体"] },
   statutoryIssuers⟩

theorem village_issuers :
    statutoryIssuers .village = [.villageEconomy, .villagersCommittee] := rfl

theorem internal_issuers :
    statutoryIssuers .internalCollectives = [.internalEconomy, .villagersGroup] := rfl

theorem state_issuers :
    statutoryIssuers .stateUsed = [.stateUserEconomy, .villagersCommittee, .villagersGroup] := rfl

theorem issuers_nonempty (o : LandOwnership) : 0 < (statutoryIssuers o).length := by
  cases o <;> decide

/-- 两种集体所有权形态的候选主体集合不相同。 -/
theorem village_internal_distinct :
    statutoryIssuers .village ≠ statutoryIssuers .internalCollectives := by
  decide

/-! ## 第 14 条 发包方的权利 -/

/-- 第十四条四类权利的分类标签。 -/
@[legal_auxiliary "第十四条发包方权利类别，仅作文本分类"]
inductive AwardeeRight where
  | awardLand
  | superviseUse
  | stopHarm
  | otherStatutory
  deriving DecidableEq, Repr

/-- 发包方及承包方损害承包地和农业资源两项事实成立时，成立制止权的触发条件。 -/
@[legal_model] def awardeeMayStop (awardee harm : FactStatus) : FactStatus :=
  awardee.and harm

/-- 按权利类别给出触发状态；兜底项保留待定。harm 仅用于制止权，其余项忽略。 -/
@[legal_model] def awardeeRightStatus (r : AwardeeRight) (awardee harm : FactStatus) : FactStatus :=
  match r with
  | .stopHarm => awardeeMayStop awardee harm
  | .awardLand | .superviseUse => awardee
  | .otherStatutory => .undetermined

@[legal_model] def art14Binding : LegalModel
    (AwardeeRight → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art14Text, methods := [.literal]
     conclusion := "发包方发包本集体所有或国家所有依法由本集体使用的土地、监督承包方按约定用途合理利用保护土地、制止损害承包地和农业资源的行为；前三项以发包方身份为基础，兜底项留待法律法规填充。"
     scopeNote := "监督权以发包方身份为条件，不额外要求已发生违约；制止权另须损害事实。兜底项不作推定。"
     externalFacts := ["是否为该土地的发包方", "承包方是否损害承包地或农业资源"] },
   awardeeRightStatus⟩

theorem awardeeMayStop_iff (a h : FactStatus) :
    awardeeMayStop a h = .established ↔ a = .established ∧ h = .established := by
  exact FactStatus.and_eq_established_iff a h

theorem awardeeRightStatus_explicit_iff (r : AwardeeRight) (a h : FactStatus)
    (hr : r = .awardLand ∨ r = .superviseUse ∨ r = .stopHarm) :
    (awardeeRightStatus r a h = .established ↔ a = .established ∧
      (r = .awardLand ∨ r = .superviseUse ∨ h = .established)) := by
  rcases hr with rfl | rfl | rfl
  · simp [awardeeRightStatus]
  · simp [awardeeRightStatus]
  · simp [awardeeRightStatus, awardeeMayStop, FactStatus.and_eq_established_iff]

/-- 兜底项不推定具体权利内容。 -/
theorem awardeeRightStatus_other (a h : FactStatus) :
    awardeeRightStatus .otherStatutory a h = .undetermined := rfl

theorem awardeeRightStatus_unknown (a : FactStatus) :
    awardeeRightStatus .superviseUse a .undetermined = a := by
  rfl

/-! ## 第 15 条 发包方的义务 -/

/-- 第十五条五类义务的分类标签。 -/
@[legal_auxiliary "第十五条发包方义务类别，仅作文本分类"]
inductive AwardeeDuty where
  | protectRight
  | respectAutonomy
  | provideService
  | implementPlan
  | otherStatutory
  deriving DecidableEq, Repr

/-- 明列义务违反时状态为发包方身份与违反事实的合取；兜底项保留待定。 -/
@[legal_model] def awardeeDutyStatus (d : AwardeeDuty) (awardee fact : FactStatus) : FactStatus :=
  match d with
  | .otherStatutory => .undetermined
  | _ => awardee.and fact

@[legal_model] def art15Binding : LegalModel
    (AwardeeDuty → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art15Text, methods := [.literal]
     conclusion := "发包方承担维护承包经营权、尊重经营自主权、按合同提供生产技术服务、执行土地利用总体规划并组织农业基础设施建设等义务；明列义务以发包方身份与违反事实为要件，兜底项留待法律法规填充。"
     scopeNote := "仅判明列义务的违反是否成立，不判变更或解除合同、干涉经营的效力与责任；第四项规划与基础设施由外部认定。"
     externalFacts := ["是否为发包方", "是否存在非法变更或解除合同、干涉正常经营、未按约定提供服务、未执行规划或未组织基础设施建设等违反事实"] },
   awardeeDutyStatus⟩

theorem awardeeDutyStatus_iff (d : AwardeeDuty) (a f : FactStatus) :
    awardeeDutyStatus d a f = .established ↔
      d ≠ .otherStatutory ∧ a = .established ∧ f = .established := by
  cases d <;> simp [awardeeDutyStatus, FactStatus.and_eq_established_iff]

theorem awardeeDutyStatus_other (a f : FactStatus) :
    awardeeDutyStatus .otherStatutory a f = .undetermined := rfl

/-- 违反事实未核定时，明列义务的违反不成立也不否定。 -/
theorem awardeeDutyStatus_unknown (d : AwardeeDuty) (hd : d ≠ .otherStatutory) :
    awardeeDutyStatus d .established .undetermined = .undetermined := by
  cases d <;> first | contradiction | rfl

/-! ## 第 16 条 承包方与家庭成员 -/

/-- 农户主体与本集体经济组织身份同时成立时，具备家庭承包承包方资格。 -/
@[legal_model] def familyContractor (household member : FactStatus) : FactStatus :=
  household.and member

/-- 家庭成员身份与该成员权益被否定的事实同时成立时，成立侵害。 -/
@[legal_model] def familyEqualRightsBreach (familyMember denial : FactStatus) : FactStatus :=
  familyMember.and denial

@[legal_model] def art16p1Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art16Text, methods := [.literal]
     conclusion := "家庭承包的承包方为本集体经济组织的农户，须同时具备农户身份与本集体经济组织成员资格的集体归属。"
     scopeNote := "只判承包方资格；农户内部的权益分配在第二款另判。"
     externalFacts := ["是否为本集体经济组织的农户", "农户是否属于该集体经济组织"] },
   familyContractor⟩

@[legal_model] def art16p2Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art16p2Text, methods := [.literal]
     conclusion := "农户内家庭成员依法平等享有承包土地的各项权益；家庭成员身份成立且平等权益被否定时成立侵害。"
     scopeNote := "只判家庭成员平等权益的侵害是否成立，不判成员身份确认标准。"
     externalFacts := ["是否为农户内家庭成员", "是否存在依法应享权益被否定的事实"] },
   familyEqualRightsBreach⟩

theorem familyContractor_iff (h m : FactStatus) :
    familyContractor h m = .established ↔ h = .established ∧ m = .established := by
  exact FactStatus.and_eq_established_iff h m

/-- 农户身份被否定时不具备承包方资格。 -/
theorem household_required (m : FactStatus) :
    familyContractor .negated m = .negated := by
  cases m <;> rfl

theorem familyEqualRightsBreach_iff (f d : FactStatus) :
    familyEqualRightsBreach f d = .established ↔ f = .established ∧ d = .established := by
  exact FactStatus.and_eq_established_iff f d

/-- 非家庭成员不适用本款特别保护分支。 -/
theorem equal_rights_requires_family_member (d : FactStatus) :
    familyEqualRightsBreach .negated d = .negated := by
  cases d <;> rfl

/-! ## 第 17 条 承包方的权利 -/

/-- 第十七条五类权利的分类标签。 -/
@[legal_auxiliary "第十七条承包方权利类别，仅作文本分类"]
inductive ContractorRight where
  | useProfit
  | exchangeTransfer
  | transferManagement
  | compensation
  | otherStatutory
  deriving DecidableEq, Repr

/-- 承包方身份与承包地被依法征收、征用、占用事实成立时，成立补偿请求权前提。 -/
@[legal_model] def compensationRight (contractor taken : FactStatus) : FactStatus :=
  contractor.and taken

/-- 明列权利以承包方身份与相应法定事实的合取为条件；征收补偿项复用 compensationRight；兜底项待定。 -/
@[legal_model] def contractorRightStatus (r : ContractorRight)
    (contractor fact : FactStatus) : FactStatus :=
  match r with
  | .useProfit | .exchangeTransfer | .transferManagement => contractor.and fact
  | .compensation => compensationRight contractor fact
  | .otherStatutory => .undetermined

@[legal_model] def art17Binding : LegalModel
    (ContractorRight → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art17Text, methods := [.literal]
     conclusion := "承包方享有使用收益与自主经营处置产品、依法互换转让承包经营权、依法流转经营权、承包地被依法征收征用占用时获得补偿等权利；兜底项留待法律法规填充。"
     scopeNote := "只判权利触发要件；'依法'所要求的程序与条件由外部事实核定，兜底项不作推定。"
     externalFacts := ["是否为承包方", "使用收益、互换转让、流转、征收征用占用等相应事实及其合法性"] },
   contractorRightStatus⟩

theorem contractorRightStatus_iff (r : ContractorRight) (c f : FactStatus)
    (hr : r ≠ .otherStatutory) :
    contractorRightStatus r c f = .established ↔ c = .established ∧ f = .established := by
  cases r <;> first | contradiction |
    simp [contractorRightStatus, compensationRight, FactStatus.and_eq_established_iff]

theorem contractorRightStatus_other (c f : FactStatus) :
    contractorRightStatus .otherStatutory c f = .undetermined := rfl

theorem compensationRight_iff (c t : FactStatus) :
    compensationRight c t = .established ↔ c = .established ∧ t = .established := by
  exact FactStatus.and_eq_established_iff c t

/-! ## 第 18 条 承包方的义务 -/

/-- 未经批准非农建设与永久性损害两项事实任一成立，即成立义务违反。 -/
@[legal_model] def contractorBreach (nonAgri approval damage : FactStatus) : FactStatus :=
  (nonAgri.and approval.not).or damage

@[legal_model] def art18Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art18Text, methods := [.literal]
     conclusion := "承包方维持土地农业用途、未经依法批准不得用于非农建设、不得给土地造成永久性损害；未经批准非农建设或永久性损害任一成立即违反义务，兜底项留待法律法规填充。"
     scopeNote := "仅判违反是否成立，不判行政处罚或赔偿责任；永久性损害与农业用途改变的事实由外部认定。"
     externalFacts := ["承包地是否用于非农建设", "是否已依法取得批准", "是否给土地造成永久性损害"] },
   contractorBreach⟩

theorem contractorBreach_iff (u a d : FactStatus) :
    contractorBreach u a d = .established ↔
      (u = .established ∧ a = .negated) ∨ d = .established := by
  cases u <;> cases a <;> cases d <;> decide

/-- 永久性损害成立时，即使批准与用途事实未定，义务违反仍成立。 -/
theorem damage_sufficient (u a : FactStatus) :
    contractorBreach u a .established = .established := by
  cases u <;> cases a <;> rfl

/-- 未改变农业用途且无永久性损害时，义务违反不成立。 -/
theorem no_breach_when_approved (a : FactStatus) :
    contractorBreach .negated a .negated = .negated := by
  cases a <;> rfl

/-- 批准事实未核定时，非农用途项为待定，结果随着永久性损害事实而定。 -/
theorem approval_pending (d : FactStatus) :
    contractorBreach .established .undetermined d = d.or .undetermined := by
  cases d <;> rfl

/-! ## 法源与模型登记 -/

/-- 本模块全部实质判断的统一登记，把法源、解释与判断闭合于同一模型。 -/
@[legal_model] def moduleJudgments :=
  (memberContractRight, memberRightInterference, womanProtectionBreach,
   nonAgriStatus, statutoryIssuers, awardeeMayStop, awardeeRightStatus,
   awardeeDutyStatus, familyContractor, familyEqualRightsBreach,
   compensationRight, contractorRightStatus, contractorBreach)

/-- 完整法律模型：模型值为 `moduleJudgments` 登记的判断元组，法源、解释方法与
外部事实分层登记。α 为整个判断元组类型，不是 Unit。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art5Text, methods := [.literal, .systematic, .purposive]
      supporting :=
        [⟨art5p2Text, .relatedProvision, "第五条第二款禁止剥夺、非法限制成员承包土地的权利。"⟩,
         ⟨art6Text, .relatedProvision, "第六条保障妇女平等承包权。"⟩,
         ⟨art11Text, .relatedProvision, "第十一条规定遵守法律法规与未经批准不得非农建设。"⟩,
         ⟨art13Text, .relatedProvision, "第十三条按所有权归属确定发包方。"⟩,
         ⟨art13p2Text, .relatedProvision, "第十三条第二款规定国家所有依法由农民集体使用土地的候选发包方。"⟩,
         ⟨art14Text, .relatedProvision, "第十四条列举发包方权利。"⟩,
         ⟨art15Text, .relatedProvision, "第十五条列举发包方义务。"⟩,
         ⟨art16Text, .relatedProvision, "第十六条第一款限定家庭承包承包方为本集体经济组织农户。"⟩,
         ⟨art16p2Text, .relatedProvision, "第十六条第二款规定农户内家庭成员平等享有承包土地权益。"⟩,
         ⟨art17Text, .relatedProvision, "第十七条列举承包方权利。"⟩,
         ⟨art18Text, .relatedProvision, "第十八条列举承包方义务。"⟩]
      conclusion := "本模块核验农村土地承包法第一章与第二章第一节的可判定条款（第 5、6、11、13 至 18 条）：集体经济组织成员享有本集体发包土地的承包权，禁止剥夺或非法限制；妇女平等承包权受保护；承包地非农建设须经依法批准；发包方按土地所有权归属形态确定；发包方与承包方分别享有权利、承担义务，承包方为本集体经济组织农户且农户内家庭成员平等享有承包土地权益。"
      scopeNote := "覆盖第一章与第二章第一节共 18 条，其中 9 条建模；第 1、2、3、4、7、8、9、10 条为立法目的、定义或原则，第 12 条为行政职责分工，不构造可判定谓词。第 14、15、17、18 条的兜底项保留为待定。"
      assumptions := ["成员身份、集体经济组织层级与审批状态均按三值事实输入，缺证保持待定，不作有罪推定",
        "第 14、15、17、18 条的兜底项不推定内容，统一输出待定",
        "第 13 条只列候选发包方，不判断个案中哪一个组织实际行使发包权"]
      externalFacts := ["农村集体经济组织成员身份及农户、家庭成员身份",
        "土地所有权归属形态与村内集体经济组织的设置",
        "是否经依法批准将承包地用于非农建设",
        "是否存在剥夺、非法限制、侵害妇女承包权、非法变更或解除合同、干涉经营、损害承包地等事实",
        "是否给土地造成永久性损害"] }
    moduleJudgments

end CnLaw.Semantics.RuralLand.ContractGeneral
