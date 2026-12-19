import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国城乡规划法》第58至63、67、69条 · 法律责任触发与罚款档次

2019年4月23日第二次修正并施行本（版本键2019-04-23，
与既有 UrbanPlanning 模块一致），全法共70条。原文逐字
核对仓库固定镜像的逐条规范层
（CnLawNational.N.Administrative.S050）；镜像将列举项与
分句分字段存放的条文，引文按各字段拼合的完整原文
核对，待语料修复后复核。

本专题只核八处：第58条应当编制而未组织编制、未按
法定程序编制审批修改的责令改正、通报批评与处分；
第59条委托不具有相应资质等级的单位编制的责令改正、
通报批评与处分；第60条镇人民政府或者县级以上人民
政府城乡规划主管部门列举行为的责令改正、通报批评
与处分；第61条县级以上人民政府有关部门三项列举
行为的责令改正、通报批评与处分；第62条城乡规划
编制单位两类列举行为、未依法取得资质证书承揽、以
欺骗手段取得资质证书承揽的罚款档次与处置；第63条
取得资质证书后不再符合相应资质条件的责令限期改正
与逾期降低资质等级或者吊销资质证书；第67条未在
竣工验收后六个月内报送资料的责令限期补报与逾期
罚款；第69条构成犯罪的刑事责任。

既有登记第8、15、16、22、26、27、36、37、38、40、43、
44、50、64条不重证，在审专题涉第64至66、68条亦不在
本专题内，故第64条违法建设处置、第65条乡村建设
处置、第66条临时建设处置、第68条强制措施不在内。
第70条施行不在本专题内，施行条款不另写本地日期
比较。第60条列举项镜像未逐项存放，以明示限定为
第60条列举行为之一的外部事实入参，未逐项建模并
披露，待语料修复后复核。

金额约定：合同约定的规划编制费与罚款区间均以整数
分计、档次含本数，一倍以上二倍以下即编制费至二倍
编制费，一万元以上五万元以下即1000000分至5000000分。
负编制费为非法输入，只使依赖该金额的罚款区间无
结果，不污染责令改正、吊销、赔偿等不依赖金额的
触发。并列行为、并列主体、并列处置逐项独立入参；
情节严重、逾期、造成损失、构成犯罪等附加事实未定
时只影响依赖该事实的结论，强三值析取中任一分支
确立时结论即确立，不把未定当作否定。六个月期间以
明示限定起算点的外部事实入参，期间计算细则不在
结论内。多项结论依次对应各模型结论与范围说明
列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.UrbanPlanning.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 三项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineOneTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与两项触发结论。 -/
@[legal_model] structure FineTwoTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与四项触发结论。 -/
@[legal_model] structure FineFourTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "门控事实确立时才给出罚款区间，未确立时无结果不编码零罚款"]
def gatedFine (status : FactStatus) (floor ceiling : Int) :
    Option FineRange :=
  match status with
  | .established => some ⟨floor, ceiling⟩
  | _ => none

@[legal_auxiliary "编制费一倍以上二倍以下罚款，负编制费为非法输入无结果"]
def multipleFine (status : FactStatus) (fee : Int) :
    Option FineRange :=
  if fee < 0 then none
  else gatedFine status fee (2 * fee)

@[legal_auxiliary "门控罚款区间有结果的充要条件，供各条刻画证明"]
theorem gatedFine_eq_some_iff {status : FactStatus}
    {floor ceiling : Int} {range : FineRange} :
    gatedFine status floor ceiling = some range ↔
      status = .established ∧ range = ⟨floor, ceiling⟩ := by
  cases status <;> simp [gatedFine, eq_comm]

@[legal_auxiliary "一倍至二倍罚款有结果的充要条件，含负编制费非法输入拦截"]
theorem multipleFine_eq_some_iff {status : FactStatus}
    {fee : Int} {range : FineRange} :
    multipleFine status fee = some range ↔
      status = .established ∧ 0 ≤ fee ∧
        range = ⟨fee, 2 * fee⟩ := by
  by_cases hneg : fee < 0
  · simp only [multipleFine, ite_eq_left hneg, reduceCtorEq, false_iff]
    omega
  · simp only [multipleFine, ite_eq_right hneg, gatedFine_eq_some_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega, h2⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]


@[legal_model] def article58 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 58 "1"
        "对依法应当编制城乡规划而未组织编制，或者未按法定程序编制、审批、修改城乡规划的，由上级人民政府责令改正，通报批评；对有关人民政府负责人和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "依法应当编制城乡规划而未组织编制，或者未按法定程序编制、审批、修改城乡规划任一确立时，上级人民政府触发责令改正、通报批评，并触发对有关人民政府负责人和其他直接责任人员依法给予处分。"
     scopeNote := "只核第58条责令改正、通报批评、有关人民政府负责人和其他直接责任人员处分三项触发，依次为第一至第三项结论；应当编制与未组织编制合取，未按法定程序编制、审批、修改逐项独立入参。"
     externalFacts := ["是否依法应当编制城乡规划",
       "是否未组织编制城乡规划",
       "是否未按法定程序编制城乡规划",
       "是否未按法定程序审批城乡规划",
       "是否未按法定程序修改城乡规划"] },
   fun dutyToCompile notOrganized procedureViolationCompile procedureViolationApprove procedureViolationModify =>
     ⟨((dutyToCompile.and notOrganized).or ((procedureViolationCompile.or procedureViolationApprove).or procedureViolationModify)), ((dutyToCompile.and notOrganized).or ((procedureViolationCompile.or procedureViolationApprove).or procedureViolationModify)), ((dutyToCompile.and notOrganized).or ((procedureViolationCompile.or procedureViolationApprove).or procedureViolationModify))⟩⟩

theorem article58_established :
    (article58.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article58.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article58.expected .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article58_gates :
    (article58.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article58.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article58.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article58.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article58.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article58.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article58_characterization (dutyToCompile : FactStatus) (notOrganized : FactStatus) (procedureViolationCompile : FactStatus) (procedureViolationApprove : FactStatus) (procedureViolationModify : FactStatus) :
    ((article58.expected dutyToCompile notOrganized procedureViolationCompile procedureViolationApprove procedureViolationModify).firstTrigger = .established ↔
        ((dutyToCompile = .established ∧ notOrganized = .established) ∨ ((procedureViolationCompile = .established ∨ procedureViolationApprove = .established) ∨ procedureViolationModify = .established))) ∧
      ((article58.expected dutyToCompile notOrganized procedureViolationCompile procedureViolationApprove procedureViolationModify).secondTrigger = .established ↔
        ((dutyToCompile = .established ∧ notOrganized = .established) ∨ ((procedureViolationCompile = .established ∨ procedureViolationApprove = .established) ∨ procedureViolationModify = .established))) ∧
      ((article58.expected dutyToCompile notOrganized procedureViolationCompile procedureViolationApprove procedureViolationModify).thirdTrigger = .established ↔
        ((dutyToCompile = .established ∧ notOrganized = .established) ∨ ((procedureViolationCompile = .established ∨ procedureViolationApprove = .established) ∨ procedureViolationModify = .established))) := by
  simp [article58, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article59 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 59 "1"
        "城乡规划组织编制机关委托不具有相应资质等级的单位编制城乡规划的，由上级人民政府责令改正，通报批评；对有关人民政府负责人和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "城乡规划组织编制机关委托不具有相应资质等级的单位编制城乡规划时，上级人民政府触发责令改正、通报批评，并触发对有关人民政府负责人和其他直接责任人员依法给予处分。"
     scopeNote := "只核第59条责令改正、通报批评、有关人民政府负责人和其他直接责任人员处分三项触发，依次为第一至第三项结论；委托与受托单位不具有相应资质等级逐项独立入参并合取。"
     externalFacts := ["城乡规划组织编制机关是否委托单位编制城乡规划",
       "受托单位是否不具有相应资质等级"] },
   fun entrusted entrusteeLacksGrade =>
     ⟨(entrusted.and entrusteeLacksGrade), (entrusted.and entrusteeLacksGrade), (entrusted.and entrusteeLacksGrade)⟩⟩

theorem article59_established :
    (article59.expected .established .established).firstTrigger = .established ∧
      (article59.expected .established .established).secondTrigger = .established ∧
      (article59.expected .established .established).thirdTrigger = .established := by
  decide

theorem article59_gates :
    (article59.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article59.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article59.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article59.expected .negated .negated).firstTrigger = .negated ∧
      (article59.expected .negated .negated).secondTrigger = .negated ∧
      (article59.expected .negated .negated).thirdTrigger = .negated := by
  decide

theorem article59_characterization (entrusted : FactStatus) (entrusteeLacksGrade : FactStatus) :
    ((article59.expected entrusted entrusteeLacksGrade).firstTrigger = .established ↔
        (entrusted = .established ∧ entrusteeLacksGrade = .established)) ∧
      ((article59.expected entrusted entrusteeLacksGrade).secondTrigger = .established ↔
        (entrusted = .established ∧ entrusteeLacksGrade = .established)) ∧
      ((article59.expected entrusted entrusteeLacksGrade).thirdTrigger = .established ↔
        (entrusted = .established ∧ entrusteeLacksGrade = .established)) := by
  simp [article59, factStatus_and_established_iff]


@[legal_model] def article60 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 60 "1"
        "镇人民政府或者县级以上人民政府城乡规划主管部门有下列行为之一的，由本级人民政府、上级人民政府城乡规划主管部门或者监察机关依据职权责令改正，通报批评；对直接负责的主管人员和其他直接责任人员依法给予处分："
     methods := [.literal]
     conclusion := "镇人民政府或者县级以上人民政府城乡规划主管部门有第60条列举行为之一时，触发由本级人民政府、上级人民政府城乡规划主管部门或者监察机关依据职权责令改正、通报批评，并触发对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第60条责令改正、通报批评、直接负责的主管人员和其他直接责任人员处分三项触发，依次为第一至第三项结论；两类主体逐项独立入参，列举行为以明示限定为第60条列举行为之一的外部事实入参，镜像未逐项存放列举项故未逐项建模，待语料修复后复核。"
     externalFacts := ["主体是否为镇人民政府",
       "主体是否为县级以上人民政府城乡规划主管部门",
       "是否实施第60条列举行为之一"] },
   fun townGovernment countyPlanningDepartment enumeratedAct60 =>
     ⟨((townGovernment.or countyPlanningDepartment).and enumeratedAct60), ((townGovernment.or countyPlanningDepartment).and enumeratedAct60), ((townGovernment.or countyPlanningDepartment).and enumeratedAct60)⟩⟩

theorem article60_established :
    (article60.expected .established .established .established).firstTrigger = .established ∧
      (article60.expected .established .established .established).secondTrigger = .established ∧
      (article60.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article60_gates :
    (article60.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article60.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article60.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article60.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article60.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article60.expected .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article60_characterization (townGovernment : FactStatus) (countyPlanningDepartment : FactStatus) (enumeratedAct60 : FactStatus) :
    ((article60.expected townGovernment countyPlanningDepartment enumeratedAct60).firstTrigger = .established ↔
        ((townGovernment = .established ∨ countyPlanningDepartment = .established) ∧ enumeratedAct60 = .established)) ∧
      ((article60.expected townGovernment countyPlanningDepartment enumeratedAct60).secondTrigger = .established ↔
        ((townGovernment = .established ∨ countyPlanningDepartment = .established) ∧ enumeratedAct60 = .established)) ∧
      ((article60.expected townGovernment countyPlanningDepartment enumeratedAct60).thirdTrigger = .established ↔
        ((townGovernment = .established ∨ countyPlanningDepartment = .established) ∧ enumeratedAct60 = .established)) := by
  simp [article60, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article61 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 61 "1"
        "县级以上人民政府有关部门有下列行为之一的，由本级人民政府或者上级人民政府有关部门责令改正，通报批评；对直接负责的主管人员和其他直接责任人员依法给予处分：对未依法取得选址意见书的建设项目核发建设项目批准文件的；未依法在国有土地使用权出让合同中确定规划条件或者改变国有土地使用权出让合同中依法确定的规划条件的；对未依法取得建设用地规划许可证的建设单位划拨国有土地使用权的。"
     methods := [.literal]
     conclusion := "县级以上人民政府有关部门有第61条列举行为之一时，触发由本级人民政府或者上级人民政府有关部门责令改正、通报批评，并触发对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第61条责令改正、通报批评、直接负责的主管人员和其他直接责任人员处分三项触发，依次为第一至第三项结论；主体类别明示入参，三项列举中第二项未确定规划条件与改变规划条件拆为两个独立入参。"
     externalFacts := ["主体是否为县级以上人民政府有关部门",
       "是否对未依法取得选址意见书的建设项目核发建设项目批准文件",
       "是否未依法在国有土地使用权出让合同中确定规划条件",
       "是否改变国有土地使用权出让合同中依法确定的规划条件",
       "是否对未依法取得建设用地规划许可证的建设单位划拨国有土地使用权"] },
   fun countyDepartment approveWithoutSitingOpinion noPlanningConditionsInContract changePlanningConditionsInContract allocateWithoutLandPermit =>
     ⟨(countyDepartment.and (((approveWithoutSitingOpinion.or noPlanningConditionsInContract).or changePlanningConditionsInContract).or allocateWithoutLandPermit)), (countyDepartment.and (((approveWithoutSitingOpinion.or noPlanningConditionsInContract).or changePlanningConditionsInContract).or allocateWithoutLandPermit)), (countyDepartment.and (((approveWithoutSitingOpinion.or noPlanningConditionsInContract).or changePlanningConditionsInContract).or allocateWithoutLandPermit))⟩⟩

theorem article61_established :
    (article61.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article61.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article61.expected .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article61_gates :
    (article61.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article61.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article61.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article61.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article61.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article61.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article61_characterization (countyDepartment : FactStatus) (approveWithoutSitingOpinion : FactStatus) (noPlanningConditionsInContract : FactStatus) (changePlanningConditionsInContract : FactStatus) (allocateWithoutLandPermit : FactStatus) :
    ((article61.expected countyDepartment approveWithoutSitingOpinion noPlanningConditionsInContract changePlanningConditionsInContract allocateWithoutLandPermit).firstTrigger = .established ↔
        (countyDepartment = .established ∧ (((approveWithoutSitingOpinion = .established ∨ noPlanningConditionsInContract = .established) ∨ changePlanningConditionsInContract = .established) ∨ allocateWithoutLandPermit = .established))) ∧
      ((article61.expected countyDepartment approveWithoutSitingOpinion noPlanningConditionsInContract changePlanningConditionsInContract allocateWithoutLandPermit).secondTrigger = .established ↔
        (countyDepartment = .established ∧ (((approveWithoutSitingOpinion = .established ∨ noPlanningConditionsInContract = .established) ∨ changePlanningConditionsInContract = .established) ∨ allocateWithoutLandPermit = .established))) ∧
      ((article61.expected countyDepartment approveWithoutSitingOpinion noPlanningConditionsInContract changePlanningConditionsInContract allocateWithoutLandPermit).thirdTrigger = .established ↔
        (countyDepartment = .established ∧ (((approveWithoutSitingOpinion = .established ∨ noPlanningConditionsInContract = .established) ∨ changePlanningConditionsInContract = .established) ∨ allocateWithoutLandPermit = .established))) := by
  simp [article61, factStatus_or_established_iff, factStatus_and_established_iff]


@[legal_model] def article62Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Int → FineFourTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 62 "1"
        "城乡规划编制单位有下列行为之一的，由所在地城市、县人民政府城乡规划主管部门责令限期改正，处合同约定的规划编制费一倍以上二倍以下的罚款；情节严重的，责令停业整顿，由原发证机关降低资质等级或者吊销资质证书；造成损失的，依法承担赔偿责任：超越资质等级许可的范围承揽城乡规划编制工作的；违反国家有关标准编制城乡规划的。"
     methods := [.literal]
     conclusion := "城乡规划编制单位超越资质等级许可的范围承揽城乡规划编制工作，或者违反国家有关标准编制城乡规划任一确立时，触发责令限期改正与合同约定的规划编制费一倍以上二倍以下的罚款；情节严重另触发责令停业整顿、降低资质等级或者吊销资质证书，造成损失另触发依法承担赔偿责任。"
     scopeNote := "只核第62条第1款罚款区间与责令限期改正、责令停业整顿、降低资质等级或者吊销资质证书、赔偿责任四项触发，罚款为第一项结论的区间字段，其余依次为第一至第四项触发；两类列举行为逐项独立入参，编制费以整数分计、档次含本数，负编制费只使罚款区间无结果不污染触发，降低与吊销的实际选择不在本结论内。"
     externalFacts := ["城乡规划编制单位是否超越资质等级许可的范围承揽城乡规划编制工作",
       "城乡规划编制单位是否违反国家有关标准编制城乡规划",
       "是否情节严重",
       "是否造成损失",
       "合同约定的规划编制费（整数分）"] },
   fun beyondQualificationScope violateNationalStandards seriousCircumstances lossCaused contractFeeCents =>
     ⟨multipleFine (beyondQualificationScope.or violateNationalStandards) contractFeeCents, (beyondQualificationScope.or violateNationalStandards), ((beyondQualificationScope.or violateNationalStandards).and seriousCircumstances), ((beyondQualificationScope.or violateNationalStandards).and seriousCircumstances), ((beyondQualificationScope.or violateNationalStandards).and lossCaused)⟩⟩

theorem article62Paragraph1_established :
    (article62Paragraph1.expected .established .established .established .established 100).fine = some ⟨100, 200⟩ ∧
      (article62Paragraph1.expected .established .established .established .established 100).firstTrigger = .established ∧
      (article62Paragraph1.expected .established .established .established .established 100).secondTrigger = .established ∧
      (article62Paragraph1.expected .established .established .established .established 100).thirdTrigger = .established ∧
      (article62Paragraph1.expected .established .established .established .established 100).fourthTrigger = .established := by
  decide

theorem article62Paragraph1_gates :
    (article62Paragraph1.expected .undetermined .undetermined .undetermined .undetermined 100).fine = none ∧
      (article62Paragraph1.expected .undetermined .undetermined .undetermined .undetermined 100).firstTrigger = .undetermined ∧
      (article62Paragraph1.expected .undetermined .undetermined .undetermined .undetermined 100).secondTrigger = .undetermined ∧
      (article62Paragraph1.expected .undetermined .undetermined .undetermined .undetermined 100).thirdTrigger = .undetermined ∧
      (article62Paragraph1.expected .undetermined .undetermined .undetermined .undetermined 100).fourthTrigger = .undetermined ∧
      (article62Paragraph1.expected .negated .negated .negated .negated 100).fine = none ∧
      (article62Paragraph1.expected .negated .negated .negated .negated 100).firstTrigger = .negated ∧
      (article62Paragraph1.expected .negated .negated .negated .negated 100).secondTrigger = .negated ∧
      (article62Paragraph1.expected .negated .negated .negated .negated 100).thirdTrigger = .negated ∧
      (article62Paragraph1.expected .negated .negated .negated .negated 100).fourthTrigger = .negated ∧
      (article62Paragraph1.expected .established .established .established .established (-1)).fine = none ∧
      (article62Paragraph1.expected .established .established .established .established (-1)).firstTrigger = .established ∧
      (article62Paragraph1.expected .established .established .established .established (-1)).secondTrigger = .established ∧
      (article62Paragraph1.expected .established .established .established .established (-1)).thirdTrigger = .established ∧
      (article62Paragraph1.expected .established .established .established .established (-1)).fourthTrigger = .established := by
  decide

theorem article62Paragraph1_characterization (beyondQualificationScope : FactStatus) (violateNationalStandards : FactStatus) (seriousCircumstances : FactStatus) (lossCaused : FactStatus) (contractFeeCents : Int) (range : FineRange) :
    ((article62Paragraph1.expected beyondQualificationScope violateNationalStandards seriousCircumstances lossCaused contractFeeCents).fine = some range ↔
        (beyondQualificationScope = .established ∨ violateNationalStandards = .established) ∧ 0 ≤ contractFeeCents ∧ range = ⟨contractFeeCents, 2 * contractFeeCents⟩) ∧
      ((article62Paragraph1.expected beyondQualificationScope violateNationalStandards seriousCircumstances lossCaused contractFeeCents).firstTrigger = .established ↔
        (beyondQualificationScope = .established ∨ violateNationalStandards = .established)) ∧
      ((article62Paragraph1.expected beyondQualificationScope violateNationalStandards seriousCircumstances lossCaused contractFeeCents).secondTrigger = .established ↔
        ((beyondQualificationScope = .established ∨ violateNationalStandards = .established) ∧ seriousCircumstances = .established)) ∧
      ((article62Paragraph1.expected beyondQualificationScope violateNationalStandards seriousCircumstances lossCaused contractFeeCents).thirdTrigger = .established ↔
        ((beyondQualificationScope = .established ∨ violateNationalStandards = .established) ∧ seriousCircumstances = .established)) ∧
      ((article62Paragraph1.expected beyondQualificationScope violateNationalStandards seriousCircumstances lossCaused contractFeeCents).fourthTrigger = .established ↔
        ((beyondQualificationScope = .established ∨ violateNationalStandards = .established) ∧ lossCaused = .established)) := by
  simp [article62Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff, multipleFine_eq_some_iff]


@[legal_model] def article62Paragraph2 :
    LegalModel (FactStatus → FactStatus → Int → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 62 "2"
        "未依法取得资质证书承揽城乡规划编制工作的，由县级以上地方人民政府城乡规划主管部门责令停止违法行为，依照前款规定处以罚款；造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "未依法取得资质证书承揽城乡规划编制工作时，触发责令停止违法行为与依照第62条第1款规定处以合同约定的规划编制费一倍以上二倍以下的罚款；造成损失另触发依法承担赔偿责任。"
     scopeNote := "只核第62条第2款罚款区间与责令停止违法行为、赔偿责任两项触发，罚款为区间字段、两项触发依次为第一、第二项；依照前款规定的罚款按第1款一倍以上二倍以下口径，编制费以整数分计、档次含本数，负编制费只使罚款区间无结果不污染触发。"
     externalFacts := ["是否未依法取得资质证书承揽城乡规划编制工作",
       "是否造成损失",
       "合同约定的规划编制费（整数分）"] },
   fun undertakeWithoutCertificate lossCaused contractFeeCents =>
     ⟨multipleFine undertakeWithoutCertificate contractFeeCents, undertakeWithoutCertificate, (undertakeWithoutCertificate.and lossCaused)⟩⟩

theorem article62Paragraph2_established :
    (article62Paragraph2.expected .established .established 100).fine = some ⟨100, 200⟩ ∧
      (article62Paragraph2.expected .established .established 100).firstTrigger = .established ∧
      (article62Paragraph2.expected .established .established 100).secondTrigger = .established := by
  decide

theorem article62Paragraph2_gates :
    (article62Paragraph2.expected .undetermined .undetermined 100).fine = none ∧
      (article62Paragraph2.expected .undetermined .undetermined 100).firstTrigger = .undetermined ∧
      (article62Paragraph2.expected .undetermined .undetermined 100).secondTrigger = .undetermined ∧
      (article62Paragraph2.expected .negated .negated 100).fine = none ∧
      (article62Paragraph2.expected .negated .negated 100).firstTrigger = .negated ∧
      (article62Paragraph2.expected .negated .negated 100).secondTrigger = .negated ∧
      (article62Paragraph2.expected .established .established (-1)).fine = none ∧
      (article62Paragraph2.expected .established .established (-1)).firstTrigger = .established ∧
      (article62Paragraph2.expected .established .established (-1)).secondTrigger = .established := by
  decide

theorem article62Paragraph2_characterization (undertakeWithoutCertificate : FactStatus) (lossCaused : FactStatus) (contractFeeCents : Int) (range : FineRange) :
    ((article62Paragraph2.expected undertakeWithoutCertificate lossCaused contractFeeCents).fine = some range ↔
        undertakeWithoutCertificate = .established ∧ 0 ≤ contractFeeCents ∧ range = ⟨contractFeeCents, 2 * contractFeeCents⟩) ∧
      ((article62Paragraph2.expected undertakeWithoutCertificate lossCaused contractFeeCents).firstTrigger = .established ↔
        undertakeWithoutCertificate = .established) ∧
      ((article62Paragraph2.expected undertakeWithoutCertificate lossCaused contractFeeCents).secondTrigger = .established ↔
        (undertakeWithoutCertificate = .established ∧ lossCaused = .established)) := by
  simp [article62Paragraph2, factStatus_and_established_iff, multipleFine_eq_some_iff]


@[legal_model] def article62Paragraph3 :
    LegalModel (FactStatus → FactStatus → Int → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 62 "3"
        "以欺骗手段取得资质证书承揽城乡规划编制工作的，由原发证机关吊销资质证书，依照本条第一款规定处以罚款；造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "以欺骗手段取得资质证书承揽城乡规划编制工作时，触发由原发证机关吊销资质证书与依照第62条第1款规定处以合同约定的规划编制费一倍以上二倍以下的罚款；造成损失另触发依法承担赔偿责任。"
     scopeNote := "只核第62条第3款罚款区间与吊销资质证书、赔偿责任两项触发，罚款为区间字段、两项触发依次为第一、第二项；入参明示限定为以欺骗手段取得资质证书承揽工作，依照第一款规定的罚款按一倍以上二倍以下口径，编制费以整数分计、档次含本数，负编制费只使罚款区间无结果不污染触发。"
     externalFacts := ["是否以欺骗手段取得资质证书承揽城乡规划编制工作",
       "是否造成损失",
       "合同约定的规划编制费（整数分）"] },
   fun fraudulentCertificateUndertake lossCaused contractFeeCents =>
     ⟨multipleFine fraudulentCertificateUndertake contractFeeCents, fraudulentCertificateUndertake, (fraudulentCertificateUndertake.and lossCaused)⟩⟩

theorem article62Paragraph3_established :
    (article62Paragraph3.expected .established .established 100).fine = some ⟨100, 200⟩ ∧
      (article62Paragraph3.expected .established .established 100).firstTrigger = .established ∧
      (article62Paragraph3.expected .established .established 100).secondTrigger = .established := by
  decide

theorem article62Paragraph3_gates :
    (article62Paragraph3.expected .undetermined .undetermined 100).fine = none ∧
      (article62Paragraph3.expected .undetermined .undetermined 100).firstTrigger = .undetermined ∧
      (article62Paragraph3.expected .undetermined .undetermined 100).secondTrigger = .undetermined ∧
      (article62Paragraph3.expected .negated .negated 100).fine = none ∧
      (article62Paragraph3.expected .negated .negated 100).firstTrigger = .negated ∧
      (article62Paragraph3.expected .negated .negated 100).secondTrigger = .negated ∧
      (article62Paragraph3.expected .established .established (-1)).fine = none ∧
      (article62Paragraph3.expected .established .established (-1)).firstTrigger = .established ∧
      (article62Paragraph3.expected .established .established (-1)).secondTrigger = .established := by
  decide

theorem article62Paragraph3_characterization (fraudulentCertificateUndertake : FactStatus) (lossCaused : FactStatus) (contractFeeCents : Int) (range : FineRange) :
    ((article62Paragraph3.expected fraudulentCertificateUndertake lossCaused contractFeeCents).fine = some range ↔
        fraudulentCertificateUndertake = .established ∧ 0 ≤ contractFeeCents ∧ range = ⟨contractFeeCents, 2 * contractFeeCents⟩) ∧
      ((article62Paragraph3.expected fraudulentCertificateUndertake lossCaused contractFeeCents).firstTrigger = .established ↔
        fraudulentCertificateUndertake = .established) ∧
      ((article62Paragraph3.expected fraudulentCertificateUndertake lossCaused contractFeeCents).secondTrigger = .established ↔
        (fraudulentCertificateUndertake = .established ∧ lossCaused = .established)) := by
  simp [article62Paragraph3, factStatus_and_established_iff, multipleFine_eq_some_iff]


@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 63 "1"
        "城乡规划编制单位取得资质证书后，不再符合相应的资质条件的，由原发证机关责令限期改正；逾期不改正的，降低资质等级或者吊销资质证书。"
     methods := [.literal]
     conclusion := "城乡规划编制单位取得资质证书后不再符合相应的资质条件时，原发证机关触发责令限期改正；逾期不改正另触发降低资质等级或者吊销资质证书。"
     scopeNote := "只核第63条责令限期改正、降低资质等级、吊销资质证书三项触发，依次为第一至第三项结论；取得资质证书与不再符合相应的资质条件逐项独立入参并合取，降低与吊销的实际选择不在本结论内。"
     externalFacts := ["城乡规划编制单位是否已取得资质证书",
       "取得资质证书后是否不再符合相应的资质条件",
       "是否逾期不改正"] },
   fun obtainedCertificate noLongerMeetsConditions overdueNotCorrected =>
     ⟨(obtainedCertificate.and noLongerMeetsConditions), ((obtainedCertificate.and noLongerMeetsConditions).and overdueNotCorrected), ((obtainedCertificate.and noLongerMeetsConditions).and overdueNotCorrected)⟩⟩

theorem article63_established :
    (article63.expected .established .established .established).firstTrigger = .established ∧
      (article63.expected .established .established .established).secondTrigger = .established ∧
      (article63.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article63_gates :
    (article63.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article63.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article63.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article63.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article63.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article63.expected .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article63_characterization (obtainedCertificate : FactStatus) (noLongerMeetsConditions : FactStatus) (overdueNotCorrected : FactStatus) :
    ((article63.expected obtainedCertificate noLongerMeetsConditions overdueNotCorrected).firstTrigger = .established ↔
        (obtainedCertificate = .established ∧ noLongerMeetsConditions = .established)) ∧
      ((article63.expected obtainedCertificate noLongerMeetsConditions overdueNotCorrected).secondTrigger = .established ↔
        ((obtainedCertificate = .established ∧ noLongerMeetsConditions = .established) ∧ overdueNotCorrected = .established)) ∧
      ((article63.expected obtainedCertificate noLongerMeetsConditions overdueNotCorrected).thirdTrigger = .established ↔
        ((obtainedCertificate = .established ∧ noLongerMeetsConditions = .established) ∧ overdueNotCorrected = .established)) := by
  simp [article63, factStatus_and_established_iff]


@[legal_model] def article67 :
    LegalModel (FactStatus → FactStatus → FineOneTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 67 "1"
        "建设单位未在建设工程竣工验收后六个月内向城乡规划主管部门报送有关竣工验收资料的，由所在地城市、县人民政府城乡规划主管部门责令限期补报；逾期不补报的，处一万元以上五万元以下的罚款。"
     methods := [.literal]
     conclusion := "建设单位未在建设工程竣工验收后六个月内向城乡规划主管部门报送有关竣工验收资料时，触发责令限期补报；逾期不补报另触发一万元以上五万元以下的罚款。"
     scopeNote := "只核第67条罚款区间与责令限期补报一项触发，罚款为区间字段、责令限期补报为第一项触发；六个月期间以明示限定起算点的外部事实入参，期间计算细则不在本结论内，罚款以整数分计、档次含本数。"
     externalFacts := ["建设单位是否未在建设工程竣工验收后六个月内向城乡规划主管部门报送有关竣工验收资料",
       "是否逾期不补报"] },
   fun notSubmittedWithinSixMonths overdueNotSubmitted =>
     ⟨gatedFine (notSubmittedWithinSixMonths.and overdueNotSubmitted) 1000000 5000000, notSubmittedWithinSixMonths⟩⟩

theorem article67_established :
    (article67.expected .established .established).fine = some ⟨1000000, 5000000⟩ ∧
      (article67.expected .established .established).firstTrigger = .established := by
  decide

theorem article67_gates :
    (article67.expected .undetermined .undetermined).fine = none ∧
      (article67.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article67.expected .negated .negated).fine = none ∧
      (article67.expected .negated .negated).firstTrigger = .negated := by
  decide

theorem article67_characterization (notSubmittedWithinSixMonths : FactStatus) (overdueNotSubmitted : FactStatus) (range : FineRange) :
    ((article67.expected notSubmittedWithinSixMonths overdueNotSubmitted).fine = some range ↔
        (notSubmittedWithinSixMonths = .established ∧ overdueNotSubmitted = .established) ∧ range = ⟨1000000, 5000000⟩) ∧
      ((article67.expected notSubmittedWithinSixMonths overdueNotSubmitted).firstTrigger = .established ↔
        notSubmittedWithinSixMonths = .established) := by
  simp [article67, factStatus_and_established_iff, gatedFine_eq_some_iff]


@[legal_model] def article69 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_050", "2019-04-23"⟩ 69 "1"
        "违反本法规定，构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "违反城乡规划法规定且构成犯罪时，触发依法追究刑事责任。"
     scopeNote := "只核第69条刑事责任触发；违反本法规定与构成犯罪逐项独立入参并合取，具体罪名与刑罚不在本结论内。"
     externalFacts := ["是否违反城乡规划法规定",
       "是否构成犯罪"] },
   fun violatedLaw crimeConstituted =>
     (violatedLaw.and crimeConstituted)⟩

theorem article69_established :
    (article69.expected .established .established) = .established := by
  decide

theorem article69_gates :
    (article69.expected .undetermined .undetermined) = .undetermined ∧
      (article69.expected .negated .negated) = .negated := by
  decide

theorem article69_characterization (violatedLaw : FactStatus) (crimeConstituted : FactStatus) :
    ((article69.expected violatedLaw crimeConstituted) = .established ↔
        (violatedLaw = .established ∧ crimeConstituted = .established)) := by
  simp [article69, factStatus_and_established_iff]


end CnLaw.Semantics.Administrative.UrbanPlanning.PenaltyTriggers
