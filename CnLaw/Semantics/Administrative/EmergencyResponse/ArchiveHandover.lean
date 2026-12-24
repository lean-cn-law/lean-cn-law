import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Administrative.EmergencyResponse.FalseInformation

/-!
# 中华人民共和国突发事件应对法：个人信息销毁与档案归档移交衔接

《中华人民共和国突发事件应对法》2024-06-28 修订，2024-11-01 施行（现行有效，`cn_04_049`）。
国家法律法规数据库 https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
关联行政法法学复核认领 #444；对应统一缺陷账本待证明线索 `20fdd3ed6e50`。

按全国骨架现行文本逐句核验第 83、84、85、86、87、92、94、99 条。
第 83、84、85、86、94 条骨架记为一款，本文件仍按句分别保留原文与判断，不合并或改写引文。
第 87 条分两款规定调查评估与恢复重建；第 92 条另核应对结束后的查明、总结与报告。
本文件不重复修改第 7、97 条的既有 `FalseInformation` 模块。

第 85 条区分一般目的限制与应对结束后销毁义务、作为证据使用或调查评估需要的留存或
延期销毁评估例外，并分别建模“留存”与“延期销毁”。第 94 条区分国家档案主管部门的
机制义务与形成材料主体的归档、移交义务。两份复合材料场景用于检验第 85 条销毁与
第 94 条归档移交在同一份含个人信息材料上的字面衔接。开放概念（必要、安全风险、
调查评估需要等）与机关身份、评估结论、国家规定格式均保留为外部事实。

候选解释并列建模并全部标为 `unverified`，不进入现行规则集，不认定立法瑕疵；
防误报；不作为缺陷入库；待法学复核。
-/

namespace CnLaw.Semantics.EmergencyResponse
open CnLaw CnLaw.Organization

/-! ## 法定原文（本地精确法源） -/

@[legal_source] def art83Request : LawSource.SourceText where
  provision := .fromFamily family .revised2024 83 "1"
  quotation := "县级以上人民政府及其有关部门根据突发事件应对工作需要，在履行法定职责所必需的范围和限度内，可以要求公民、法人和其他组织提供应急处置与救援需要的信息。"

@[legal_source] def art83Provide : LawSource.SourceText where
  provision := .fromFamily family .revised2024 83 "1"
  quotation := "公民、法人和其他组织应当予以提供，法律另有规定的除外。"

@[legal_source] def art83Confidential : LawSource.SourceText where
  provision := .fromFamily family .revised2024 83 "1"
  quotation := "县级以上人民政府及其有关部门对获取的相关信息，应当严格保密，并依法保护公民的通信自由和通信秘密。"

@[legal_source] def art84Acquire : LawSource.SourceText where
  provision := .fromFamily family .revised2024 84 "1"
  quotation := "在突发事件应急处置中，有关单位和个人因依照本法规定配合突发事件应对工作或者履行相关义务，需要获取他人个人信息的，应当依照法律规定的程序和方式取得并确保信息安全，"

@[legal_source] def art84Prohibit : LawSource.SourceText where
  provision := .fromFamily family .revised2024 84 "1"
  quotation := "不得非法收集、使用、加工、传输他人个人信息，不得非法买卖、提供或者公开他人个人信息。"

@[legal_source] def art85Purpose : LawSource.SourceText where
  provision := .fromFamily family .revised2024 85 "1"
  quotation := "因依法履行突发事件应对工作职责或者义务获取的个人信息，只能用于突发事件应对，并在突发事件应对工作结束后予以销毁。"

@[legal_source] def art85Exception : LawSource.SourceText where
  provision := .fromFamily family .revised2024 85 "1"
  quotation := "确因依法作为证据使用或者调查评估需要留存或者延期销毁的，应当按照规定进行合法性、必要性、安全性评估，并采取相应保护和处理措施，严格依法使用。"

@[legal_source] def art86Text : LawSource.SourceText where
  provision := .fromFamily family .revised2024 86 "1"
  quotation := "突发事件的威胁和危害得到控制或者消除后，履行统一领导职责或者组织处置突发事件的人民政府应当宣布解除应急响应，停止执行依照本法规定采取的应急处置措施，同时采取或者继续实施必要措施，防止发生自然灾害、事故灾难、公共卫生事件的次生、衍生事件或者重新引发社会安全事件，组织受影响地区尽快恢复社会秩序。"

@[legal_source] def art87Review : LawSource.SourceText where
  provision := .fromFamily family .revised2024 87 "1"
  quotation := "突发事件应急处置工作结束后，履行统一领导职责的人民政府应当立即组织对突发事件造成的影响和损失进行调查评估，制定恢复重建计划，并向上一级人民政府报告。"

@[legal_source] def art87Restore : LawSource.SourceText where
  provision := .fromFamily family .revised2024 87 "2"
  quotation := "受突发事件影响地区的人民政府应当及时组织和协调应急管理、卫生健康、公安、交通、铁路、民航、邮政、电信、建设、生态环境、水利、能源、广播电视等有关部门恢复社会秩序，尽快修复被损坏的交通、通信、供水、排水、供电、供气、供热、医疗卫生、水利、广播电视等公共设施。"

@[legal_source] def art92Text : LawSource.SourceText where
  provision := .fromFamily family .revised2024 92 "1"
  quotation := "履行统一领导职责的人民政府在突发事件应对工作结束后，应当及时查明突发事件的发生经过和原因，总结突发事件应急处置工作的经验教训，制定改进措施，并向上一级人民政府提出报告。"

@[legal_source] def art94Mechanism : LawSource.SourceText where
  provision := .fromFamily family .revised2024 94 "1"
  quotation := "国家档案主管部门应当建立健全突发事件应对工作相关档案收集、整理、保护、利用工作机制。"

@[legal_source] def art94Archive : LawSource.SourceText where
  provision := .fromFamily family .revised2024 94 "1"
  quotation := "突发事件应对工作中形成的材料，应当按照国家规定归档，并向相关档案馆移交。"

@[legal_source] def art99Text : LawSource.SourceText where
  provision := .fromFamily family .revised2024 99 "1"
  quotation := "单位或者个人违反本法第八十四条、第八十五条关于个人信息保护规定的，由主管部门依照有关法律规定给予处罚。"

/-! ## 三值化简辅助 -/

/-- 三值否定成立条件，供含法定例外的模型定理化简。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值否定成立条件，供含法定例外的模型定理化简"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-- 三值析取成立条件，供含并列选项的模型定理化简。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值析取成立条件，供含并列选项的模型定理化简"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 三值合取否定成立条件，供销毁义务违反定理化简。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值合取否定成立条件，供销毁义务违反定理化简"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值合取未定成立条件，供独立三态充要定理化简。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值合取未定成立条件，供独立三态充要定理化简"]
private theorem and_eq_undetermined_iff (a b : FactStatus) :
    a.and b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧ (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

/-- 三值否定与否定态对照，供独立三态充要定理化简。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值否定与否定态对照，供独立三态充要定理化简"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

/-- 三值否定与未定态对照，供独立三态充要定理化简。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值否定与未定态对照，供独立三态充要定理化简"]
private theorem not_eq_undetermined_iff (a : FactStatus) :
    a.not = .undetermined ↔ a = .undetermined := by
  cases a <;> decide

/-- 三态中未定即非成立且非否定，供未定充要条件化简。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三态中未定即非成立且非否定，供未定充要条件化简"]
private theorem eq_undetermined_iff (a : FactStatus) :
    a = .undetermined ↔ a ≠ .established ∧ a ≠ .negated := by
  cases a <;> decide

/-- 三值析取否定成立条件，供并列路径未定条件化简。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值析取否定成立条件，供并列路径未定条件化简"]
private theorem or_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

/-- 三值析取未定成立条件，供并列路径未定条件化简。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值析取未定成立条件，供并列路径未定条件化简"]
private theorem or_eq_undetermined_iff (a b : FactStatus) :
    a.or b = .undetermined ↔
      a ≠ .established ∧ b ≠ .established ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

/-- 三值全称合取否定成立条件，供评估要件逐项对照。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值全称合取否定成立条件，供评估要件逐项对照"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    have ih := all_eq_negated_iff xs
    simp only [FactStatus.all, and_eq_negated_iff, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨y, hy, hyneg⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨y, Or.inr hy, hyneg⟩
    · rintro ⟨y, rfl | hy, hyneg⟩
      · exact Or.inl hyneg
      · exact Or.inr ⟨y, hy, hyneg⟩

/-- 三值全称合取未定成立条件，供评估要件逐项对照。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "三值全称合取未定成立条件，供评估要件逐项对照"]
private theorem all_eq_undetermined_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .undetermined ↔
      (∀ x ∈ xs, x ≠ .negated) ∧ (∃ x ∈ xs, x = .undetermined)
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    have ih := all_eq_undetermined_iff xs
    have hn := all_eq_negated_iff xs
    rw [show FactStatus.all (x :: xs) = x.and (FactStatus.all xs) from rfl]
    rw [and_eq_undetermined_iff]
    constructor
    · rintro ⟨hxne, hrestne, hxund | hrestund⟩
      · constructor
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hxne
          · intro hyneg
            exact hrestne (hn.2 ⟨y, hy, hyneg⟩)
        · exact ⟨x, by simp, hxund⟩
      · constructor
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hxne
          · exact (ih.1 hrestund).1 y hy
        · obtain ⟨y, hy, hyund⟩ := (ih.1 hrestund).2
          exact ⟨y, by simp [hy], hyund⟩
    · rintro ⟨hne, y, hy, hyund⟩
      have hx_ne : x ≠ .negated := hne x (by simp)
      have hrest_ne : FactStatus.all xs ≠ .negated := by
        intro h
        obtain ⟨z, hz, hzneg⟩ := hn.1 h
        exact hne z (by simp [hz]) hzneg
      rcases List.mem_cons.mp hy with hxy | hy'
      · exact ⟨hx_ne, hrest_ne, Or.inl (hxy ▸ hyund)⟩
      · have hrest_und : FactStatus.all xs = .undetermined :=
          ih.2 ⟨fun z hz => hne z (by simp [hz]), ⟨y, hy', hyund⟩⟩
        exact ⟨hx_ne, hrest_ne, Or.inr hrest_und⟩

/-! ## 第 83 条：要求提供信息、提供义务与保密义务 -/

@[legal_model] structure InfoRequest where
  authorizedBody : FactStatus
  neededForResponse : FactStatus
  withinStatutoryScope : FactStatus
  requestMade : FactStatus
  lawOtherwiseProvides : FactStatus
  infoObtained : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure InfoAccessDuties where
  mayRequest : FactStatus
  provideDuty : FactStatus
  confidentialityDuty : FactStatus
  communicationSecrecyDuty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def infoAccessDuties (r : InfoRequest) : InfoAccessDuties :=
  let basis := FactStatus.all [r.authorizedBody, r.neededForResponse, r.withinStatutoryScope]
  ⟨basis,
   FactStatus.all [r.requestMade, r.authorizedBody, r.neededForResponse,
     r.withinStatutoryScope, r.lawOtherwiseProvides.not],
   FactStatus.all [r.infoObtained, r.authorizedBody],
   FactStatus.all [r.infoObtained, r.authorizedBody]⟩

@[legal_model] def infoAccessModel : LegalModel (InfoRequest → InfoAccessDuties) :=
  LegalModel.mk
    { source := art83Request
      methods := [.literal, .systematic]
      supporting := [⟨art83Provide, .relatedProvision, "第83条第二句规定提供义务与法律另有规定的除外。"⟩,
        ⟨art83Confidential, .relatedProvision, "第83条第三句规定严格保密并保护通信自由和通信秘密。"⟩]
      conclusion := "机关仅在应对工作需要且履行法定职责必需范围内可以要求提供信息；提供义务受法律另有规定限制；获取信息后负有严格保密与保护通信自由、通信秘密义务。"
      scopeNote := "只判断法定权限与义务触发，不判断信息是否已经获取、保密是否实际落实或通信秘密是否被侵害。"
      externalFacts := ["机关是否属于县级以上人民政府或有关部门、应对工作需要与履职必需范围、法律另有规定、实际请求与获取事实。"] }
    infoAccessDuties

/-- 第83条前两句：权限前提与提供义务例外分别核验。
防误报；不作为缺陷入库；待法学复核。 -/
theorem infoAccessRequest_iff (r : InfoRequest) :
    ((infoAccessDuties r).mayRequest = .established ↔
      r.authorizedBody = .established ∧ r.neededForResponse = .established ∧
      r.withinStatutoryScope = .established) ∧
    ((infoAccessDuties r).provideDuty = .established ↔
      r.requestMade = .established ∧ r.authorizedBody = .established ∧
      r.neededForResponse = .established ∧ r.withinStatutoryScope = .established ∧
      r.lawOtherwiseProvides = .negated) := by
  simp [infoAccessDuties, FactStatus.all_eq_established_iff, not_eq_established_iff]

/-- 第83条第三句：两项保密义务共享获取事实与主体要求。
防误报；不作为缺陷入库；待法学复核。 -/
theorem infoAccessSecrecy_iff (r : InfoRequest) :
    ((infoAccessDuties r).confidentialityDuty = .established ↔
      r.infoObtained = .established ∧ r.authorizedBody = .established) ∧
    ((infoAccessDuties r).communicationSecrecyDuty = .established ↔
      r.infoObtained = .established ∧ r.authorizedBody = .established) := by
  simp [infoAccessDuties, FactStatus.all_eq_established_iff]

/-- 合成对照：法律另有规定成立时，即使请求权限齐备也不能确定提供义务。
防误报；不作为缺陷入库；待法学复核。 -/
example :
    let r : InfoRequest := ⟨.established, .established, .established, .established,
      .established, .negated⟩
    infoAccessDuties r = ⟨.established, .negated, .negated, .negated⟩ ∧
    let r2 : InfoRequest := { r with lawOtherwiseProvides := .negated, infoObtained := .established }
    (infoAccessDuties r2).provideDuty = .established ∧
    (infoAccessDuties r2).confidentialityDuty = .established := by decide

/-! ## 第 84 条：应急处置中获取他人个人信息的程序与禁止 -/

@[legal_model] structure AcquisitionRecord where
  duringResponse : FactStatus
  actorCovered : FactStatus
  cooperationOrDutyBasis : FactStatus
  needsOtherPersonalInfo : FactStatus
  followedLawfulProcedure : FactStatus
  ensuredInformationSecurity : FactStatus
  illegalCollectUseProcessTransmit : FactStatus
  illegalSaleProvideDisclose : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure AcquisitionDuties where
  acquisitionRequirement : FactStatus
  violation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def acquisitionDuties (r : AcquisitionRecord) : AcquisitionDuties :=
  let covered := FactStatus.all [r.duringResponse, r.actorCovered, r.cooperationOrDutyBasis,
    r.needsOtherPersonalInfo]
  let breach := r.followedLawfulProcedure.not.or
    (r.ensuredInformationSecurity.not.or
      (r.illegalCollectUseProcessTransmit.or r.illegalSaleProvideDisclose))
  ⟨covered, covered.and breach⟩

@[legal_model] def acquisitionModel : LegalModel (AcquisitionRecord → AcquisitionDuties) :=
  LegalModel.mk
    { source := art84Acquire
      methods := [.literal]
      supporting := [⟨art84Prohibit, .relatedProvision, "第84条第二句并列禁止非法收集、使用、加工、传输与非法买卖、提供、公开。"⟩]
      conclusion := "有关单位和个人在应急处置中为配合工作或履行义务而需获取他人个人信息的，应按法定程序和方式取得并确保安全；任一非法处理行为落入禁止范围。"
      scopeNote := "只判断第84条个人信息保护义务与违反入口，不判断是否已造成损害、行政责任种类或其他法律适用。"
      externalFacts := ["应急处置期间、行为主体范围、配合或履职基础、需获取他人个人信息的事实、程序与安全措施、各项非法处理事实。"] }
    acquisitionDuties

/-- 第84条：获取要求与违反判断共享同一适用前提，程序、安全或禁止行为任一成立即可进入违反。
防误报；不作为缺陷入库；待法学复核。 -/
theorem acquisitionDuties_iff (r : AcquisitionRecord) :
    ((acquisitionDuties r).acquisitionRequirement = .established ↔
      r.duringResponse = .established ∧ r.actorCovered = .established ∧
      r.cooperationOrDutyBasis = .established ∧ r.needsOtherPersonalInfo = .established) ∧
    ((acquisitionDuties r).violation = .established ↔
      r.duringResponse = .established ∧ r.actorCovered = .established ∧
      r.cooperationOrDutyBasis = .established ∧ r.needsOtherPersonalInfo = .established ∧
      (r.followedLawfulProcedure = .negated ∨ r.ensuredInformationSecurity = .negated ∨
        r.illegalCollectUseProcessTransmit = .established ∨
        r.illegalSaleProvideDisclose = .established)) := by
  simp [acquisitionDuties, FactStatus.and_eq_established_iff,
    FactStatus.all_eq_established_iff, not_eq_established_iff, or_eq_established_iff,
    and_assoc]

/-- 合成对照：未依法定程序取得，即使未发生非法买卖也进入违反；主体或事件前提不成立则不触发。
防误报；不作为缺陷入库；待法学复核。 -/
example :
    let bad : AcquisitionRecord := ⟨.established, .established, .established, .established,
      .negated, .established, .negated, .negated⟩
    (acquisitionDuties bad).violation = .established ∧
    let outside : AcquisitionRecord := { bad with duringResponse := .negated }
    (acquisitionDuties outside).violation = .negated := by decide

/-! ## 第 85 条：目的限制、应对结束后销毁与留存/延期销毁评估例外 -/

@[legal_model] structure PersonalInfoHandling where
  obtainedForDuty : FactStatus
  usedOutsideResponse : FactStatus
  responseWorkEnded : FactStatus
  destroyed : FactStatus
  evidenceOrAssessmentNeed : FactStatus
  legalityAssessed : FactStatus
  necessityAssessed : FactStatus
  securityAssessed : FactStatus
  protectiveAndDisposalMeasures : FactStatus
  strictLawfulUse : FactStatus
  retaining : FactStatus
  deferringDestruction : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure PersonalInfoDuties where
  purposeBreach : FactStatus
  destructionDuty : FactStatus
  exceptionQualified : FactStatus
  retainPermitted : FactStatus
  deferDestructionPermitted : FactStatus
  destructionBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def personalInfoDuties (r : PersonalInfoHandling) : PersonalInfoDuties :=
  let qualified := FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
    r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed, r.securityAssessed,
    r.protectiveAndDisposalMeasures, r.strictLawfulUse]
  let excused := qualified.and (r.retaining.or r.deferringDestruction)
  ⟨r.obtainedForDuty.and r.usedOutsideResponse,
   r.obtainedForDuty.and r.responseWorkEnded,
   qualified,
   qualified.and r.retaining,
   qualified.and r.deferringDestruction,
   ((r.obtainedForDuty.and r.responseWorkEnded).and r.destroyed.not).and excused.not⟩

@[legal_model] def personalInfoModel : LegalModel (PersonalInfoHandling → PersonalInfoDuties) :=
  LegalModel.mk
    { source := art85Purpose
      methods := [.literal, .systematic]
      supporting := [⟨art85Exception, .relatedProvision, "第85条后句另设作为证据使用或者调查评估需要的留存或延期销毁评估例外。"⟩]
      conclusion := "依法履职或履行义务获取的个人信息只能用于突发事件应对，应对结束后应予销毁。作为证据使用或调查评估确需留存或延期销毁的，须逐项通过合法性、必要性、安全性评估，采取保护和处理措施并严格依法使用；留存与延期销毁作为两个分支分别核验。"
      scopeNote := "只判断目的限制、销毁义务与评估例外条件是否触发，不判断是否实际销毁、评估标准的具体内容或延期后用途期限；后句未明文把常规档案归档列为留存例外。"
      assumptions := ["留存与延期销毁分别作为后句明列的两种处理路径，不互相替代。"]
      externalFacts := ["获取依据、应对结束事实、实际用途、证据使用或调查评估需要、机关评估结论、保护处理措施、是否严格依法使用以及实际留存或延期选择。"] }
    personalInfoDuties

/-- 第85条前句：目的限制与应对结束后销毁义务，分别对应实际用途和结束事实。
防误报；不作为缺陷入库；待法学复核。 -/
theorem personalInfoPurpose_iff (r : PersonalInfoHandling) :
    ((personalInfoDuties r).purposeBreach = .established ↔
      r.obtainedForDuty = .established ∧ r.usedOutsideResponse = .established) ∧
    ((personalInfoDuties r).destructionDuty = .established ↔
      r.obtainedForDuty = .established ∧ r.responseWorkEnded = .established) := by
  simp [personalInfoDuties, FactStatus.and_eq_established_iff]

/-- 第85条后句：评估例外须同时具备获取与结束事实、法定需要和五项评估保护要求。
防误报；不作为缺陷入库；待法学复核。 -/
theorem personalInfoException_iff (r : PersonalInfoHandling) :
    (personalInfoDuties r).exceptionQualified = .established ↔
      r.obtainedForDuty = .established ∧ r.responseWorkEnded = .established ∧
      r.evidenceOrAssessmentNeed = .established ∧ r.legalityAssessed = .established ∧
      r.necessityAssessed = .established ∧ r.securityAssessed = .established ∧
      r.protectiveAndDisposalMeasures = .established ∧ r.strictLawfulUse = .established := by
  simp [personalInfoDuties, FactStatus.all_eq_established_iff]

/-- 留存与延期销毁是同一评估例外的两条并列路径，各自还须实际选择相应路径。
防误报；不作为缺陷入库；待法学复核。 -/
theorem personalInfoRetentionTracks_iff (r : PersonalInfoHandling) :
    ((personalInfoDuties r).retainPermitted = .established ↔
      (personalInfoDuties r).exceptionQualified = .established ∧ r.retaining = .established) ∧
    ((personalInfoDuties r).deferDestructionPermitted = .established ↔
      (personalInfoDuties r).exceptionQualified = .established ∧
        r.deferringDestruction = .established) := by
  simp [personalInfoDuties, FactStatus.and_eq_established_iff]

/-- 未销毁且无合格例外时构成销毁义务违反；缺失任一评估条件都不足以阻却遗漏。
防误报；不作为缺陷入库；待法学复核。 -/
theorem personalInfoBreach_iff (r : PersonalInfoHandling) :
    (personalInfoDuties r).destructionBreach = .established ↔
      r.obtainedForDuty = .established ∧ r.responseWorkEnded = .established ∧
      r.destroyed = .negated ∧
      ((personalInfoDuties r).exceptionQualified = .negated ∨
        (r.retaining = .negated ∧ r.deferringDestruction = .negated)) := by
  simp [personalInfoDuties, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff, FactStatus.or_eq_negated_iff, and_assoc]

/-- 第85条前句：目的限制与销毁义务各自完整对照独立三态条件。
防误报；不作为缺陷入库；待法学复核。 -/
theorem personalInfoPurpose_threeState_iff (r : PersonalInfoHandling) :
    ((personalInfoDuties r).purposeBreach = .established ↔
      r.obtainedForDuty = .established ∧ r.usedOutsideResponse = .established) ∧
    ((personalInfoDuties r).purposeBreach = .negated ↔
      r.obtainedForDuty = .negated ∨ r.usedOutsideResponse = .negated) ∧
    ((personalInfoDuties r).purposeBreach = .undetermined ↔
      r.obtainedForDuty ≠ .negated ∧ r.usedOutsideResponse ≠ .negated ∧
      (r.obtainedForDuty = .undetermined ∨ r.usedOutsideResponse = .undetermined)) ∧
    ((personalInfoDuties r).destructionDuty = .established ↔
      r.obtainedForDuty = .established ∧ r.responseWorkEnded = .established) ∧
    ((personalInfoDuties r).destructionDuty = .negated ↔
      r.obtainedForDuty = .negated ∨ r.responseWorkEnded = .negated) ∧
    ((personalInfoDuties r).destructionDuty = .undetermined ↔
      r.obtainedForDuty ≠ .negated ∧ r.responseWorkEnded ≠ .negated ∧
      (r.obtainedForDuty = .undetermined ∨ r.responseWorkEnded = .undetermined)) := by
  simp [personalInfoDuties, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_eq_undetermined_iff]

/-- 第85条后句：评估例外八项要件各自完整对照成立、否定、未定三态。
防误报；不作为缺陷入库；待法学复核。 -/
theorem personalInfoException_threeState_iff (r : PersonalInfoHandling) :
    ((personalInfoDuties r).exceptionQualified = .established ↔
      ∀ x ∈ [r.obtainedForDuty, r.responseWorkEnded, r.evidenceOrAssessmentNeed,
        r.legalityAssessed, r.necessityAssessed, r.securityAssessed,
        r.protectiveAndDisposalMeasures, r.strictLawfulUse], x = .established) ∧
    ((personalInfoDuties r).exceptionQualified = .negated ↔
      ∃ x ∈ [r.obtainedForDuty, r.responseWorkEnded, r.evidenceOrAssessmentNeed,
        r.legalityAssessed, r.necessityAssessed, r.securityAssessed,
        r.protectiveAndDisposalMeasures, r.strictLawfulUse], x = .negated) ∧
    ((personalInfoDuties r).exceptionQualified = .undetermined ↔
      (∀ x ∈ [r.obtainedForDuty, r.responseWorkEnded, r.evidenceOrAssessmentNeed,
        r.legalityAssessed, r.necessityAssessed, r.securityAssessed,
        r.protectiveAndDisposalMeasures, r.strictLawfulUse], x ≠ .negated) ∧
      (∃ x ∈ [r.obtainedForDuty, r.responseWorkEnded, r.evidenceOrAssessmentNeed,
        r.legalityAssessed, r.necessityAssessed, r.securityAssessed,
        r.protectiveAndDisposalMeasures, r.strictLawfulUse], x = .undetermined)) := by
  simp [personalInfoDuties, FactStatus.all_eq_established_iff,
    all_eq_negated_iff, all_eq_undetermined_iff]

/-- 留存与延期销毁两条路径各自完整对照独立三态条件。
防误报；不作为缺陷入库；待法学复核。 -/
theorem personalInfoRetentionTracks_threeState_iff (r : PersonalInfoHandling) :
    ((personalInfoDuties r).retainPermitted = .established ↔
      FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
        r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
        r.securityAssessed, r.protectiveAndDisposalMeasures,
        r.strictLawfulUse] = .established ∧ r.retaining = .established) ∧
    ((personalInfoDuties r).retainPermitted = .negated ↔
      FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
        r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
        r.securityAssessed, r.protectiveAndDisposalMeasures,
        r.strictLawfulUse] = .negated ∨ r.retaining = .negated) ∧
    ((personalInfoDuties r).retainPermitted = .undetermined ↔
      FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
        r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
        r.securityAssessed, r.protectiveAndDisposalMeasures,
        r.strictLawfulUse] ≠ .negated ∧ r.retaining ≠ .negated ∧
      (FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
        r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
        r.securityAssessed, r.protectiveAndDisposalMeasures,
        r.strictLawfulUse] = .undetermined ∨ r.retaining = .undetermined)) ∧
    ((personalInfoDuties r).deferDestructionPermitted = .established ↔
      FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
        r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
        r.securityAssessed, r.protectiveAndDisposalMeasures,
        r.strictLawfulUse] = .established ∧ r.deferringDestruction = .established) ∧
    ((personalInfoDuties r).deferDestructionPermitted = .negated ↔
      FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
        r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
        r.securityAssessed, r.protectiveAndDisposalMeasures,
        r.strictLawfulUse] = .negated ∨ r.deferringDestruction = .negated) ∧
    ((personalInfoDuties r).deferDestructionPermitted = .undetermined ↔
      FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
        r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
        r.securityAssessed, r.protectiveAndDisposalMeasures,
        r.strictLawfulUse] ≠ .negated ∧ r.deferringDestruction ≠ .negated ∧
      (FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
        r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
        r.securityAssessed, r.protectiveAndDisposalMeasures,
        r.strictLawfulUse] = .undetermined ∨ r.deferringDestruction = .undetermined)) := by
  simp [personalInfoDuties, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_eq_undetermined_iff]

/-- 销毁义务违反完整对照独立三态条件：成立须义务触发、未销毁且无合格例外；
否定或为触发前提否定、已销毁，或例外与留存路径齐备；未定为既非成立亦非否定。
防误报；不作为缺陷入库；待法学复核。 -/
theorem personalInfoBreach_threeState_iff (r : PersonalInfoHandling) :
    ((personalInfoDuties r).destructionBreach = .established ↔
      r.obtainedForDuty = .established ∧ r.responseWorkEnded = .established ∧
      r.destroyed = .negated ∧
      ((∃ x ∈ [r.obtainedForDuty, r.responseWorkEnded,
          r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
          r.securityAssessed, r.protectiveAndDisposalMeasures,
          r.strictLawfulUse], x = .negated) ∨
        (r.retaining = .negated ∧ r.deferringDestruction = .negated))) ∧
    ((personalInfoDuties r).destructionBreach = .negated ↔
      (r.obtainedForDuty = .negated ∨ r.responseWorkEnded = .negated) ∨
      r.destroyed = .established ∨
      (FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
        r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
        r.securityAssessed, r.protectiveAndDisposalMeasures,
        r.strictLawfulUse] = .established ∧
        (r.retaining = .established ∨ r.deferringDestruction = .established))) ∧
    ((personalInfoDuties r).destructionBreach = .undetermined ↔
      ¬(r.obtainedForDuty = .established ∧ r.responseWorkEnded = .established ∧
        r.destroyed = .negated ∧
        ((∃ x ∈ [r.obtainedForDuty, r.responseWorkEnded,
            r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
            r.securityAssessed, r.protectiveAndDisposalMeasures,
            r.strictLawfulUse], x = .negated) ∨
          (r.retaining = .negated ∧ r.deferringDestruction = .negated))) ∧
      ¬((r.obtainedForDuty = .negated ∨ r.responseWorkEnded = .negated) ∨
        r.destroyed = .established ∨
        (FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
          r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
          r.securityAssessed, r.protectiveAndDisposalMeasures,
          r.strictLawfulUse] = .established ∧
          (r.retaining = .established ∨ r.deferringDestruction = .established)))) := by
  have hE : ((personalInfoDuties r).destructionBreach = .established) ↔
      (r.obtainedForDuty = .established ∧ r.responseWorkEnded = .established ∧
        r.destroyed = .negated ∧
        ((∃ x ∈ [r.obtainedForDuty, r.responseWorkEnded,
            r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
            r.securityAssessed, r.protectiveAndDisposalMeasures,
            r.strictLawfulUse], x = .negated) ∨
          (r.retaining = .negated ∧ r.deferringDestruction = .negated))) := by
    simp [personalInfoDuties, FactStatus.and_eq_established_iff, and_eq_negated_iff,
      not_eq_established_iff, FactStatus.or_eq_negated_iff, all_eq_negated_iff,
      and_assoc]
  have hN : ((personalInfoDuties r).destructionBreach = .negated) ↔
      ((r.obtainedForDuty = .negated ∨ r.responseWorkEnded = .negated) ∨
        r.destroyed = .established ∨
        (FactStatus.all [r.obtainedForDuty, r.responseWorkEnded,
          r.evidenceOrAssessmentNeed, r.legalityAssessed, r.necessityAssessed,
          r.securityAssessed, r.protectiveAndDisposalMeasures,
          r.strictLawfulUse] = .established ∧
          (r.retaining = .established ∨ r.deferringDestruction = .established))) := by
    simp [personalInfoDuties, and_eq_negated_iff, not_eq_negated_iff,
      FactStatus.and_eq_established_iff, FactStatus.all_eq_established_iff,
      or_eq_established_iff, and_assoc, or_assoc]
  refine ⟨hE, hN, ?_⟩
  rw [eq_undetermined_iff]
  constructor
  · rintro ⟨hne, hnn⟩
    exact ⟨fun h => hne (hE.mpr h), fun h => hnn (hN.mpr h)⟩
  · rintro ⟨hne, hnn⟩
    exact ⟨fun h => hne (hE.mp h), fun h => hnn (hN.mp h)⟩

/-- 合成对照：即使留存，也须评估例外齐备；延期销毁不得由留存字段冒充。
防误报；不作为缺陷入库；待法学复核。 -/
example :
    let r : PersonalInfoHandling := ⟨.established, .negated, .established, .negated,
      .established, .established, .established, .established, .established, .established,
      .established, .negated⟩
    (personalInfoDuties r).retainPermitted = .established ∧
    (personalInfoDuties r).deferDestructionPermitted = .negated ∧
    (personalInfoDuties r).destructionBreach = .negated ∧
    (personalInfoDuties { r with securityAssessed := .negated }).retainPermitted = .negated := by decide

/-! ## 第 86 条：解除应急响应与防止次生、衍生事件 -/

@[legal_model] structure ResponseEndRecord where
  threatControlledOrEliminated : FactStatus
  unifiedLeadOrOrganizingGovernment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure ResponseEndDuties where
  declareTermination : FactStatus
  stopMeasures : FactStatus
  preventiveMeasures : FactStatus
  restoreOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def responseEndDuties (r : ResponseEndRecord) : ResponseEndDuties :=
  let trigger := r.threatControlledOrEliminated.and r.unifiedLeadOrOrganizingGovernment
  ⟨trigger, trigger, trigger, trigger⟩

@[legal_model] def responseEndModel : LegalModel (ResponseEndRecord → ResponseEndDuties) :=
  LegalModel.mk
    { source := art86Text
      methods := [.literal]
      conclusion := "威胁和危害得到控制或消除后，履行统一领导职责或组织处置的人民政府须宣布解除应急响应、停止相关应急处置措施，同时采取或继续必要措施防止次生、衍生事件或重新引发社会安全事件，并组织恢复社会秩序。"
      scopeNote := "只判断法定触发与并列义务，不判断具体恢复时点、必要措施内容或是否已经完成。"
      externalFacts := ["威胁和危害是否得到控制或消除、主体是否属于履行统一领导职责或组织处置的人民政府及实际措施。"] }
    responseEndDuties

/-- 第86条：四项义务共享控制或消除威胁与政府主体前提。
防误报；不作为缺陷入库；待法学复核。 -/
theorem responseEndDuties_iff (r : ResponseEndRecord) :
    (responseEndDuties r).declareTermination = .established ↔
      r.threatControlledOrEliminated = .established ∧
      r.unifiedLeadOrOrganizingGovernment = .established := by
  simp [responseEndDuties, FactStatus.and_eq_established_iff]

/-- 第86条四项义务逐分量的完整三态充要条件：成立须威胁受控或消除且主体合格；
否定为任一前提否定；未定为二者均非否定且至少一项未定。
防误报；不作为缺陷入库；待法学复核。 -/
theorem responseEndDuties_threeState_iff (r : ResponseEndRecord) :
    ((responseEndDuties r).declareTermination = .established ↔
      r.threatControlledOrEliminated = .established ∧
      r.unifiedLeadOrOrganizingGovernment = .established) ∧
    ((responseEndDuties r).declareTermination = .negated ↔
      r.threatControlledOrEliminated = .negated ∨
      r.unifiedLeadOrOrganizingGovernment = .negated) ∧
    ((responseEndDuties r).declareTermination = .undetermined ↔
      r.threatControlledOrEliminated ≠ .negated ∧
      r.unifiedLeadOrOrganizingGovernment ≠ .negated ∧
      (r.threatControlledOrEliminated = .undetermined ∨
        r.unifiedLeadOrOrganizingGovernment = .undetermined)) ∧
    ((responseEndDuties r).stopMeasures = .established ↔
      r.threatControlledOrEliminated = .established ∧
      r.unifiedLeadOrOrganizingGovernment = .established) ∧
    ((responseEndDuties r).stopMeasures = .negated ↔
      r.threatControlledOrEliminated = .negated ∨
      r.unifiedLeadOrOrganizingGovernment = .negated) ∧
    ((responseEndDuties r).stopMeasures = .undetermined ↔
      r.threatControlledOrEliminated ≠ .negated ∧
      r.unifiedLeadOrOrganizingGovernment ≠ .negated ∧
      (r.threatControlledOrEliminated = .undetermined ∨
        r.unifiedLeadOrOrganizingGovernment = .undetermined)) ∧
    ((responseEndDuties r).preventiveMeasures = .established ↔
      r.threatControlledOrEliminated = .established ∧
      r.unifiedLeadOrOrganizingGovernment = .established) ∧
    ((responseEndDuties r).preventiveMeasures = .negated ↔
      r.threatControlledOrEliminated = .negated ∨
      r.unifiedLeadOrOrganizingGovernment = .negated) ∧
    ((responseEndDuties r).preventiveMeasures = .undetermined ↔
      r.threatControlledOrEliminated ≠ .negated ∧
      r.unifiedLeadOrOrganizingGovernment ≠ .negated ∧
      (r.threatControlledOrEliminated = .undetermined ∨
        r.unifiedLeadOrOrganizingGovernment = .undetermined)) ∧
    ((responseEndDuties r).restoreOrder = .established ↔
      r.threatControlledOrEliminated = .established ∧
      r.unifiedLeadOrOrganizingGovernment = .established) ∧
    ((responseEndDuties r).restoreOrder = .negated ↔
      r.threatControlledOrEliminated = .negated ∨
      r.unifiedLeadOrOrganizingGovernment = .negated) ∧
    ((responseEndDuties r).restoreOrder = .undetermined ↔
      r.threatControlledOrEliminated ≠ .negated ∧
      r.unifiedLeadOrOrganizingGovernment ≠ .negated ∧
      (r.threatControlledOrEliminated = .undetermined ∨
        r.unifiedLeadOrOrganizingGovernment = .undetermined)) := by
  simp [responseEndDuties, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_eq_undetermined_iff]

example :
    let r : ResponseEndRecord := ⟨.established, .established⟩
    responseEndDuties r = ⟨.established, .established, .established, .established⟩ ∧
    responseEndDuties { r with unifiedLeadOrOrganizingGovernment := .undetermined } =
      ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    responseEndDuties { r with threatControlledOrEliminated := .negated } =
      ⟨.negated, .negated, .negated, .negated⟩ := by decide

/-! ## 第 87 条：调查评估、恢复重建计划与恢复社会秩序 -/

@[legal_model] structure PostResponseReview where
  responseWorkEnded : FactStatus
  unifiedLeadGovernment : FactStatus
  affectedRegionGovernment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure ReviewDuties where
  investigateImpactAndLoss : FactStatus
  recoveryPlan : FactStatus
  reportToHigherGovernment : FactStatus
  restoreOrderAndFacilities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def reviewDuties (r : PostResponseReview) : ReviewDuties :=
  let trigger := r.responseWorkEnded.and r.unifiedLeadGovernment
  ⟨trigger, trigger, trigger, r.affectedRegionGovernment⟩

@[legal_model] def reviewModel : LegalModel (PostResponseReview → ReviewDuties) :=
  LegalModel.mk
    { source := art87Review
      methods := [.literal]
      supporting := [⟨art87Restore, .relatedProvision, "第87条第二款规定受突发事件影响地区人民政府恢复社会秩序与修复公共设施的义务。"⟩]
      conclusion := "应急处置工作结束后，履行统一领导职责的人民政府立即组织影响和损失调查评估、制定恢复重建计划并向上一级报告；受影响地区人民政府及时组织协调有关部门恢复秩序并修复公共设施。"
      scopeNote := "只识别两项主体及对应义务，不判断调查评估结论、恢复重建方案的具体内容、及时性与设施清单。"
      assumptions := ["受影响地区人民政府的恢复义务依其主体身份触发，不额外附加第一款结束条件。"]
      externalFacts := ["应急处置结束事实、主体身份、受影响地区范围、实际调查评估与恢复行为。"] }
    reviewDuties

/-- 第87条：第一款三项义务共享应急处置工作结束与统一领导政府前提；第二款由受影响地区政府触发。
防误报；不作为缺陷入库；待法学复核。 -/
theorem reviewDuties_iff (r : PostResponseReview) :
    ((reviewDuties r).investigateImpactAndLoss = .established ↔
      r.responseWorkEnded = .established ∧ r.unifiedLeadGovernment = .established) ∧
    ((reviewDuties r).recoveryPlan = .established ↔
      r.responseWorkEnded = .established ∧ r.unifiedLeadGovernment = .established) ∧
    ((reviewDuties r).reportToHigherGovernment = .established ↔
      r.responseWorkEnded = .established ∧ r.unifiedLeadGovernment = .established) ∧
    ((reviewDuties r).restoreOrderAndFacilities = .established ↔
      r.affectedRegionGovernment = .established) := by
  simp [reviewDuties, FactStatus.and_eq_established_iff]

example :
    let r : PostResponseReview := ⟨.established, .established, .negated⟩
    (reviewDuties r).investigateImpactAndLoss = .established ∧
    (reviewDuties r).restoreOrderAndFacilities = .negated ∧
    (reviewDuties { r with affectedRegionGovernment := .established }).restoreOrderAndFacilities =
      .established := by decide

/-! ## 第 92 条：应对结束后的查明经过、总结与报告 -/

@[legal_model] structure PostResponseSummary where
  responseWorkEnded : FactStatus
  unifiedLeadGovernment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure SummaryDuties where
  investigateCause : FactStatus
  summarizeLessons : FactStatus
  improvementMeasures : FactStatus
  reportToHigher : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def summaryDuties (r : PostResponseSummary) : SummaryDuties :=
  let trigger := r.responseWorkEnded.and r.unifiedLeadGovernment
  ⟨trigger, trigger, trigger, trigger⟩

@[legal_model] def summaryModel : LegalModel (PostResponseSummary → SummaryDuties) :=
  LegalModel.mk
    { source := art92Text
      methods := [.literal]
      conclusion := "应对工作结束后，履行统一领导职责的人民政府须及时查明发生经过和原因、总结经验教训、制定改进措施并向上一级提出报告。"
      scopeNote := "只判断法定义务触发，不判断及时性、报告内容或经验教训评价。"
      externalFacts := ["应对工作结束事实、政府主体身份及实际查明、总结、改进与报告行为。"] }
    summaryDuties

/-- 第92条：四项义务共享应对结束与统一领导政府前提。
防误报；不作为缺陷入库；待法学复核。 -/
theorem summaryDuties_iff (r : PostResponseSummary) :
    ((summaryDuties r).investigateCause = .established ↔
      r.responseWorkEnded = .established ∧ r.unifiedLeadGovernment = .established) ∧
    ((summaryDuties r).reportToHigher = .established ↔
      r.responseWorkEnded = .established ∧ r.unifiedLeadGovernment = .established) := by
  simp [summaryDuties, FactStatus.and_eq_established_iff]

/-! ## 第 94 条：档案主管部门机制义务与材料归档移交义务 -/

@[legal_model] structure ArchiveMechanismRecord where
  isNationalArchiveAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure ArchiveMechanismDuties where
  collectionMechanism : FactStatus
  sortingMechanism : FactStatus
  protectionMechanism : FactStatus
  utilizationMechanism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def archiveMechanismDuties (r : ArchiveMechanismRecord) : ArchiveMechanismDuties :=
  ⟨r.isNationalArchiveAuthority, r.isNationalArchiveAuthority,
   r.isNationalArchiveAuthority, r.isNationalArchiveAuthority⟩

@[legal_model] def archiveMechanismModel :
    LegalModel (ArchiveMechanismRecord → ArchiveMechanismDuties) :=
  LegalModel.mk
    { source := art94Mechanism
      methods := [.literal]
      conclusion := "国家档案主管部门须就突发事件应对工作相关档案建立健全收集、整理、保护、利用四项工作机制。"
      scopeNote := "只识别机关机制义务；不判断具体档案范围、机制建立标准或实际运行成效。"
      externalFacts := ["国家档案主管部门身份及机制是否实际建立。"] }
    archiveMechanismDuties

@[legal_model] structure ArchiveMaterialRecord where
  formedInResponseWork : FactStatus
  archivedAccordingToStateRules : FactStatus
  transferredToRelevantArchive : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure ArchiveMaterialDuties where
  archiveDuty : FactStatus
  transferDuty : FactStatus
  archivePending : FactStatus
  transferPending : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def archiveMaterialDuties (r : ArchiveMaterialRecord) : ArchiveMaterialDuties :=
  ⟨r.formedInResponseWork,
   r.formedInResponseWork,
   r.formedInResponseWork.and r.archivedAccordingToStateRules.not,
   r.formedInResponseWork.and r.transferredToRelevantArchive.not⟩

@[legal_model] def archiveMaterialModel :
    LegalModel (ArchiveMaterialRecord → ArchiveMaterialDuties) :=
  LegalModel.mk
    { source := art94Archive
      methods := [.literal]
      conclusion := "突发事件应对工作中形成的材料，无论其类型，均应按国家规定归档并向相关档案馆移交；模型分别输出归档与移交待完成状态。"
      scopeNote := "只判断材料形成事实触发的归档与移交义务及尚未完成状态；待完成不等同于逾期、违法或拒不履行，具体期限、提前移交条件与国家规定由外部规范核定。本句未排除含个人信息材料，也未明示匿名化、去标识化或与第85条的衔接规则。"
      assumptions := ["归档与移交作为两项并列义务核验；国家规定的具体格式、期限、提前移交条件与移交对象由外部规范核定。"]
      externalFacts := ["材料是否在突发事件应对工作中形成、是否已按国家规定归档、是否已向相关档案馆移交，以及国家规定的具体期限与条件。"] }
    archiveMaterialDuties

/-- 第94条前句：四项机制义务共享国家档案主管部门身份；不扩及形成材料主体。
防误报；不作为缺陷入库；待法学复核。 -/
theorem archiveMechanism_iff (r : ArchiveMechanismRecord) :
    ((archiveMechanismDuties r).collectionMechanism = .established ↔
      r.isNationalArchiveAuthority = .established) ∧
    ((archiveMechanismDuties r).sortingMechanism = .established ↔
      r.isNationalArchiveAuthority = .established) ∧
    ((archiveMechanismDuties r).protectionMechanism = .established ↔
      r.isNationalArchiveAuthority = .established) ∧
    ((archiveMechanismDuties r).utilizationMechanism = .established ↔
      r.isNationalArchiveAuthority = .established) := by
  simp [archiveMechanismDuties]

/-- 第94条后句：归档与移交义务由材料形成事实触发，与档案主管部门机制义务主体分离；输出的是待完成状态而非违法认定，未到期亦可能为待完成。
防误报；不作为缺陷入库；待法学复核。 -/
theorem archiveMaterial_iff (r : ArchiveMaterialRecord) :
    ((archiveMaterialDuties r).archiveDuty = .established ↔
      r.formedInResponseWork = .established) ∧
    ((archiveMaterialDuties r).transferDuty = .established ↔
      r.formedInResponseWork = .established) ∧
    ((archiveMaterialDuties r).archivePending = .established ↔
      r.formedInResponseWork = .established ∧
      r.archivedAccordingToStateRules = .negated) ∧
    ((archiveMaterialDuties r).transferPending = .established ↔
      r.formedInResponseWork = .established ∧
      r.transferredToRelevantArchive = .negated) := by
  simp [archiveMaterialDuties, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 第94条前句：四项机制义务逐项完整对照国家档案主管部门身份的成立、否定、未定三态。
防误报；不作为缺陷入库；待法学复核。 -/
theorem archiveMechanism_threeState_iff (r : ArchiveMechanismRecord) :
    ((archiveMechanismDuties r).collectionMechanism = .established ↔
      r.isNationalArchiveAuthority = .established) ∧
    ((archiveMechanismDuties r).collectionMechanism = .negated ↔
      r.isNationalArchiveAuthority = .negated) ∧
    ((archiveMechanismDuties r).collectionMechanism = .undetermined ↔
      r.isNationalArchiveAuthority = .undetermined) ∧
    ((archiveMechanismDuties r).sortingMechanism = .established ↔
      r.isNationalArchiveAuthority = .established) ∧
    ((archiveMechanismDuties r).sortingMechanism = .negated ↔
      r.isNationalArchiveAuthority = .negated) ∧
    ((archiveMechanismDuties r).sortingMechanism = .undetermined ↔
      r.isNationalArchiveAuthority = .undetermined) ∧
    ((archiveMechanismDuties r).protectionMechanism = .established ↔
      r.isNationalArchiveAuthority = .established) ∧
    ((archiveMechanismDuties r).protectionMechanism = .negated ↔
      r.isNationalArchiveAuthority = .negated) ∧
    ((archiveMechanismDuties r).protectionMechanism = .undetermined ↔
      r.isNationalArchiveAuthority = .undetermined) ∧
    ((archiveMechanismDuties r).utilizationMechanism = .established ↔
      r.isNationalArchiveAuthority = .established) ∧
    ((archiveMechanismDuties r).utilizationMechanism = .negated ↔
      r.isNationalArchiveAuthority = .negated) ∧
    ((archiveMechanismDuties r).utilizationMechanism = .undetermined ↔
      r.isNationalArchiveAuthority = .undetermined) := by
  simp [archiveMechanismDuties]

/-- 第94条后句：归档与移交义务及其待完成状态逐项完整对照成立、否定、未定三态。
防误报；不作为缺陷入库；待法学复核。 -/
theorem archiveMaterial_threeState_iff (r : ArchiveMaterialRecord) :
    ((archiveMaterialDuties r).archiveDuty = .established ↔
      r.formedInResponseWork = .established) ∧
    ((archiveMaterialDuties r).archiveDuty = .negated ↔
      r.formedInResponseWork = .negated) ∧
    ((archiveMaterialDuties r).archiveDuty = .undetermined ↔
      r.formedInResponseWork = .undetermined) ∧
    ((archiveMaterialDuties r).transferDuty = .established ↔
      r.formedInResponseWork = .established) ∧
    ((archiveMaterialDuties r).transferDuty = .negated ↔
      r.formedInResponseWork = .negated) ∧
    ((archiveMaterialDuties r).transferDuty = .undetermined ↔
      r.formedInResponseWork = .undetermined) ∧
    ((archiveMaterialDuties r).archivePending = .established ↔
      r.formedInResponseWork = .established ∧
      r.archivedAccordingToStateRules = .negated) ∧
    ((archiveMaterialDuties r).archivePending = .negated ↔
      r.formedInResponseWork = .negated ∨
      r.archivedAccordingToStateRules = .established) ∧
    ((archiveMaterialDuties r).archivePending = .undetermined ↔
      r.formedInResponseWork ≠ .negated ∧
      r.archivedAccordingToStateRules ≠ .established ∧
      (r.formedInResponseWork = .undetermined ∨
        r.archivedAccordingToStateRules = .undetermined)) ∧
    ((archiveMaterialDuties r).transferPending = .established ↔
      r.formedInResponseWork = .established ∧
      r.transferredToRelevantArchive = .negated) ∧
    ((archiveMaterialDuties r).transferPending = .negated ↔
      r.formedInResponseWork = .negated ∨
      r.transferredToRelevantArchive = .established) ∧
    ((archiveMaterialDuties r).transferPending = .undetermined ↔
      r.formedInResponseWork ≠ .negated ∧
      r.transferredToRelevantArchive ≠ .established ∧
      (r.formedInResponseWork = .undetermined ∨
        r.transferredToRelevantArchive = .undetermined)) := by
  simp [archiveMaterialDuties, FactStatus.and_eq_established_iff, and_eq_negated_iff,
    and_eq_undetermined_iff, not_eq_established_iff, not_eq_negated_iff,
    not_eq_undetermined_iff]

/-- 待完成状态示例：材料已按国家规定归档但尚未移交时，`transferPending` 成立；这仅是待完成
状态，不表示逾期或违法，具体移交期限、提前移交条件与国家规定由外部规范核定。 -/
example :
    let m : ArchiveMaterialRecord := ⟨.established, .established, .negated⟩
    (archiveMaterialDuties m).transferPending = .established ∧
    (archiveMaterialDuties m).archivePending = .negated ∧
    (archiveMaterialDuties { m with formedInResponseWork := .negated }).transferDuty = .negated := by
  decide

/-! ## 第 99 条：第84、85条个人信息保护规定的处罚入口 -/

@[legal_model] structure ReferralRecord where
  violation84 : FactStatus
  violation85 : FactStatus
  competentDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def penaltyReferral (r : ReferralRecord) : FactStatus :=
  (r.violation84.or r.violation85).and r.competentDepartment

@[legal_model] def referralModel : LegalModel (ReferralRecord → FactStatus) :=
  LegalModel.mk
    { source := art99Text
      methods := [.literal, .systematic]
      supporting := [⟨art84Acquire, .relatedProvision, "第99条引用第84条个人信息保护规定。"⟩,
        ⟨art85Purpose, .relatedProvision, "第99条引用第85条个人信息保护规定。"⟩]
      conclusion := "单位或者个人违反第84条或第85条个人信息保护规定的，由主管部门依照有关法律规定给予处罚；两条任一成立即可进入处罚入口。"
      scopeNote := "只判断处罚入口的触发，不决定主管部门具体身份、处罚种类幅度或与其他法律的竞合适用。"
      externalFacts := ["是否违反第84条或第85条、主管部门身份及所依据的其他法律规定。"] }
    penaltyReferral

/-- 第99条：违反第84或85条任一成立且主管部门适格时进入处罚入口。
防误报；不作为缺陷入库；待法学复核。 -/
theorem referral_iff (r : ReferralRecord) :
    penaltyReferral r = .established ↔
      (r.violation84 = .established ∨ r.violation85 = .established) ∧
      r.competentDepartment = .established := by
  simp [penaltyReferral, FactStatus.and_eq_established_iff, or_eq_established_iff]

example :
    penaltyReferral ⟨.negated, .established, .established⟩ = .established ∧
    penaltyReferral ⟨.negated, .negated, .established⟩ = .negated ∧
    penaltyReferral ⟨.undetermined, .negated, .established⟩ = .undetermined := by decide

/-! ## 第 85、94 条衔接：同一含个人信息材料的销毁与归档移交 -/

@[legal_model] structure HandoverCase where
  obtainedForDuty : FactStatus
  formedInResponse : FactStatus
  containsPersonalInfo : FactStatus
  responseEnded : FactStatus
  evidenceOrAssessmentNeed : FactStatus
  legalityAssessed : FactStatus
  necessityAssessed : FactStatus
  securityAssessed : FactStatus
  protectiveMeasures : FactStatus
  strictLawfulUse : FactStatus
  destroysOriginalPersonalInfo : Bool
  archivesOriginalMaterial : Bool
  archivesAnonymizedMaterial : Bool
  archivesSeparatedMaterial : Bool
  invokesSpecialRule : Bool
  invokesArchiveRetention : Bool
  separatesPersonalInfoTransfer : Bool
  anonymizationFeasible : Bool
  specialRuleEstablished : Bool
  archiveRetentionRecognized : Bool
  separateTransferFeasible : Bool
  deriving DecidableEq, Repr

@[legal_model] structure HandoverStatus where
  exceptionQualified : FactStatus
  deletionRequired : FactStatus
  archiveRequired : FactStatus
  literalConflictTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def handoverStatus (c : HandoverCase) : HandoverStatus :=
  let qualified := FactStatus.all [c.obtainedForDuty, c.responseEnded,
    c.evidenceOrAssessmentNeed, c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
    c.protectiveMeasures, c.strictLawfulUse]
  let deletion := (c.obtainedForDuty.and c.responseEnded).and qualified.not
  let archive := c.formedInResponse
  ⟨qualified, deletion, archive, (deletion.and archive).and c.containsPersonalInfo⟩

@[legal_model] def handoverModel : LegalModel (HandoverCase → HandoverStatus) :=
  LegalModel.mk
    { source := art85Purpose
      methods := [.literal, .systematic]
      supporting := [⟨art85Exception, .relatedProvision, "第85条后句限定留存或延期销毁的评估例外。"⟩,
        ⟨art94Archive, .relatedProvision, "第94条后句对应对工作中形成的材料设定归档与移交义务，未明示排除含个人信息材料。"⟩]
      conclusion := "同一份应对中形成且含个人信息的材料，应对结束后同时满足第85条销毁义务触发与第94条归档移交义务触发；若第85条评估例外未合格，则字面要求销毁与归档原样材料并立。"
      scopeNote := "用于并列呈现衔接空白与候选解释分歧，不判断实际案件应否归档、匿名化是否可行或哪一解释有权；不认定立法瑕疵。"
      assumptions := ["同一份含个人信息的材料中，原件个人信息被销毁后不能仍随原件原样归档；归档对象与个人信息处理方式的可行性由外部事实给定。"]
      externalFacts := ["材料形成与个人信息获取事实、应对结束、证据或调查评估需要、各项评估与保护措施、匿名化或分离处理可行性、特别规定存在与否及拟采取的处理方案。"] }
    handoverStatus

/-- 第85、94条复合场景：归档义务由材料形成触发，字面冲突触发还须销毁义务与含个人信息同时成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem handoverStatus_iff (c : HandoverCase) :
    ((handoverStatus c).exceptionQualified = .established ↔
      c.obtainedForDuty = .established ∧ c.responseEnded = .established ∧
      c.evidenceOrAssessmentNeed = .established ∧ c.legalityAssessed = .established ∧
      c.necessityAssessed = .established ∧ c.securityAssessed = .established ∧
      c.protectiveMeasures = .established ∧ c.strictLawfulUse = .established) ∧
    ((handoverStatus c).archiveRequired = .established ↔
      c.formedInResponse = .established) ∧
    ((handoverStatus c).literalConflictTrigger = .established ↔
      (handoverStatus c).deletionRequired = .established ∧
      c.formedInResponse = .established ∧ c.containsPersonalInfo = .established) := by
  simp [handoverStatus, FactStatus.all_eq_established_iff, FactStatus.and_eq_established_iff,
    and_assoc]

/-- 第85、94条复合场景：评估例外、销毁触发、归档触发与字面冲突四项输出逐项完整对照
成立、否定、未定三态条件。
防误报；不作为缺陷入库；待法学复核。 -/
theorem handoverStatus_threeState_iff (c : HandoverCase) :
    ((handoverStatus c).exceptionQualified = .established ↔
      ∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .established) ∧
    ((handoverStatus c).exceptionQualified = .negated ↔
      ∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .negated) ∧
    ((handoverStatus c).exceptionQualified = .undetermined ↔
      (∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x ≠ .negated) ∧
      (∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .undetermined)) ∧
    ((handoverStatus c).deletionRequired = .established ↔
      c.obtainedForDuty = .established ∧ c.responseEnded = .established ∧
      (∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .negated)) ∧
    ((handoverStatus c).deletionRequired = .negated ↔
      (c.obtainedForDuty = .negated ∨ c.responseEnded = .negated) ∨
      (∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .established)) ∧
    ((handoverStatus c).deletionRequired = .undetermined ↔
      ¬(c.obtainedForDuty = .established ∧ c.responseEnded = .established ∧
        (∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
          c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
          c.protectiveMeasures, c.strictLawfulUse], x = .negated)) ∧
      ¬((c.obtainedForDuty = .negated ∨ c.responseEnded = .negated) ∨
        (∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
          c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
          c.protectiveMeasures, c.strictLawfulUse], x = .established))) ∧
    ((handoverStatus c).archiveRequired = .established ↔
      c.formedInResponse = .established) ∧
    ((handoverStatus c).archiveRequired = .negated ↔
      c.formedInResponse = .negated) ∧
    ((handoverStatus c).archiveRequired = .undetermined ↔
      c.formedInResponse = .undetermined) ∧
    ((handoverStatus c).literalConflictTrigger = .established ↔
      (c.obtainedForDuty = .established ∧ c.responseEnded = .established ∧
        (∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
          c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
          c.protectiveMeasures, c.strictLawfulUse], x = .negated) ∧
        c.formedInResponse = .established ∧ c.containsPersonalInfo = .established)) ∧
    ((handoverStatus c).literalConflictTrigger = .negated ↔
      (((c.obtainedForDuty = .negated ∨ c.responseEnded = .negated) ∨
        (∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
          c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
          c.protectiveMeasures, c.strictLawfulUse], x = .established)) ∨
        c.formedInResponse = .negated ∨ c.containsPersonalInfo = .negated)) ∧
    ((handoverStatus c).literalConflictTrigger = .undetermined ↔
      ¬(c.obtainedForDuty = .established ∧ c.responseEnded = .established ∧
        (∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
          c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
          c.protectiveMeasures, c.strictLawfulUse], x = .negated) ∧
        c.formedInResponse = .established ∧ c.containsPersonalInfo = .established) ∧
      ¬(((c.obtainedForDuty = .negated ∨ c.responseEnded = .negated) ∨
        (∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
          c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
          c.protectiveMeasures, c.strictLawfulUse], x = .established)) ∨
        c.formedInResponse = .negated ∨ c.containsPersonalInfo = .negated)) := by
  have hQe : ((handoverStatus c).exceptionQualified = .established) ↔
      ∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .established := by
    simp [handoverStatus, FactStatus.all_eq_established_iff]
  have hQn : ((handoverStatus c).exceptionQualified = .negated) ↔
      ∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .negated := by
    simp [handoverStatus, all_eq_negated_iff]
  have hQu : ((handoverStatus c).exceptionQualified = .undetermined) ↔
      (∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x ≠ .negated) ∧
      (∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .undetermined) := by
    simp [handoverStatus, all_eq_undetermined_iff]
  have hE_del : ((handoverStatus c).deletionRequired = .established) ↔
      c.obtainedForDuty = .established ∧ c.responseEnded = .established ∧
      (∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .negated) := by
    simp [handoverStatus, FactStatus.and_eq_established_iff, not_eq_established_iff,
      all_eq_negated_iff, and_assoc]
  have hN_del : ((handoverStatus c).deletionRequired = .negated) ↔
      (c.obtainedForDuty = .negated ∨ c.responseEnded = .negated) ∨
      (∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
        c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
        c.protectiveMeasures, c.strictLawfulUse], x = .established) := by
    simp [handoverStatus, and_eq_negated_iff, not_eq_negated_iff,
      FactStatus.all_eq_established_iff, or_assoc]
  have hE_lit : ((handoverStatus c).literalConflictTrigger = .established) ↔
      (c.obtainedForDuty = .established ∧ c.responseEnded = .established ∧
        (∃ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
          c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
          c.protectiveMeasures, c.strictLawfulUse], x = .negated) ∧
        c.formedInResponse = .established ∧ c.containsPersonalInfo = .established) := by
    simp [handoverStatus, FactStatus.and_eq_established_iff, not_eq_established_iff,
      all_eq_negated_iff, and_assoc]
  have hN_lit : ((handoverStatus c).literalConflictTrigger = .negated) ↔
      (((c.obtainedForDuty = .negated ∨ c.responseEnded = .negated) ∨
        (∀ x ∈ [c.obtainedForDuty, c.responseEnded, c.evidenceOrAssessmentNeed,
          c.legalityAssessed, c.necessityAssessed, c.securityAssessed,
          c.protectiveMeasures, c.strictLawfulUse], x = .established)) ∨
        c.formedInResponse = .negated ∨ c.containsPersonalInfo = .negated) := by
    simp [handoverStatus, and_eq_negated_iff, not_eq_negated_iff,
      FactStatus.all_eq_established_iff, or_assoc]
  refine ⟨hQe, hQn, hQu, hE_del, hN_del, ?_, ?_, ?_, ?_, hE_lit, hN_lit, ?_⟩
  · rw [eq_undetermined_iff]
    constructor
    · rintro ⟨hne, hnn⟩
      exact ⟨fun h => hne (hE_del.mpr h), fun h => hnn (hN_del.mpr h)⟩
    · rintro ⟨hne, hnn⟩
      exact ⟨fun h => hne (hE_del.mp h), fun h => hnn (hN_del.mp h)⟩
  · simp [handoverStatus]
  · simp [handoverStatus]
  · simp [handoverStatus]
  · rw [eq_undetermined_iff]
    constructor
    · rintro ⟨hne, hnn⟩
      exact ⟨fun h => hne (hE_lit.mpr h), fun h => hnn (hN_lit.mpr h)⟩
    · rintro ⟨hne, hnn⟩
      exact ⟨fun h => hne (hE_lit.mp h), fun h => hnn (hN_lit.mp h)⟩

/-- 第85条评估例外成立时，字面销毁要求被阻断，不能仍按一律立即销毁处理。
防误报；不作为缺陷入库；待法学复核。 -/
theorem handoverException_blocks_deletion (c : HandoverCase)
    (h : (handoverStatus c).exceptionQualified = .established) :
    (handoverStatus c).deletionRequired = .negated := by
  simp [handoverStatus] at h
  have absorb (a : FactStatus) : a.and .negated = .negated := by cases a <;> rfl
  simp [handoverStatus, h, FactStatus.not, absorb]

/-- 合成回归：材料已形成并含个人信息，但证据或调查评估需要被否定时，即使五项评估齐备也不构成评估例外。
防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "合成回归场景：同一份应对材料含个人信息，应对结束后无证据或调查评估需要，拟销毁原件个人信息并归档去标识化材料；仅用于模型检验"]
private def anonymizationWitness : HandoverCase where
  obtainedForDuty := .established
  formedInResponse := .established
  containsPersonalInfo := .established
  responseEnded := .established
  evidenceOrAssessmentNeed := .negated
  legalityAssessed := .established
  necessityAssessed := .established
  securityAssessed := .established
  protectiveMeasures := .established
  strictLawfulUse := .established
  destroysOriginalPersonalInfo := true
  archivesOriginalMaterial := false
  archivesAnonymizedMaterial := true
  archivesSeparatedMaterial := false
  invokesSpecialRule := false
  invokesArchiveRetention := false
  separatesPersonalInfoTransfer := false
  anonymizationFeasible := true
  specialRuleEstablished := false
  archiveRetentionRecognized := false
  separateTransferFeasible := false

/-- 严格文义候选解释：第85条销毁与第94条归档原样材料并立，无衔接。
全部 unverified；防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "并列候选解释：严格文义未设衔接，全部 unverified，不进入现行规则集"]
def strictLiteralCandidate : Interpretation.Candidate HandoverCase where
  id := "emergency-archive-strict-literal"
  provisionId := "cn_04_049#art85,cn_04_049#art94"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "《突发事件应对法》第85条、第94条文义并列的候选解读"
             scopeNote := "研究用候选解释：严格按第85条销毁与评估例外、第94条归档移交文义并列；未获有权解释确认，待法学复核。" }
  status := .unverified
  applies := fun c => c.formedInResponse = .established ∧ c.containsPersonalInfo = .established
  holds := fun c =>
    ((handoverStatus c).deletionRequired = .established →
        c.destroysOriginalPersonalInfo = true) ∧
    ((handoverStatus c).archiveRequired = .established →
        c.archivesOriginalMaterial = true) ∧
    ¬ (c.containsPersonalInfo = .established ∧
        c.destroysOriginalPersonalInfo = true ∧ c.archivesOriginalMaterial = true)

/-- 匿名化/去标识化候选解释：销毁原件个人信息，归档已匿名化材料。
全部 unverified；防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "并列候选解释：归档前匿名化或去标识化，全部 unverified，不进入现行规则集"]
def anonymizationCandidate : Interpretation.Candidate HandoverCase where
  id := "emergency-archive-anonymization"
  provisionId := "cn_04_049#art85,cn_04_049#art94"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第85条销毁与第94条归档衔接的匿名化/去标识化候选解读"
             scopeNote := "研究用候选解释：认为归档前完成匿名化或去标识化即可同时满足第85条个人信息销毁与第94条材料归档；未获有权解释确认，待法学复核。" }
  status := .unverified
  applies := fun c => c.formedInResponse = .established ∧ c.containsPersonalInfo = .established
  holds := fun c =>
    ((handoverStatus c).deletionRequired = .established →
        c.destroysOriginalPersonalInfo = true) ∧
    ((handoverStatus c).archiveRequired = .established →
        (c.archivesOriginalMaterial = true ∨
          (c.anonymizationFeasible = true ∧ c.archivesAnonymizedMaterial = true))) ∧
    ¬ (c.containsPersonalInfo = .established ∧
        c.destroysOriginalPersonalInfo = true ∧ c.archivesOriginalMaterial = true)

/-- 特别规定优先候选解释：其他特别规定授权留存或优先适用即可阻却销毁冲突。
全部 unverified；防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "并列候选解释：特别规定优先，全部 unverified，不进入现行规则集"]
def specialRuleCandidate : Interpretation.Candidate HandoverCase where
  id := "emergency-archive-special-rule"
  provisionId := "cn_04_049#art85,cn_04_049#art94"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第85条、第94条衔接的特别规定优先候选解读"
             scopeNote := "研究用候选解释：认为档案或其他特别规定可优先并构成第85条的留存依据；具体特别规范尚待核查，未获有权解释确认，待法学复核。" }
  status := .unverified
  applies := fun c => c.formedInResponse = .established ∧ c.containsPersonalInfo = .established
  holds := fun c =>
    ((handoverStatus c).deletionRequired = .established →
        (c.destroysOriginalPersonalInfo = true ∨
          (c.specialRuleEstablished = true ∧ c.invokesSpecialRule = true))) ∧
    ((handoverStatus c).archiveRequired = .established →
        c.archivesOriginalMaterial = true) ∧
    ¬ (c.containsPersonalInfo = .established ∧
        c.destroysOriginalPersonalInfo = true ∧ c.archivesOriginalMaterial = true)

/-- 归档属于依法留存例外的候选解释：常规归档可视为后句依法留存需要。
全部 unverified；防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "并列候选解释：归档属于依法留存例外，全部 unverified，不进入现行规则集"]
def archiveRetentionCandidate : Interpretation.Candidate HandoverCase where
  id := "emergency-archive-retention-exception"
  provisionId := "cn_04_049#art85,cn_04_049#art94"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第85条留存例外包含依法归档的候选解读"
             scopeNote := "研究用候选解释：将第94条归档义务解为第85条后句的依法留存或延期销毁需要；原文未明文列入，未获有权解释确认，待法学复核。" }
  status := .unverified
  applies := fun c => c.formedInResponse = .established ∧ c.containsPersonalInfo = .established
  holds := fun c =>
    ((handoverStatus c).deletionRequired = .established →
        (c.destroysOriginalPersonalInfo = true ∨
          (c.archiveRetentionRecognized = true ∧ c.invokesArchiveRetention = true))) ∧
    ((handoverStatus c).archiveRequired = .established →
        c.archivesOriginalMaterial = true) ∧
    ¬ (c.containsPersonalInfo = .established ∧
        c.destroysOriginalPersonalInfo = true ∧ c.archivesOriginalMaterial = true)

/-- 分别移交候选解释：个人信息与档案材料分离处理并分别移交。
全部 unverified；防误报；不作为缺陷入库；待法学复核。 -/
@[legal_auxiliary "并列候选解释：个人信息与档案材料分别移交，全部 unverified，不进入现行规则集"]
def separateTransferCandidate : Interpretation.Candidate HandoverCase where
  id := "emergency-archive-separate-transfer"
  provisionId := "cn_04_049#art85,cn_04_049#art94"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第85条、第94条衔接的分别移交候选解读"
             scopeNote := "研究用候选解释：将含个人信息部分与应归档材料分离处理并分别移交，以兼顾销毁与归档；原文未明定分离程序，未获有权解释确认，待法学复核。" }
  status := .unverified
  applies := fun c => c.formedInResponse = .established ∧ c.containsPersonalInfo = .established
  holds := fun c =>
    ((handoverStatus c).deletionRequired = .established →
        (c.destroysOriginalPersonalInfo = true ∨
          (c.separateTransferFeasible = true ∧ c.separatesPersonalInfoTransfer = true))) ∧
    ((handoverStatus c).archiveRequired = .established →
        (c.archivesOriginalMaterial = true ∨
          (c.separateTransferFeasible = true ∧ c.separatesPersonalInfoTransfer = true ∧
            c.archivesSeparatedMaterial = true))) ∧
    ¬ (c.containsPersonalInfo = .established ∧
        c.destroysOriginalPersonalInfo = true ∧ c.archivesOriginalMaterial = true)

/-- 严格文义下，同一含个人信息材料同时触发销毁与归档原样材料义务时不存在可同时履行的处理方案。
防误报；不作为缺陷入库；待法学复核。 -/
theorem handover_literal_unsatisfiable (c : HandoverCase)
    (hd : (handoverStatus c).deletionRequired = .established)
    (ha : (handoverStatus c).archiveRequired = .established)
    (hp : c.containsPersonalInfo = .established) :
    ¬ strictLiteralCandidate.holds c := by
  intro h
  have hdestroy : c.destroysOriginalPersonalInfo = true := h.1 hd
  have harchive : c.archivesOriginalMaterial = true := h.2.1 ha
  exact h.2.2 ⟨hp, hdestroy, harchive⟩

/-- 同一合成场景下，严格文义与匿名化解释结论相反：严格文义不可满足，匿名化处理可满足。
防误报；不作为缺陷入库；待法学复核。 -/
theorem handover_literal_vs_anonymization :
    (handoverStatus anonymizationWitness).deletionRequired = .established ∧
    (handoverStatus anonymizationWitness).archiveRequired = .established ∧
    (handoverStatus anonymizationWitness).literalConflictTrigger = .established ∧
    ¬ strictLiteralCandidate.holds anonymizationWitness ∧
    anonymizationCandidate.holds anonymizationWitness := by
  simp [handoverStatus, anonymizationWitness, strictLiteralCandidate,
    anonymizationCandidate, FactStatus.all, FactStatus.and, FactStatus.not]

/-- 同一合成场景下，特别规定优先解释允许保留原样材料，与严格文义相反。
防误报；不作为缺陷入库；待法学复核。 -/
theorem handover_literal_vs_specialRule :
    let c : HandoverCase := { anonymizationWitness with
      destroysOriginalPersonalInfo := false
      archivesOriginalMaterial := true
      archivesAnonymizedMaterial := false
      invokesSpecialRule := true
      anonymizationFeasible := false
      specialRuleEstablished := true }
    (handoverStatus c).deletionRequired = .established ∧
    ¬ strictLiteralCandidate.holds c ∧ specialRuleCandidate.holds c := by
  simp [handoverStatus, anonymizationWitness, strictLiteralCandidate, specialRuleCandidate,
    FactStatus.all, FactStatus.and, FactStatus.not]

/-- 同一合成场景下，归档属于依法留存例外的解释允许保留原样材料，与严格文义相反。
防误报；不作为缺陷入库；待法学复核。 -/
theorem handover_literal_vs_archiveRetention :
    let c : HandoverCase := { anonymizationWitness with
      destroysOriginalPersonalInfo := false
      archivesOriginalMaterial := true
      archivesAnonymizedMaterial := false
      invokesArchiveRetention := true
      anonymizationFeasible := false
      archiveRetentionRecognized := true }
    (handoverStatus c).deletionRequired = .established ∧
    ¬ strictLiteralCandidate.holds c ∧ archiveRetentionCandidate.holds c := by
  simp [handoverStatus, anonymizationWitness, strictLiteralCandidate, archiveRetentionCandidate,
    FactStatus.all, FactStatus.and, FactStatus.not]

/-- 同一合成场景下，分别移交解释以分离处理满足归档，与严格文义相反，且不同于匿名化解释。
防误报；不作为缺陷入库；待法学复核。 -/
theorem handover_literal_vs_separateTransfer :
    let c : HandoverCase := { anonymizationWitness with
      archivesAnonymizedMaterial := false
      archivesSeparatedMaterial := true
      separatesPersonalInfoTransfer := true
      anonymizationFeasible := false
      separateTransferFeasible := true }
    (handoverStatus c).deletionRequired = .established ∧
    ¬ strictLiteralCandidate.holds c ∧
    separateTransferCandidate.holds c ∧
    ¬ anonymizationCandidate.holds c := by
  simp [handoverStatus, anonymizationWitness, strictLiteralCandidate,
    separateTransferCandidate, anonymizationCandidate, FactStatus.all, FactStatus.and,
    FactStatus.not]

/-- 五项并列候选解释全部保持 unverified，不得进入现行规则集，也不得据此认定立法瑕疵。
防误报；不作为缺陷入库；待法学复核。 -/
theorem handover_candidates_unverified :
    (handoverStatus anonymizationWitness).literalConflictTrigger = .established ∧
    strictLiteralCandidate.status = .unverified ∧
    anonymizationCandidate.status = .unverified ∧
    specialRuleCandidate.status = .unverified ∧
    archiveRetentionCandidate.status = .unverified ∧
    separateTransferCandidate.status = .unverified ∧
    strictLiteralCandidate.isCurrent = false ∧
    anonymizationCandidate.isCurrent = false ∧
    specialRuleCandidate.isCurrent = false ∧
    archiveRetentionCandidate.isCurrent = false ∧
    separateTransferCandidate.isCurrent = false := by
  simp [handoverStatus, anonymizationWitness, strictLiteralCandidate, anonymizationCandidate,
    specialRuleCandidate, archiveRetentionCandidate, separateTransferCandidate,
    Interpretation.Candidate.isCurrent, Interpretation.CandidateStatus.inCurrentRuleSet,
    FactStatus.all, FactStatus.and, FactStatus.not]

end CnLaw.Semantics.EmergencyResponse
