import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国生态环境法典》危险废物污染防治补充规则

《中华人民共和国生态环境法典》（`cn_07_001`）自 2026-08-15 施行。
本模块补充既有 `HazardousWaste` 专题（已覆盖第 528、533 条第 2 款、534、535 条第 3 款、
536 条第 2 款、537 条第 2 款、538、543、544 条第 3–4 款）未建模的危险废物污染防治
条款，法源逐字取自固定镜像 `lexifina/china-law@8cfb75cfc5` 的第 531、532、533 条第 1 款、
535 条第 1–2 款、536 条第 1 款、539、540、541、542 条。

涵盖：危险废物识别标志设置（531）；产生单位管理计划、管理台账、申报、计划内容与备案
（532 条第 1–2 款）；产生单位贮存、利用、处置合规（533 条第 1 款）；分类收集贮存与
禁止混合性质不相容且未经安全性处置的危险废物（535 条第 1 款）；贮存防护措施与禁止
混入非危险废物贮存（535 条第 2 款）；危险废物转移联单（536 条第 1 款）；意外事故
防范措施与应急预案制定备案及主管部门监督检查（539）；事故或突发性事件造成严重污染
单位的应急响应义务（540）；主管部门报告、政府采取措施与责令停止作业权限（541）；
重点集中处置设施、场所退役前污染防治措施与退役费用预提（542）。

第 532 条第 3 款“已经取得排污许可证的，执行排污许可管理制度的规定”存在“一般管理
义务继续适用”与“改依排污许可管理制度”两种衔接读法，本模块并列建模并以
`Interpretation.Candidate` / `Interpretation.DisagreeOn` 证明分歧，不擅自择一。
所有事实以 `FactStatus` 三值记录；未核定事实不推定为成立、违法或越权。开放标准、
“擅自”“严重污染”“有效措施”“国家规定”等要件由外部核定。本模块不主张发现立法
缺陷，具体适用待法学复核。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.HazardousWasteSupp

open CnLaw CnLaw.Organization

/-! ## 三值逻辑辅助恒等式（非法律判断） -/

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_eq_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated :=
  FactStatus.or_eq_negated_iff a b

@[legal_auxiliary "三值合取为否定当且仅当至少一项为否定"]
private theorem fs_all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
    show (x.and (FactStatus.all xs)) = .negated ↔
      ∃ y ∈ x :: xs, y = .negated
    rw [fs_and_eq_negated_iff]
    constructor
    · rintro (hx | hxs)
      · exact ⟨x, by simp, hx⟩
      · rcases (fs_all_eq_negated_iff xs).mp hxs with ⟨y, hy, hneg⟩
        exact ⟨y, by simp [hy], hneg⟩
    · rintro ⟨y, hy, hneg⟩
      rcases List.mem_cons.mp hy with hyx | hyxs
      · cases hyx
        exact Or.inl hneg
      · exact Or.inr ((fs_all_eq_negated_iff xs).mpr ⟨y, hyxs, hneg⟩)

@[legal_auxiliary "三值否定析取成立当且仅当两项均为否定"]
private theorem fs_not_or_eq_established_iff (a b : FactStatus) :
    (a.or b).not = .established ↔ a = .negated ∧ b = .negated := by
  rw [fs_not_eq_established_iff, fs_or_eq_negated_iff]

@[legal_auxiliary "三值否定合取成立当且仅当至少一项为否定"]
private theorem fs_not_and_eq_established_iff (a b : FactStatus) :
    (a.and b).not = .established ↔ a = .negated ∨ b = .negated := by
  rw [fs_not_eq_established_iff, fs_and_eq_negated_iff]

@[legal_auxiliary "三值合取任一因子为否定时合取为否定"]
private theorem fs_and_negated_right (a : FactStatus) :
    a.and .negated = .negated := by cases a <;> rfl

@[legal_auxiliary "三值合取任一因子为否定时合取为否定"]
private theorem fs_and_negated_left (b : FactStatus) :
    FactStatus.negated.and b = .negated := by cases b <;> rfl

@[legal_auxiliary "三值合取中已证实左因子不改变右因子"]
private theorem fs_and_established_left (b : FactStatus) :
    FactStatus.established.and b = b := by cases b <;> rfl

@[legal_auxiliary "三值合取中已证实右因子不改变左因子"]
private theorem fs_and_established_right (a : FactStatus) :
    a.and .established = a := by cases a <;> rfl

@[legal_auxiliary "三值析取中已证实任一因子使析取成立"]
private theorem fs_or_established_left (b : FactStatus) :
    FactStatus.established.or b = .established := by cases b <;> rfl

@[legal_auxiliary "三值析取中已证实任一因子使析取成立"]
private theorem fs_or_established_right (a : FactStatus) :
    a.or .established = .established := by cases a <;> rfl

@[legal_auxiliary "三值析取中否定左因子不改变右因子"]
private theorem fs_or_negated_left (b : FactStatus) :
    FactStatus.negated.or b = b := by cases b <;> rfl

@[legal_auxiliary "三值析取中否定右因子不改变左因子"]
private theorem fs_or_negated_right (a : FactStatus) :
    a.or .negated = a := by cases a <;> rfl

@[legal_auxiliary "三值否定对已证实值的计算结果"]
private theorem fs_not_established : FactStatus.established.not = .negated := rfl

@[legal_auxiliary "三值否定对否定值的计算结果"]
private theorem fs_not_negated : FactStatus.negated.not = .established := rfl

@[legal_auxiliary "三值否定对未定值的计算结果"]
private theorem fs_not_undetermined : FactStatus.undetermined.not = .undetermined := rfl

@[legal_auxiliary "单元素三值合取列表等于该元素"]
private theorem fs_all_singleton (a : FactStatus) :
    FactStatus.all [a] = a := by cases a <;> rfl

@[legal_auxiliary "空三值合取列表为已证实"]
private theorem fs_all_nil : FactStatus.all [] = .established := rfl

@[legal_auxiliary "三值合取列表按首项递归展开"]
private theorem fs_all_cons (a : FactStatus) (xs : List FactStatus) :
    FactStatus.all (a :: xs) = a.and (FactStatus.all xs) := rfl

attribute [local simp] fs_and_negated_left fs_and_negated_right
  fs_and_established_left fs_and_established_right
  fs_or_established_left fs_or_established_right
  fs_or_negated_left fs_or_negated_right
  fs_all_singleton fs_all_nil fs_all_cons
  fs_not_established fs_not_negated fs_not_undetermined

@[legal_auxiliary "单元素列表中是否存在否定项等价于该元素被否定"]
private theorem fs_mem_singleton_neg_iff (a : FactStatus) :
    (∃ r ∈ [a], r = .negated) ↔ a = .negated := by
  constructor
  · rintro ⟨r, hr, hneg⟩
    simp only [List.mem_singleton] at hr
    rw [← hr]
    exact hneg
  · intro ha
    exact ⟨a, by simp, ha⟩

@[legal_auxiliary "两元素列表中是否存在否定项等价于任一元素被否定"]
private theorem fs_mem_pair_neg_iff (a b : FactStatus) :
    (∃ r ∈ [a, b], r = .negated) ↔
      a = .negated ∨ b = .negated := by
  constructor
  · rintro ⟨r, hr, hneg⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl hneg
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr hneg
      · simp at hr
  · rintro (ha | hb)
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩

@[legal_auxiliary "三元素列表中是否存在否定项等价于任一元素被否定"]
private theorem fs_mem_triple_neg_iff (a b c : FactStatus) :
    (∃ r ∈ [a, b, c], r = .negated) ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  constructor
  · rintro ⟨r, hr, hneg⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Or.inl hneg
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Or.inr (Or.inl hneg)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inr (Or.inr hneg)
        · simp at hr
  · rintro (ha | hb | hc)
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩
    · exact ⟨c, by simp, hc⟩

/-- 在触发要件成立且所列任一义务要件被否定时，构成义务违反或禁令触发。
这与法条“应当……”“禁止……”的择一违反结构同构，不增设触发要件。 -/
@[legal_auxiliary "统一三值义务违反判定函数，非独立法律模型"]
private def breachOf (trigger : FactStatus) (requirements : List FactStatus) : FactStatus :=
  trigger.and (FactStatus.all requirements).not

@[legal_auxiliary "三值义务违反函数展开为触发要件成立且存在被否定义务要件"]
private theorem breachOf_iff (trigger : FactStatus) (requirements : List FactStatus) :
    breachOf trigger requirements = .established ↔
      trigger = .established ∧ ∃ r ∈ requirements, r = .negated := by
  unfold breachOf
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
    fs_all_eq_negated_iff]

@[legal_auxiliary "三值义务违反被否定当且仅当触发要件被否定或全部义务要件成立"]
private theorem breachOf_negated_iff (trigger : FactStatus) (requirements : List FactStatus) :
    breachOf trigger requirements = .negated ↔
      trigger = .negated ∨ ∀ r ∈ requirements, r = .established := by
  unfold breachOf
  rw [fs_and_eq_negated_iff, fs_not_eq_negated_iff,
    FactStatus.all_eq_established_iff]

@[legal_auxiliary "单项义务违反判定展开为触发要件成立且该义务被否定"]
private theorem breachOf_singleton_iff (trigger a : FactStatus) :
    breachOf trigger [a] = .established ↔
      trigger = .established ∧ a = .negated := by
  rw [breachOf_iff, fs_mem_singleton_neg_iff]

@[legal_auxiliary "两项义务违反判定展开为触发要件成立且任一义务被否定"]
private theorem breachOf_pair_iff (trigger a b : FactStatus) :
    breachOf trigger [a, b] = .established ↔
      trigger = .established ∧ (a = .negated ∨ b = .negated) := by
  rw [breachOf_iff, fs_mem_pair_neg_iff]

@[legal_auxiliary "三项义务违反判定展开为触发要件成立且任一义务被否定"]
private theorem breachOf_triple_iff (trigger a b c : FactStatus) :
    breachOf trigger [a, b, c] = .established ↔
      trigger = .established ∧ (a = .negated ∨ b = .negated ∨ c = .negated) := by
  rw [breachOf_iff, fs_mem_triple_neg_iff]

/-! ## 第 531 条：危险废物识别标志设置 -/

@[legal_source] def art531 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 531, "1"⟩
  quotation := "对危险废物的容器和包装物以及收集、贮存、运输、利用、处置危险废物的设施、场所，应当按照规定设置危险废物识别标志。"

@[legal_model] structure IdentificationSignFacts where
  /-- 该容器或者包装物用于盛装危险废物。 -/
  containerOrPackagingOfHazardousWaste : FactStatus
  /-- 该设施、场所用于收集、贮存、运输、利用、处置危险废物。 -/
  facilityOrSiteForHazardousWasteActivity : FactStatus
  /-- 已按照规定设置危险废物识别标志。 -/
  signsSetAsRequired : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def identificationSignDuty :
    LegalModel (IdentificationSignFacts → FactStatus) :=
  ⟨{ source := art531
     methods := [.literal]
     conclusion := "危险废物的容器、包装物，或者用于收集、贮存、运输、利用、处置危险废物的设施、场所，未按照规定设置危险废物识别标志的，设置义务未履行。"
     scopeNote := "仅判断识别标志设置义务是否未履行；识别标志的具体样式、内容与设置规范由“按照规定”外部核定。不判断行政处罚或标志是否符合标准之外的其他责任。"
     assumptions := ["将容器、包装物与设施、场所作为两类并列对象，任一落入范围即适用本义务。"]
     externalFacts := ["是否为危险废物的容器或者包装物；是否属于收集、贮存、运输、利用、处置危险废物的设施、场所；是否已按照规定设置危险废物识别标志。"] },
   fun f =>
     breachOf (f.containerOrPackagingOfHazardousWaste.or
       f.facilityOrSiteForHazardousWasteActivity)
       [f.signsSetAsRequired]⟩

theorem identification_sign_breach_iff (f : IdentificationSignFacts) :
    identificationSignDuty.expected f = .established ↔
      (f.containerOrPackagingOfHazardousWaste = .established ∨
        f.facilityOrSiteForHazardousWasteActivity = .established) ∧
        f.signsSetAsRequired = .negated := by
  change breachOf (f.containerOrPackagingOfHazardousWaste.or
    f.facilityOrSiteForHazardousWasteActivity) [f.signsSetAsRequired] =
      .established ↔ _
  rw [breachOf_singleton_iff, fs_or_eq_established_iff]

theorem identification_sign_compliant (f : IdentificationSignFacts)
    (hs : f.signsSetAsRequired = .established) :
    identificationSignDuty.expected f = .negated := by
  change breachOf (f.containerOrPackagingOfHazardousWaste.or
    f.facilityOrSiteForHazardousWasteActivity) [f.signsSetAsRequired] = .negated
  rw [breachOf_negated_iff]
  right
  intro r hr
  simp only [List.mem_singleton] at hr
  exact hr ▸ hs

theorem identification_sign_out_of_scope (f : IdentificationSignFacts)
    (hc : f.containerOrPackagingOfHazardousWaste = .negated)
    (hf : f.facilityOrSiteForHazardousWasteActivity = .negated) :
    identificationSignDuty.expected f = .negated := by
  change breachOf (f.containerOrPackagingOfHazardousWaste.or
    f.facilityOrSiteForHazardousWasteActivity) [f.signsSetAsRequired] = .negated
  rw [breachOf_negated_iff]
  left
  rw [hc, hf]
  rfl

theorem identification_sign_open (f : IdentificationSignFacts)
    (hc : f.containerOrPackagingOfHazardousWaste = .established)
    (hs : f.signsSetAsRequired = .undetermined) :
    identificationSignDuty.expected f = .undetermined := by
  change breachOf (f.containerOrPackagingOfHazardousWaste.or
    f.facilityOrSiteForHazardousWasteActivity) [f.signsSetAsRequired] = .undetermined
  rw [hc, hs]
  simp only [breachOf, fs_or_established_left, fs_all_singleton,
    fs_not_undetermined, fs_and_established_left]

/-! ## 第 532 条：产生危险废物单位的管理计划、台账、申报与衔接 -/

@[legal_source] def art532p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 532, "1"⟩
  quotation := "产生危险废物的单位，应当按照国家规定制定危险废物管理计划；建立危险废物管理台账，如实记录有关信息，并通过国家危险废物信息管理系统向所在地生态环境主管部门申报危险废物的种类、产生量、流向、贮存、利用、处置等有关资料。"

@[legal_source] def art532p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 532, "2"⟩
  quotation := "前款所称危险废物管理计划应当包括减少危险废物产生量和降低危险废物危害性的措施以及危险废物贮存、利用、处置措施。危险废物管理计划应当报产生危险废物的单位所在地生态环境主管部门备案。"

@[legal_source] def art532p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 532, "3"⟩
  quotation := "产生危险废物的单位已经取得排污许可证的，执行排污许可管理制度的规定。"

@[legal_model] structure GeneratorReportingFacts where
  /-- 该单位产生危险废物。 -/
  generatesHazardousWaste : FactStatus
  /-- 已按照国家规定制定危险废物管理计划。 -/
  planFormulated : FactStatus
  /-- 已建立危险废物管理台账。 -/
  ledgerEstablished : FactStatus
  /-- 台账如实记录有关信息。 -/
  recordsTruthful : FactStatus
  /-- 已通过国家危险废物信息管理系统申报。 -/
  reportViaSystem : FactStatus
  /-- 已向所在地生态环境主管部门申报。 -/
  reportedToLocalEcologyDept : FactStatus
  /-- 已申报种类、产生量、流向、贮存、利用、处置等有关资料。 -/
  reportContentComplete : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure GeneratorReportingOutcome where
  planBreach : FactStatus
  ledgerBreach : FactStatus
  reportBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def generatorReportingDuties :
    LegalModel (GeneratorReportingFacts → GeneratorReportingOutcome) :=
  ⟨{ source := art532p1
     methods := [.literal]
     conclusion := "产生危险废物的单位未制定管理计划、未建立台账或者未如实记录、或者未通过国家危险废物信息管理系统向所在地生态环境主管部门申报法定资料，分别构成各项义务未履行。"
     scopeNote := "仅判断第 1 款制定的管理计划、台账记录与信息申报三项义务；管理计划内容与备案见第 2 款模型，排污许可衔接见第 3 款模型。未将国家规定、信息系统操作规范及资料范围自行具体化，由外部核定。"
     assumptions := ["三项义务均以该单位产生危险废物为适用前提；同一单位同一批次事实分别核定三项义务。"]
     externalFacts := ["是否产生危险废物；是否制定管理计划；是否建立管理台账并如实记录；是否通过国家危险废物信息管理系统向所在地生态环境主管部门申报法定种类、产生量、流向、贮存、利用、处置等资料。"] },
   fun f =>
     let trigger := f.generatesHazardousWaste
     ⟨breachOf trigger [f.planFormulated],
      breachOf trigger [f.ledgerEstablished, f.recordsTruthful],
      breachOf trigger [f.reportViaSystem, f.reportedToLocalEcologyDept,
        f.reportContentComplete]⟩⟩

theorem generator_plan_breach_iff (f : GeneratorReportingFacts) :
    (generatorReportingDuties.expected f).planBreach = .established ↔
      f.generatesHazardousWaste = .established ∧
        f.planFormulated = .negated := by
  change breachOf f.generatesHazardousWaste [f.planFormulated] = .established ↔ _
  rw [breachOf_singleton_iff]

theorem generator_ledger_breach_iff (f : GeneratorReportingFacts) :
    (generatorReportingDuties.expected f).ledgerBreach = .established ↔
      f.generatesHazardousWaste = .established ∧
        (f.ledgerEstablished = .negated ∨ f.recordsTruthful = .negated) := by
  change breachOf f.generatesHazardousWaste
    [f.ledgerEstablished, f.recordsTruthful] = .established ↔ _
  rw [breachOf_pair_iff]

theorem generator_report_breach_iff (f : GeneratorReportingFacts) :
    (generatorReportingDuties.expected f).reportBreach = .established ↔
      f.generatesHazardousWaste = .established ∧
        (f.reportViaSystem = .negated ∨
          f.reportedToLocalEcologyDept = .negated ∨
          f.reportContentComplete = .negated) := by
  change breachOf f.generatesHazardousWaste
    [f.reportViaSystem, f.reportedToLocalEcologyDept,
      f.reportContentComplete] = .established ↔ _
  rw [breachOf_triple_iff]

theorem generator_reporting_compliant (f : GeneratorReportingFacts)
    (hg : f.generatesHazardousWaste = .established)
    (hp : f.planFormulated = .established)
    (hl : f.ledgerEstablished = .established)
    (ht : f.recordsTruthful = .established)
  (hs : f.reportViaSystem = .established)
  (hd : f.reportedToLocalEcologyDept = .established)
    (hc : f.reportContentComplete = .established) :
    (generatorReportingDuties.expected f).planBreach = .negated ∧
      (generatorReportingDuties.expected f).ledgerBreach = .negated ∧
      (generatorReportingDuties.expected f).reportBreach = .negated := by
  simp [generatorReportingDuties, breachOf, hg, hp, hl, ht, hs, hd, hc]

theorem generator_reporting_non_generator (f : GeneratorReportingFacts)
  (hg : f.generatesHazardousWaste = .negated) :
    (generatorReportingDuties.expected f).planBreach = .negated ∧
      (generatorReportingDuties.expected f).ledgerBreach = .negated ∧
      (generatorReportingDuties.expected f).reportBreach = .negated := by
  simp [generatorReportingDuties, breachOf, hg]

theorem generator_reporting_open (f : GeneratorReportingFacts)
    (hg : f.generatesHazardousWaste = .established)
    (hp : f.planFormulated = .undetermined)
    (hl : f.ledgerEstablished = .established)
    (ht : f.recordsTruthful = .undetermined)
    (hs : f.reportViaSystem = .established)
    (hd : f.reportedToLocalEcologyDept = .established)
    (hc : f.reportContentComplete = .undetermined) :
    (generatorReportingDuties.expected f).planBreach = .undetermined ∧
      (generatorReportingDuties.expected f).ledgerBreach = .undetermined ∧
      (generatorReportingDuties.expected f).reportBreach = .undetermined := by
  simp [generatorReportingDuties, breachOf, hg, hp, hl, ht, hs, hd, hc]

@[legal_model] structure GeneratorPlanContentFacts where
  /-- 该单位产生危险废物。 -/
  generatesHazardousWaste : FactStatus
  /-- 管理计划包括减少产生量和降低危害性的措施。 -/
  reductionMeasures : FactStatus
  /-- 管理计划包括贮存、利用、处置措施。 -/
  handlingMeasures : FactStatus
  /-- 管理计划已报所在地生态环境主管部门备案。 -/
  planFiled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure GeneratorPlanContentOutcome where
  planContentBreach : FactStatus
  planFilingBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def generatorPlanRequirements :
    LegalModel (GeneratorPlanContentFacts → GeneratorPlanContentOutcome) :=
  ⟨{ source := art532p2
     methods := [.literal]
     conclusion := "产生危险废物的单位的管理计划缺少减少产生量和降低危害性措施或者贮存、利用、处置措施之一的，计划内容义务未履行；未报所在地生态环境主管部门备案的，备案义务未履行。"
     scopeNote := "仅判断第 2 款管理计划内容与备案两项要求；计划是否已按第 1 款制定、备案后审查及资料具体口径另核。"
     assumptions := ["管理计划内容的两类措施与向所在地生态环境主管部门备案分别独立判断。"]
     externalFacts := ["是否产生危险废物；管理计划是否包括减少产生量和降低危害性的措施；是否包括贮存、利用、处置措施；是否报所在地生态环境主管部门备案。"] },
   fun f =>
     let trigger := f.generatesHazardousWaste
     ⟨breachOf trigger [f.reductionMeasures, f.handlingMeasures],
      breachOf trigger [f.planFiled]⟩⟩

theorem generator_plan_content_breach_iff (f : GeneratorPlanContentFacts) :
    (generatorPlanRequirements.expected f).planContentBreach = .established ↔
      f.generatesHazardousWaste = .established ∧
        (f.reductionMeasures = .negated ∨ f.handlingMeasures = .negated) := by
  change breachOf f.generatesHazardousWaste
    [f.reductionMeasures, f.handlingMeasures] = .established ↔ _
  rw [breachOf_pair_iff]

theorem generator_plan_filing_breach_iff (f : GeneratorPlanContentFacts) :
    (generatorPlanRequirements.expected f).planFilingBreach = .established ↔
      f.generatesHazardousWaste = .established ∧ f.planFiled = .negated := by
  change breachOf f.generatesHazardousWaste [f.planFiled] = .established ↔ _
  rw [breachOf_singleton_iff]

theorem generator_plan_compliant (f : GeneratorPlanContentFacts)
    (hg : f.generatesHazardousWaste = .established)
    (hr : f.reductionMeasures = .established)
    (hh : f.handlingMeasures = .established)
  (hf : f.planFiled = .established) :
    (generatorPlanRequirements.expected f).planContentBreach = .negated ∧
      (generatorPlanRequirements.expected f).planFilingBreach = .negated := by
  simp [generatorPlanRequirements, breachOf, hg, hr, hh, hf]

theorem generator_plan_open (f : GeneratorPlanContentFacts)
    (hg : f.generatesHazardousWaste = .established)
    (hr : f.reductionMeasures = .established)
    (hh : f.handlingMeasures = .undetermined)
  (hf : f.planFiled = .established) :
    (generatorPlanRequirements.expected f).planContentBreach = .undetermined ∧
      (generatorPlanRequirements.expected f).planFilingBreach = .negated := by
  simp [generatorPlanRequirements, breachOf, hg, hr, hh, hf]

@[legal_model] structure GeneratorPermitSystemFacts where
  /-- 该单位产生危险废物。 -/
  generatesHazardousWaste : FactStatus
  /-- 该单位已经取得排污许可证。 -/
  hasDischargePermit : FactStatus
  /-- 已履行第 1 款管理计划、台账与申报等一般管理义务。 -/
  performsGeneralManagementDuties : FactStatus
  /-- 已执行排污许可管理制度的规定。 -/
  followsPermitSystem : FactStatus
  deriving DecidableEq, Repr

/-- 衔接读法一：已取得排污许可证的产生单位，继续执行管理计划等一般管理义务，
同时执行排污许可管理制度的规定。 -/
@[legal_model] def permitSystemCumulative :
    LegalModel (GeneratorPermitSystemFacts → FactStatus) :=
  ⟨{ source := art532p3
     methods := [.literal, .systematic]
     supporting := [
       ⟨art532p1, .relatedProvision, "第 1 款规定产生单位的管理计划、台账与申报义务。"⟩,
       ⟨art532p2, .relatedProvision, "第 2 款规定管理计划内容与备案义务。"⟩]
     conclusion := "读法一：已取得排污许可证的产生单位，仍在管理计划等一般管理义务之外执行排污许可管理制度；任一类义务未履行的，构成衔接义务违反。"
     scopeNote := "与“持证后改依排污许可管理制度”的读法并列，不预设优先；仅判断持证产生单位两类管理要求的履行状态，不判断许可证核发、排污许可内容或处罚。"
     assumptions := ["两类管理要求均作为持证产生单位的并行义务，任一被否定即成立违反。"]
     externalFacts := ["是否产生危险废物；是否已取得排污许可证；是否履行管理计划、台账、申报与备案等一般管理义务；是否执行排污许可管理制度的规定。"] },
   fun f =>
     breachOf (f.generatesHazardousWaste.and f.hasDischargePermit)
       [f.performsGeneralManagementDuties, f.followsPermitSystem]⟩

/-- 衔接读法二：已取得排污许可证的产生单位，改依排污许可管理制度执行，
一般管理义务不再并行要求。 -/
@[legal_model] def permitSystemSubstitution :
    LegalModel (GeneratorPermitSystemFacts → FactStatus) :=
  ⟨{ source := art532p3
     methods := [.literal, .systematic]
     supporting := [
       ⟨art532p1, .relatedProvision, "第 1 款规定产生单位的管理计划、台账与申报义务。"⟩,
       ⟨art532p2, .relatedProvision, "第 2 款规定管理计划内容与备案义务。"⟩]
     conclusion := "读法二：已取得排污许可证的产生单位改依排污许可管理制度执行，其衔接义务违反以未执行排污许可管理制度为要件。"
     scopeNote := "与“一般管理义务继续并行适用”的读法并列，不预设优先；仅判断持证产生单位是否执行排污许可管理制度，不判断许可证核发、排污许可内容或处罚。"
     assumptions := ["持证后以排污许可管理制度替代第 1、2 款一般管理义务；非持证产生单位不适用本款该读法。"]
     externalFacts := ["是否产生危险废物；是否已取得排污许可证；是否执行排污许可管理制度的规定。"] },
   fun f =>
     breachOf (f.generatesHazardousWaste.and f.hasDischargePermit)
       [f.followsPermitSystem]⟩

theorem permit_cumulative_breach_iff (f : GeneratorPermitSystemFacts) :
    permitSystemCumulative.expected f = .established ↔
      f.generatesHazardousWaste = .established ∧
        f.hasDischargePermit = .established ∧
        (f.performsGeneralManagementDuties = .negated ∨
          f.followsPermitSystem = .negated) := by
  change breachOf (f.generatesHazardousWaste.and f.hasDischargePermit)
    [f.performsGeneralManagementDuties, f.followsPermitSystem] =
      .established ↔ _
  rw [breachOf_pair_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨hg, hp⟩, h⟩
    exact ⟨hg, hp, h⟩
  · rintro ⟨hg, hp, h⟩
    exact ⟨⟨hg, hp⟩, h⟩

theorem permit_substitution_breach_iff (f : GeneratorPermitSystemFacts) :
    permitSystemSubstitution.expected f = .established ↔
      f.generatesHazardousWaste = .established ∧
        f.hasDischargePermit = .established ∧
        f.followsPermitSystem = .negated := by
  change breachOf (f.generatesHazardousWaste.and f.hasDischargePermit)
    [f.followsPermitSystem] = .established ↔ _
  rw [breachOf_singleton_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨hg, hp⟩, h⟩
    exact ⟨hg, hp, h⟩
  · rintro ⟨hg, hp, h⟩
    exact ⟨⟨hg, hp⟩, h⟩

theorem permit_holder_compliant_both (f : GeneratorPermitSystemFacts)
    (hg : f.generatesHazardousWaste = .established)
    (hp : f.hasDischargePermit = .established)
    (hgen : f.performsGeneralManagementDuties = .established)
  (hpermit : f.followsPermitSystem = .established) :
    permitSystemCumulative.expected f = .negated ∧
      permitSystemSubstitution.expected f = .negated := by
  simp [permitSystemCumulative, permitSystemSubstitution, breachOf,
    hg, hp, hgen, hpermit]

@[legal_auxiliary "用于呈现第 532 条第 3 款两种衔接读法分歧的同一事实场景"]
private def permitSubstitutionCase : GeneratorPermitSystemFacts where
  generatesHazardousWaste := .established
  hasDischargePermit := .established
  performsGeneralManagementDuties := .negated
  followsPermitSystem := .established

/-- 持证产生单位未履行一般管理义务但已执行排污许可管理制度的，并列读法一成立违反，读法二不成立。 -/
theorem permit_readings_disagree :
    permitSystemCumulative.expected permitSubstitutionCase = .established ∧
      permitSystemSubstitution.expected permitSubstitutionCase = .negated := by
  decide

@[legal_auxiliary "将第 532 条第 3 款两种衔接读法投影为候选解释，供同一事实下的分歧证明使用"]
private def permitSystemCandidate (id : String)
    (model : LegalModel (GeneratorPermitSystemFacts → FactStatus)) :
    Interpretation.Candidate GeneratorPermitSystemFacts where
  id := id
  provisionId := "cn_07_001:532:3"
  methods := model.reading.methods
  basis := { kind := .statutoryText,
             sourceTitle := "中华人民共和国生态环境法典第532条第3款",
             effectiveDate := some 20260815,
             scopeNote := model.reading.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun f => model.expected f = .established

theorem permit_readings_disagree_on :
    Interpretation.DisagreeOn (fun _ : GeneratorPermitSystemFacts => True)
      (permitSystemCandidate "cumulative" permitSystemCumulative).holds
      (permitSystemCandidate "substitution" permitSystemSubstitution).holds := by
  refine ⟨permitSubstitutionCase, trivial, Or.inl ⟨?_, ?_⟩⟩
  · change permitSystemCumulative.expected permitSubstitutionCase = .established
    decide
  · change ¬ (permitSystemSubstitution.expected permitSubstitutionCase = .established)
    decide

/-! ## 第 533 条第 1 款：产生单位贮存、利用、处置危险废物的合规义务 -/

@[legal_source] def art533p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 533, "1"⟩
  quotation := "产生危险废物的单位，应当按照国家规定和生态环境保护标准的要求贮存、利用、处置危险废物。"

@[legal_model] structure GeneratorHandlingFacts where
  /-- 该单位产生危险废物。 -/
  generatesHazardousWaste : FactStatus
  /-- 该单位贮存危险废物。 -/
  storingHazardousWaste : FactStatus
  /-- 该单位利用危险废物。 -/
  utilizingHazardousWaste : FactStatus
  /-- 该单位处置危险废物。 -/
  disposingHazardousWaste : FactStatus
  /-- 符合国家规定的要求。 -/
  meetsNationalRules : FactStatus
  /-- 符合生态环境保护标准的要求。 -/
  meetsEcologicalStandards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def generatorHandlingDuty :
    LegalModel (GeneratorHandlingFacts → FactStatus) :=
  ⟨{ source := art533p1
     methods := [.literal]
     conclusion := "产生危险废物的单位实施贮存、利用、处置任一行为，未符合国家规定要求或者未符合生态环境保护标准要求的，合规义务未履行。"
     scopeNote := "仅判断第 1 款产生单位贮存、利用、处置危险废物的合规要求；第 2 款擅自倾倒等禁令由既有 `HazardousWaste` 专题覆盖，本模型不重复。是否产生危险废物及是否实施行为由外部核定。"
     assumptions := ["“国家规定和生态环境保护标准的要求”拆分为两项独立要求，任一被否定即未满足；二者均未核定而均未否定时保留未决。"]
     externalFacts := ["是否产生危险废物；是否实施贮存、利用、处置任一行为；是否符合国家规定要求；是否符合生态环境保护标准要求。"] },
   fun f =>
     breachOf (f.generatesHazardousWaste.and
       ((f.storingHazardousWaste.or f.utilizingHazardousWaste).or
         f.disposingHazardousWaste))
       [f.meetsNationalRules, f.meetsEcologicalStandards]⟩

theorem generator_handling_breach_iff (f : GeneratorHandlingFacts) :
    generatorHandlingDuty.expected f = .established ↔
      f.generatesHazardousWaste = .established ∧
        (f.storingHazardousWaste = .established ∨
          f.utilizingHazardousWaste = .established ∨
          f.disposingHazardousWaste = .established) ∧
        (f.meetsNationalRules = .negated ∨
          f.meetsEcologicalStandards = .negated) := by
  change breachOf (f.generatesHazardousWaste.and
    ((f.storingHazardousWaste.or f.utilizingHazardousWaste).or
      f.disposingHazardousWaste))
    [f.meetsNationalRules, f.meetsEcologicalStandards] = .established ↔ _
  rw [breachOf_pair_iff, FactStatus.and_eq_established_iff, fs_or_eq_established_iff,
    fs_or_eq_established_iff]
  constructor
  · rintro ⟨⟨hg, hor⟩, hr⟩
    rcases hor with (hst | hu) | hd
    · exact ⟨hg, Or.inl hst, hr⟩
    · exact ⟨hg, Or.inr (Or.inl hu), hr⟩
    · exact ⟨hg, Or.inr (Or.inr hd), hr⟩
  · rintro ⟨hg, h, hr⟩
    refine ⟨⟨hg, ?_⟩, hr⟩
    rcases h with hst | hu | hd
    · exact Or.inl (Or.inl hst)
    · exact Or.inl (Or.inr hu)
    · exact Or.inr hd

theorem generator_handling_compliant (f : GeneratorHandlingFacts)
    (hg : f.generatesHazardousWaste = .established)
    (hb : f.storingHazardousWaste = .established ∨
      f.utilizingHazardousWaste = .established ∨
      f.disposingHazardousWaste = .established)
    (hn : f.meetsNationalRules = .established)
    (hs : f.meetsEcologicalStandards = .established) :
    generatorHandlingDuty.expected f = .negated := by
  rcases hb with h | h | h
  · simp [generatorHandlingDuty, breachOf, hg, h, hn, hs]
  · simp [generatorHandlingDuty, breachOf, hg, h, hn, hs]
  · simp [generatorHandlingDuty, breachOf, hg, h, hn, hs]

theorem generator_handling_not_applicable (f : GeneratorHandlingFacts)
  (hg : f.generatesHazardousWaste = .negated) :
    generatorHandlingDuty.expected f = .negated := by
  change breachOf (f.generatesHazardousWaste.and
    ((f.storingHazardousWaste.or f.utilizingHazardousWaste).or
      f.disposingHazardousWaste))
    [f.meetsNationalRules, f.meetsEcologicalStandards] = .negated
  rw [breachOf_negated_iff]
  left
  rw [hg]
  rfl

theorem generator_handling_no_handling (f : GeneratorHandlingFacts)
    (hg : f.generatesHazardousWaste = .established)
    (hst : f.storingHazardousWaste = .negated)
    (hu : f.utilizingHazardousWaste = .negated)
  (hd : f.disposingHazardousWaste = .negated) :
    generatorHandlingDuty.expected f = .negated := by
  simp [generatorHandlingDuty, breachOf, hg, hst, hu, hd]

theorem generator_handling_open (f : GeneratorHandlingFacts)
    (hg : f.generatesHazardousWaste = .established)
    (hst : f.storingHazardousWaste = .established)
    (hu : f.utilizingHazardousWaste = .negated)
    (hd : f.disposingHazardousWaste = .negated)
    (hn : f.meetsNationalRules = .established)
  (hs : f.meetsEcologicalStandards = .undetermined) :
    generatorHandlingDuty.expected f = .undetermined := by
  simp [generatorHandlingDuty, breachOf, hg, hst, hu, hd, hn, hs]

/-! ## 第 535 条第 1 款：分类收集贮存与禁止混合不相容危险废物 -/

@[legal_source] def art535p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 535, "1"⟩
  quotation := "收集、贮存危险废物，应当按照危险废物特性分类进行。禁止混合收集、贮存、运输或者处置性质不相容而未经安全性处置的危险废物。"

@[legal_model] structure HazardousWasteClassificationFacts where
  /-- 收集危险废物。 -/
  collectingHazardousWaste : FactStatus
  /-- 贮存危险废物。 -/
  storingHazardousWaste : FactStatus
  /-- 已按照危险废物特性分类进行。 -/
  classifiedByCharacteristics : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def hazardousWasteClassificationDuty :
    LegalModel (HazardousWasteClassificationFacts → FactStatus) :=
  ⟨{ source := art535p1
     methods := [.literal]
     conclusion := "收集或者贮存危险废物，未按照危险废物特性分类进行的，分类义务未履行。"
     scopeNote := "仅判断第 1 款第 1 句收集、贮存环节的分类义务；本句未限定为经营活动单位，故不将主体限缩为经营单位。具体分类标准由外部核定。"
     assumptions := ["收集与贮存任一行为成立即触发分类义务，不将贮存后分类或运输环节一并纳入本句。"]
     externalFacts := ["是否实施收集或者贮存危险废物的行为；是否按照危险废物特性分类进行。"] },
   fun f =>
     breachOf (f.collectingHazardousWaste.or f.storingHazardousWaste)
       [f.classifiedByCharacteristics]⟩

theorem classification_breach_iff (f : HazardousWasteClassificationFacts) :
    hazardousWasteClassificationDuty.expected f = .established ↔
      (f.collectingHazardousWaste = .established ∨
        f.storingHazardousWaste = .established) ∧
        f.classifiedByCharacteristics = .negated := by
  change breachOf (f.collectingHazardousWaste.or f.storingHazardousWaste)
    [f.classifiedByCharacteristics] = .established ↔ _
  rw [breachOf_singleton_iff, fs_or_eq_established_iff]

theorem classification_compliant (f : HazardousWasteClassificationFacts)
    (hc : f.collectingHazardousWaste = .established)
    (hk : f.classifiedByCharacteristics = .established) :
    hazardousWasteClassificationDuty.expected f = .negated := by
  simp [hazardousWasteClassificationDuty, breachOf, hc, hk]

theorem classification_not_applicable (f : HazardousWasteClassificationFacts)
    (hc : f.collectingHazardousWaste = .negated)
    (hs : f.storingHazardousWaste = .negated) :
    hazardousWasteClassificationDuty.expected f = .negated := by
  change breachOf (f.collectingHazardousWaste.or f.storingHazardousWaste)
    [f.classifiedByCharacteristics] = .negated
  rw [breachOf_negated_iff]
  left
  rw [hc, hs]
  rfl

theorem classification_open (f : HazardousWasteClassificationFacts)
    (hc : f.collectingHazardousWaste = .established)
    (hk : f.classifiedByCharacteristics = .undetermined) :
    hazardousWasteClassificationDuty.expected f = .undetermined := by
  change breachOf (f.collectingHazardousWaste.or f.storingHazardousWaste)
    [f.classifiedByCharacteristics] = .undetermined
  rw [hc, hk]
  simp only [breachOf, fs_or_established_left, fs_all_singleton,
    fs_not_undetermined, fs_and_established_left]

@[legal_model] structure HazardousWasteMixingFacts where
  /-- 在收集环节混合危险废物。 -/
  mixingDuringCollection : FactStatus
  /-- 在贮存环节混合危险废物。 -/
  mixingDuringStorage : FactStatus
  /-- 在运输环节混合危险废物。 -/
  mixingDuringTransport : FactStatus
  /-- 在处置环节混合危险废物。 -/
  mixingDuringDisposal : FactStatus
  /-- 拟混合的危险废物性质不相容。 -/
  incompatibleNatures : FactStatus
  /-- 该性质不相容的危险废物已经安全性处置。 -/
  safetyDisposed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def incompatibleWasteMixingBan :
    LegalModel (HazardousWasteMixingFacts → FactStatus) :=
  ⟨{ source := art535p1
     methods := [.literal]
     conclusion := "在收集、贮存、运输或者处置任一环节混合性质不相容且未经安全性处置的危险废物的，触及第 1 款第 2 句禁令。"
     scopeNote := "仅判断第 1 款第 2 句混合禁令；性质不相容与是否经安全性处置分别由外部核定。已安全性处置或者性质不相容被否定的，不触发本句禁令，不将禁令改写为无条件绝对禁止。"
     assumptions := ["“性质不相容而未经安全性处置”作为并列要素：性质不相容成立且安全性处置被否定时禁止成立；安全性处置事实未核定时保留未决。"]
     externalFacts := ["是否在收集、贮存、运输、处置任一环节实施混合；危险废物性质是否不相容；是否已经安全性处置。"] },
   fun f =>
     let mixing := (f.mixingDuringCollection.or f.mixingDuringStorage).or
       (f.mixingDuringTransport.or f.mixingDuringDisposal)
     mixing.and (f.incompatibleNatures.and f.safetyDisposed.not)⟩

theorem incompatible_mixing_ban_iff (f : HazardousWasteMixingFacts) :
    incompatibleWasteMixingBan.expected f = .established ↔
      (f.mixingDuringCollection = .established ∨
        f.mixingDuringStorage = .established ∨
        f.mixingDuringTransport = .established ∨
        f.mixingDuringDisposal = .established) ∧
        f.incompatibleNatures = .established ∧
        f.safetyDisposed = .negated := by
  change ((f.mixingDuringCollection.or f.mixingDuringStorage).or
      (f.mixingDuringTransport.or f.mixingDuringDisposal)).and
      (f.incompatibleNatures.and f.safetyDisposed.not) = .established ↔ _
  simp only [FactStatus.and_eq_established_iff, fs_or_eq_established_iff,
    fs_not_eq_established_iff]
  constructor
  · rintro ⟨hm, hi, hs⟩
    rcases hm with (hC | hS) | (hT | hD)
    · exact ⟨Or.inl hC, hi, hs⟩
    · exact ⟨Or.inr (Or.inl hS), hi, hs⟩
    · exact ⟨Or.inr (Or.inr (Or.inl hT)), hi, hs⟩
    · exact ⟨Or.inr (Or.inr (Or.inr hD)), hi, hs⟩
  · rintro ⟨hm, hi, hs⟩
    refine ⟨?_, hi, hs⟩
    rcases hm with hC | hS | hT | hD
    · exact Or.inl (Or.inl hC)
    · exact Or.inl (Or.inr hS)
    · exact Or.inr (Or.inl hT)
    · exact Or.inr (Or.inr hD)

theorem safety_disposal_excludes_mixing_ban (f : HazardousWasteMixingFacts)
    (hs : f.safetyDisposed = .established) :
    incompatibleWasteMixingBan.expected f = .negated := by
  change ((f.mixingDuringCollection.or f.mixingDuringStorage).or
      (f.mixingDuringTransport.or f.mixingDuringDisposal)).and
      (f.incompatibleNatures.and f.safetyDisposed.not) = .negated
  rw [hs, FactStatus.not, fs_and_negated_right, fs_and_negated_right]

theorem compatible_waste_not_banned (f : HazardousWasteMixingFacts)
    (hi : f.incompatibleNatures = .negated) :
    incompatibleWasteMixingBan.expected f = .negated := by
  change ((f.mixingDuringCollection.or f.mixingDuringStorage).or
      (f.mixingDuringTransport.or f.mixingDuringDisposal)).and
      (f.incompatibleNatures.and f.safetyDisposed.not) = .negated
  rw [hi, fs_and_negated_left, fs_and_negated_right]

theorem incompatible_mixing_open (f : HazardousWasteMixingFacts)
    (hm : f.mixingDuringStorage = .established)
    (hi : f.incompatibleNatures = .established)
    (hs : f.safetyDisposed = .undetermined) :
    incompatibleWasteMixingBan.expected f = .undetermined := by
  change ((f.mixingDuringCollection.or f.mixingDuringStorage).or
      (f.mixingDuringTransport.or f.mixingDuringDisposal)).and
      (f.incompatibleNatures.and f.safetyDisposed.not) = .undetermined
  rw [hm, hi, hs]
  simp only [fs_or_established_right, fs_or_established_left,
    fs_and_established_left, fs_not_undetermined]

/-! ## 第 535 条第 2 款：贮存防护措施与禁止混入非危险废物贮存 -/

@[legal_source] def art535p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 535, "2"⟩
  quotation := "贮存危险废物应当采取符合国家生态环境保护标准的防护措施。禁止将危险废物混入非危险废物中贮存。"

@[legal_model] structure StorageProtectionFacts where
  /-- 贮存危险废物。 -/
  storingHazardousWaste : FactStatus
  /-- 已采取符合国家生态环境保护标准的防护措施。 -/
  protectiveMeasuresConforming : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def storageProtectionDuty :
    LegalModel (StorageProtectionFacts → FactStatus) :=
  ⟨{ source := art535p2
     methods := [.literal]
     conclusion := "贮存危险废物未采取符合国家生态环境保护标准的防护措施的，防护义务未履行。"
     scopeNote := "仅判断第 2 款第 1 句贮存防护措施义务；防护措施是否符合国家生态环境保护标准由外部核定，不判断具体技术方案或处罚。"
     assumptions := ["以贮存危险废物为义务触发事实；是否属于贮存及措施是否达标分别外部核定。"]
     externalFacts := ["是否贮存危险废物；是否采取符合国家生态环境保护标准的防护措施。"] },
   fun f => breachOf f.storingHazardousWaste [f.protectiveMeasuresConforming]⟩

theorem storage_protection_breach_iff (f : StorageProtectionFacts) :
    storageProtectionDuty.expected f = .established ↔
      f.storingHazardousWaste = .established ∧
        f.protectiveMeasuresConforming = .negated := by
  change breachOf f.storingHazardousWaste [f.protectiveMeasuresConforming] =
    .established ↔ _
  rw [breachOf_singleton_iff]

theorem storage_protection_compliant (f : StorageProtectionFacts)
    (hs : f.storingHazardousWaste = .established)
    (hp : f.protectiveMeasuresConforming = .established) :
    storageProtectionDuty.expected f = .negated := by
  change breachOf f.storingHazardousWaste [f.protectiveMeasuresConforming] = .negated
  rw [hs, hp]
  simp only [breachOf, fs_all_singleton, fs_not_established,
    fs_and_established_left]

theorem storage_protection_not_applicable (f : StorageProtectionFacts)
    (hs : f.storingHazardousWaste = .negated) :
    storageProtectionDuty.expected f = .negated := by
  change breachOf f.storingHazardousWaste [f.protectiveMeasuresConforming] = .negated
  rw [hs]
  simp only [breachOf, fs_and_negated_left]

theorem storage_protection_open (f : StorageProtectionFacts)
    (hs : f.storingHazardousWaste = .established)
    (hp : f.protectiveMeasuresConforming = .undetermined) :
    storageProtectionDuty.expected f = .undetermined := by
  change breachOf f.storingHazardousWaste [f.protectiveMeasuresConforming] =
    .undetermined
  rw [hs, hp]
  simp only [breachOf, fs_all_singleton, fs_not_undetermined,
    fs_and_established_left]

@[legal_model] structure NonHazardousMixingFacts where
  /-- 实施了将危险废物混入非危险废物的行为。 -/
  mixedHazardousIntoNonHazardous : FactStatus
  /-- 将混入后的物质予以贮存。 -/
  storedTheMixture : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def nonHazardousMixingBan :
    LegalModel (NonHazardousMixingFacts → FactStatus) :=
  ⟨{ source := art535p2
     methods := [.literal]
     conclusion := "将危险废物混入非危险废物中贮存的，触及第 2 款第 2 句禁令。"
     scopeNote := "仅判断第 2 款第 2 句禁止将危险废物混入非危险废物中贮存；本句无但书，不因危险废物性质相容而排除。是否属于危险废物依第 528 条外部核定，不判断处罚。"
     assumptions := ["混入行为与贮存混入后的物质作为两项并列事实；仅混入而未贮存不触发本句。"],
     externalFacts := ["是否将危险废物混入非危险废物；是否将混入后的物质予以贮存。"] },
   fun f => f.mixedHazardousIntoNonHazardous.and f.storedTheMixture⟩

theorem nonhazardous_mixing_ban_iff (f : NonHazardousMixingFacts) :
    nonHazardousMixingBan.expected f = .established ↔
      f.mixedHazardousIntoNonHazardous = .established ∧
        f.storedTheMixture = .established := by
  change f.mixedHazardousIntoNonHazardous.and f.storedTheMixture = .established ↔ _
  rw [FactStatus.and_eq_established_iff]

theorem nonhazardous_mixing_ban_not_stored (f : NonHazardousMixingFacts)
    (hs : f.storedTheMixture = .negated) :
    nonHazardousMixingBan.expected f = .negated := by
  change f.mixedHazardousIntoNonHazardous.and f.storedTheMixture = .negated
  rw [hs, fs_and_negated_right]

theorem nonhazardous_mixing_ban_no_mixing (f : NonHazardousMixingFacts)
    (hm : f.mixedHazardousIntoNonHazardous = .negated) :
    nonHazardousMixingBan.expected f = .negated := by
  change f.mixedHazardousIntoNonHazardous.and f.storedTheMixture = .negated
  rw [hm, fs_and_negated_left]

theorem nonhazardous_mixing_ban_open (f : NonHazardousMixingFacts)
    (hm : f.mixedHazardousIntoNonHazardous = .established)
    (hs : f.storedTheMixture = .undetermined) :
    nonHazardousMixingBan.expected f = .undetermined := by
  change f.mixedHazardousIntoNonHazardous.and f.storedTheMixture = .undetermined
  rw [hm, hs]
  simp only [fs_and_established_left]

/-! ## 第 536 条第 1 款：危险废物转移联单 -/

@[legal_source] def art536p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 536, "1"⟩
  quotation := "转移危险废物的，应当按照国家规定填写、运行危险废物电子或者纸质转移联单。"

@[legal_model] structure TransferManifestFacts where
  /-- 转移危险废物。 -/
  transfersHazardousWaste : FactStatus
  /-- 已按照国家规定填写、运行危险废物电子转移联单。 -/
  electronicManifestCompliant : FactStatus
  /-- 已按照国家规定填写、运行危险废物纸质转移联单。 -/
  paperManifestCompliant : FactStatus
  /-- 填写、运行方式符合国家规定。 -/
  conformsToNationalRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def transferManifestDuty :
    LegalModel (TransferManifestFacts → FactStatus) :=
  ⟨{ source := art536p1
     methods := [.literal]
     conclusion := "转移危险废物未按照国家规定填写、运行电子或者纸质转移联单的，联单义务未履行。"
     scopeNote := "仅判断第 1 款转移联单义务；电子与纸质联单为择一替代路径，任一合规路径成立且符合国家规定即不构成违反。转移批准程序见既有 `HazardousWaste` 专题第 536 条第 2 款模型。"
     assumptions := ["电子与纸质转移联单为择一路径；填写、运行须同时符合国家规定，联单具体格式与运行规范由外部核定。"]
     externalFacts := ["是否转移危险废物；是否按照国家规定填写、运行电子转移联单或者纸质转移联单。"] },
   fun f =>
     f.transfersHazardousWaste.and
       (f.conformsToNationalRules.and
         (f.electronicManifestCompliant.or f.paperManifestCompliant)).not⟩

theorem transfer_manifest_breach_iff (f : TransferManifestFacts) :
    transferManifestDuty.expected f = .established ↔
      f.transfersHazardousWaste = .established ∧
        (f.conformsToNationalRules = .negated ∨
          (f.electronicManifestCompliant = .negated ∧
            f.paperManifestCompliant = .negated)) := by
  change f.transfersHazardousWaste.and
    (f.conformsToNationalRules.and
      (f.electronicManifestCompliant.or f.paperManifestCompliant)).not =
      .established ↔ _
  rw [FactStatus.and_eq_established_iff, fs_not_and_eq_established_iff,
    fs_or_eq_negated_iff]

theorem transfer_manifest_electronic_compliant (f : TransferManifestFacts)
    (ht : f.transfersHazardousWaste = .established)
    (hc : f.conformsToNationalRules = .established)
    (he : f.electronicManifestCompliant = .established) :
    transferManifestDuty.expected f = .negated := by
  change f.transfersHazardousWaste.and
    (f.conformsToNationalRules.and
      (f.electronicManifestCompliant.or f.paperManifestCompliant)).not = .negated
  rw [ht, hc, he]
  simp only [fs_or_established_left,
    fs_and_established_left, fs_not_established, fs_and_negated_right]

theorem transfer_manifest_paper_compliant (f : TransferManifestFacts)
    (ht : f.transfersHazardousWaste = .established)
    (hc : f.conformsToNationalRules = .established)
    (hp : f.paperManifestCompliant = .established) :
    transferManifestDuty.expected f = .negated := by
  change f.transfersHazardousWaste.and
    (f.conformsToNationalRules.and
      (f.electronicManifestCompliant.or f.paperManifestCompliant)).not = .negated
  rw [ht, hc, hp]
  simp only [fs_or_established_right,
    fs_and_established_left, fs_not_established, fs_and_negated_right]

theorem transfer_manifest_not_applicable (f : TransferManifestFacts)
    (ht : f.transfersHazardousWaste = .negated) :
    transferManifestDuty.expected f = .negated := by
  change f.transfersHazardousWaste.and
    (f.conformsToNationalRules.and
      (f.electronicManifestCompliant.or f.paperManifestCompliant)).not = .negated
  rw [ht]
  simp only [fs_and_negated_left]

theorem transfer_manifest_open (f : TransferManifestFacts)
    (ht : f.transfersHazardousWaste = .established)
    (hc : f.conformsToNationalRules = .established)
    (he : f.electronicManifestCompliant = .negated)
    (hp : f.paperManifestCompliant = .undetermined) :
    transferManifestDuty.expected f = .undetermined := by
  change f.transfersHazardousWaste.and
    (f.conformsToNationalRules.and
      (f.electronicManifestCompliant.or f.paperManifestCompliant)).not =
      .undetermined
  rw [ht, hc, he, hp]
  simp only [fs_or_negated_left, fs_and_established_left,
    fs_not_undetermined]

/-! ## 第 539 条：意外事故防范措施、应急预案备案与监督检查 -/

@[legal_source] def art539 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 539, "1"⟩
  quotation := "产生、收集、贮存、运输、利用、处置危险废物的单位，应当依法制定意外事故的防范措施和应急预案，并报所在地生态环境主管部门和其他负有固体废物污染防治监督管理职责的部门备案；生态环境主管部门和其他负有固体废物污染防治监督管理职责的部门应当在各自职责范围内进行监督检查。"

@[legal_model] structure EmergencyPreparednessFacts where
  /-- 该单位属于产生、收集、贮存、运输、利用、处置危险废物的单位。 -/
  coveredUnit : FactStatus
  /-- 已制定意外事故的防范措施。 -/
  preventionMeasures : FactStatus
  /-- 已制定应急预案。 -/
  emergencyPlan : FactStatus
  /-- 防范措施和应急预案系依法制定。 -/
  formulatedAccordingToLaw : FactStatus
  /-- 已报所在地生态环境主管部门和其他负有固体废物污染防治监督管理职责的部门备案。 -/
  filedWithRequiredDepartments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure EmergencyPreparednessOutcome where
  planBreach : FactStatus
  filingBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def emergencyPreparednessDuty :
    LegalModel (EmergencyPreparednessFacts → EmergencyPreparednessOutcome) :=
  ⟨{ source := art539
     methods := [.literal]
     conclusion := "属于六类危险废物相关活动的单位，未依法制定意外事故防范措施和应急预案，或者未向所在地生态环境主管部门和其他负有固体废物污染防治监督管理职责的部门备案的，分别构成违反。"
     scopeNote := "仅判断第 539 条前段单位防范措施、应急预案制定与备案义务；后段主管部门监督检查职责由 `hazardousWasteSupervisionDuty` 单独建模。备案对象与“依法”要求由外部核定，不判断备案程序细节或处罚。"
     assumptions := ["将防范措施与应急预案、依法制定作为制定义务的并列要件；备案作为独立义务。六类活动任一属于该单位业务即适用。"]
     externalFacts := ["是否属于产生、收集、贮存、运输、利用、处置危险废物的单位；是否制定意外事故防范措施和应急预案；是否依法制定；是否报所在地生态环境主管部门和其他负有固体废物污染防治监督管理职责的部门备案。"] },
   fun f =>
     let trigger := f.coveredUnit
     ⟨breachOf trigger [f.preventionMeasures, f.emergencyPlan,
        f.formulatedAccordingToLaw],
      breachOf trigger [f.filedWithRequiredDepartments]⟩⟩

theorem emergency_plan_breach_iff (f : EmergencyPreparednessFacts) :
    (emergencyPreparednessDuty.expected f).planBreach = .established ↔
      f.coveredUnit = .established ∧
        (f.preventionMeasures = .negated ∨ f.emergencyPlan = .negated ∨
          f.formulatedAccordingToLaw = .negated) := by
  change breachOf f.coveredUnit
    [f.preventionMeasures, f.emergencyPlan, f.formulatedAccordingToLaw] =
      .established ↔ _
  rw [breachOf_triple_iff]

theorem emergency_filing_breach_iff (f : EmergencyPreparednessFacts) :
    (emergencyPreparednessDuty.expected f).filingBreach = .established ↔
      f.coveredUnit = .established ∧ f.filedWithRequiredDepartments = .negated := by
  change breachOf f.coveredUnit [f.filedWithRequiredDepartments] = .established ↔ _
  rw [breachOf_singleton_iff]

theorem emergency_preparedness_compliant (f : EmergencyPreparednessFacts)
    (hu : f.coveredUnit = .established)
    (hp : f.preventionMeasures = .established)
    (he : f.emergencyPlan = .established)
    (hl : f.formulatedAccordingToLaw = .established)
    (hf : f.filedWithRequiredDepartments = .established) :
    (emergencyPreparednessDuty.expected f).planBreach = .negated ∧
      (emergencyPreparednessDuty.expected f).filingBreach = .negated := by
  simp [emergencyPreparednessDuty, breachOf, hu, hp, he, hl, hf]

theorem emergency_preparedness_non_unit (f : EmergencyPreparednessFacts)
    (hu : f.coveredUnit = .negated) :
    (emergencyPreparednessDuty.expected f).planBreach = .negated ∧
      (emergencyPreparednessDuty.expected f).filingBreach = .negated := by
  change breachOf f.coveredUnit
      [f.preventionMeasures, f.emergencyPlan, f.formulatedAccordingToLaw] =
        .negated ∧
      breachOf f.coveredUnit [f.filedWithRequiredDepartments] = .negated
  constructor
  · rw [breachOf_negated_iff]
    exact Or.inl hu
  · rw [breachOf_negated_iff]
    exact Or.inl hu

theorem emergency_preparedness_open (f : EmergencyPreparednessFacts)
    (hu : f.coveredUnit = .established)
    (hp : f.preventionMeasures = .established)
    (he : f.emergencyPlan = .undetermined)
    (hl : f.formulatedAccordingToLaw = .established)
    (hf : f.filedWithRequiredDepartments = .established) :
    (emergencyPreparednessDuty.expected f).planBreach = .undetermined ∧
      (emergencyPreparednessDuty.expected f).filingBreach = .negated := by
  simp [emergencyPreparednessDuty, breachOf, hu, hp, he, hl, hf]

@[legal_model] structure AgencySupervisionFacts where
  /-- 该机关属于生态环境主管部门或者其他负有固体废物污染防治监督管理职责的部门。 -/
  agencyWithinScope : FactStatus
  /-- 监督检查事项属于该机关职责范围。 -/
  matterWithinJurisdiction : FactStatus
  /-- 该机关已实施监督检查。 -/
  inspectionConducted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def hazardousWasteSupervisionDuty :
    LegalModel (AgencySupervisionFacts → FactStatus) :=
  ⟨{ source := art539
     methods := [.literal, .systematic]
     conclusion := "生态环境主管部门或者其他负有固体废物污染防治监督管理职责的部门，在其职责范围内未对危险废物相关活动进行监督检查的，监督检查职责未履行。"
     scopeNote := "仅判断第 539 条后段主管部门在各自职责范围内的监督检查职责；不判断检查频次、检查程序、行政强制或处罚，不将其他机关或职责范围外事项纳入。"
     assumptions := ["机关身份与事项属于职责范围分别核定；机关不属法定范围或事项超出职责范围的，本款职责不触发。"]
     externalFacts := ["是否为生态环境主管部门或者其他负有固体废物污染防治监督管理职责的部门；监督检查事项是否属于其职责范围；是否实施监督检查。"] },
   fun f =>
     breachOf (f.agencyWithinScope.and f.matterWithinJurisdiction)
       [f.inspectionConducted]⟩

theorem supervision_breach_iff (f : AgencySupervisionFacts) :
    hazardousWasteSupervisionDuty.expected f = .established ↔
      f.agencyWithinScope = .established ∧
        f.matterWithinJurisdiction = .established ∧
        f.inspectionConducted = .negated := by
  change breachOf (f.agencyWithinScope.and f.matterWithinJurisdiction)
    [f.inspectionConducted] = .established ↔ _
  rw [breachOf_singleton_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨ha, hm⟩, hi⟩
    exact ⟨ha, hm, hi⟩
  · rintro ⟨ha, hm, hi⟩
    exact ⟨⟨ha, hm⟩, hi⟩

theorem supervision_compliant (f : AgencySupervisionFacts)
    (ha : f.agencyWithinScope = .established)
    (hm : f.matterWithinJurisdiction = .established)
    (hi : f.inspectionConducted = .established) :
    hazardousWasteSupervisionDuty.expected f = .negated := by
  change breachOf (f.agencyWithinScope.and f.matterWithinJurisdiction)
    [f.inspectionConducted] = .negated
  simp [breachOf, ha, hm, hi]

theorem supervision_out_of_scope (f : AgencySupervisionFacts)
    (ha : f.agencyWithinScope = .established)
    (hm : f.matterWithinJurisdiction = .negated) :
    hazardousWasteSupervisionDuty.expected f = .negated := by
  change breachOf (f.agencyWithinScope.and f.matterWithinJurisdiction)
    [f.inspectionConducted] = .negated
  simp [breachOf, ha, hm]

theorem supervision_open (f : AgencySupervisionFacts)
    (ha : f.agencyWithinScope = .established)
    (hm : f.matterWithinJurisdiction = .established)
    (hi : f.inspectionConducted = .undetermined) :
    hazardousWasteSupervisionDuty.expected f = .undetermined := by
  change breachOf (f.agencyWithinScope.and f.matterWithinJurisdiction)
    [f.inspectionConducted] = .undetermined
  simp [breachOf, ha, hm, hi]

/-! ## 第 540 条：事故或者突发性事件造成严重污染的应急义务 -/

@[legal_source] def art540 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 540, "1"⟩
  quotation := "因发生事故或者其他突发性事件，造成危险废物严重污染的单位，应当立即采取有效措施消除或者减轻污染危害，及时通报可能受到污染危害者，并向所在地生态环境主管部门和有关部门报告，接受调查处理。"

@[legal_model] structure HazardousPollutionResponseFacts where
  /-- 因发生事故或者其他突发性事件。 -/
  accidentOrSuddenEvent : FactStatus
  /-- 造成危险废物严重污染。 -/
  causedSeriousHazardousWastePollution : FactStatus
  /-- 立即采取有效措施消除或者减轻污染危害。 -/
  immediateEffectiveMeasures : FactStatus
  /-- 及时通报可能受到污染危害者。 -/
  timelyNotifiedPotentiallyHarmed : FactStatus
  /-- 向所在地生态环境主管部门和有关部门报告。 -/
  reportedAsRequired : FactStatus
  /-- 接受调查处理。 -/
  acceptedInvestigationAndHandling : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def hazardousPollutionTrigger
    (f : HazardousPollutionResponseFacts) : FactStatus :=
  f.accidentOrSuddenEvent.and f.causedSeriousHazardousWastePollution

@[legal_model] structure HazardousPollutionResponseOutcome where
  measuresBreach : FactStatus
  notificationBreach : FactStatus
  reportBreach : FactStatus
  investigationBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def hazardousPollutionResponseDuty :
    LegalModel (HazardousPollutionResponseFacts → HazardousPollutionResponseOutcome) :=
  ⟨{ source := art540
     methods := [.literal]
     conclusion := "因事故或者其他突发性事件造成危险废物严重污染的单位，未立即采取有效措施消除或者减轻污染危害、未及时通报可能受到污染危害者、未向所在地生态环境主管部门和有关部门报告、或者未接受调查处理的，分别构成相应义务未履行。"
     scopeNote := "仅判断第 540 条单位应急响应四项义务；不判断污染严重程度鉴定、事故责任归属、因果关系或处罚。立即、及时与有效措施均作为外部核定事实。"
     assumptions := ["四项义务均以因事故或者突发性事件造成严重污染为共同触发；各项义务分别核定，不互相替代。"]
     externalFacts := ["是否发生事故或者其他突发性事件；是否造成危险废物严重污染；是否立即采取有效措施消除或者减轻污染危害；是否及时通报可能受到污染危害者；是否向所在地生态环境主管部门和有关部门报告；是否接受调查处理。"] },
   fun f =>
     let trigger := hazardousPollutionTrigger f
     ⟨breachOf trigger [f.immediateEffectiveMeasures],
      breachOf trigger [f.timelyNotifiedPotentiallyHarmed],
      breachOf trigger [f.reportedAsRequired],
      breachOf trigger [f.acceptedInvestigationAndHandling]⟩⟩

theorem hazardous_pollution_trigger_iff (f : HazardousPollutionResponseFacts) :
    hazardousPollutionTrigger f = .established ↔
      f.accidentOrSuddenEvent = .established ∧
        f.causedSeriousHazardousWastePollution = .established := by
  change f.accidentOrSuddenEvent.and f.causedSeriousHazardousWastePollution =
    .established ↔ _
  rw [FactStatus.and_eq_established_iff]

theorem pollution_response_measures_breach_iff
    (f : HazardousPollutionResponseFacts) :
    (hazardousPollutionResponseDuty.expected f).measuresBreach = .established ↔
      hazardousPollutionTrigger f = .established ∧
        f.immediateEffectiveMeasures = .negated := by
  change breachOf (hazardousPollutionTrigger f) [f.immediateEffectiveMeasures] =
    .established ↔ _
  rw [breachOf_singleton_iff]

theorem pollution_response_notification_breach_iff
    (f : HazardousPollutionResponseFacts) :
    (hazardousPollutionResponseDuty.expected f).notificationBreach = .established ↔
      hazardousPollutionTrigger f = .established ∧
        f.timelyNotifiedPotentiallyHarmed = .negated := by
  change breachOf (hazardousPollutionTrigger f)
    [f.timelyNotifiedPotentiallyHarmed] = .established ↔ _
  rw [breachOf_singleton_iff]

theorem pollution_response_report_breach_iff
    (f : HazardousPollutionResponseFacts) :
    (hazardousPollutionResponseDuty.expected f).reportBreach = .established ↔
      hazardousPollutionTrigger f = .established ∧
        f.reportedAsRequired = .negated := by
  change breachOf (hazardousPollutionTrigger f) [f.reportedAsRequired] =
    .established ↔ _
  rw [breachOf_singleton_iff]

theorem pollution_response_investigation_breach_iff
    (f : HazardousPollutionResponseFacts) :
    (hazardousPollutionResponseDuty.expected f).investigationBreach = .established ↔
      hazardousPollutionTrigger f = .established ∧
        f.acceptedInvestigationAndHandling = .negated := by
  change breachOf (hazardousPollutionTrigger f)
    [f.acceptedInvestigationAndHandling] = .established ↔ _
  rw [breachOf_singleton_iff]

theorem pollution_response_compliant (f : HazardousPollutionResponseFacts)
    (ht : hazardousPollutionTrigger f = .established)
    (hm : f.immediateEffectiveMeasures = .established)
    (hn : f.timelyNotifiedPotentiallyHarmed = .established)
    (hr : f.reportedAsRequired = .established)
    (hi : f.acceptedInvestigationAndHandling = .established) :
    (hazardousPollutionResponseDuty.expected f).measuresBreach = .negated ∧
      (hazardousPollutionResponseDuty.expected f).notificationBreach = .negated ∧
      (hazardousPollutionResponseDuty.expected f).reportBreach = .negated ∧
      (hazardousPollutionResponseDuty.expected f).investigationBreach = .negated := by
  simp [hazardousPollutionResponseDuty, breachOf, ht, hm, hn, hr, hi]

theorem pollution_response_no_trigger (f : HazardousPollutionResponseFacts)
    (ht : hazardousPollutionTrigger f = .negated) :
    (hazardousPollutionResponseDuty.expected f).measuresBreach = .negated ∧
      (hazardousPollutionResponseDuty.expected f).notificationBreach = .negated ∧
      (hazardousPollutionResponseDuty.expected f).reportBreach = .negated ∧
      (hazardousPollutionResponseDuty.expected f).investigationBreach = .negated := by
  simp [hazardousPollutionResponseDuty, breachOf, ht]

theorem pollution_response_open (f : HazardousPollutionResponseFacts)
    (ht : hazardousPollutionTrigger f = .established)
    (hm : f.immediateEffectiveMeasures = .undetermined)
    (hn : f.timelyNotifiedPotentiallyHarmed = .established)
    (hr : f.reportedAsRequired = .undetermined)
    (hi : f.acceptedInvestigationAndHandling = .established) :
    (hazardousPollutionResponseDuty.expected f).measuresBreach = .undetermined ∧
      (hazardousPollutionResponseDuty.expected f).notificationBreach = .negated ∧
      (hazardousPollutionResponseDuty.expected f).reportBreach = .undetermined ∧
      (hazardousPollutionResponseDuty.expected f).investigationBreach = .negated := by
  simp [hazardousPollutionResponseDuty, breachOf, ht, hm, hn, hr, hi]

/-! ## 第 541 条：主管部门报告、政府应急措施与责令停止作业权限 -/

@[legal_source] def art541 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 541, "1"⟩
  quotation := "在发生或者有证据证明可能发生危险废物严重污染、威胁居民生命财产安全时，生态环境主管部门和其他负有固体废物污染防治监督管理职责的部门应当立即向本级人民政府和上一级人民政府有关部门报告，由人民政府采取防止或者减轻危害的有效措施。有关人民政府可以根据实际需要责令停止导致或者可能导致环境污染事故的作业。"

@[legal_model] structure HazardousEmergencyFacts where
  /-- 发生或者有证据证明可能发生危险废物严重污染。 -/
  seriousPollutionOrEvidencePossible : FactStatus
  /-- 威胁居民生命财产安全。 -/
  threatensResidentsLifeOrProperty : FactStatus
  /-- 该机关属于生态环境主管部门或者其他负有固体废物污染防治监督管理职责的部门。 -/
  agencyWithinScope : FactStatus
  /-- 已立即向本级人民政府报告。 -/
  reportedToSameLevelGovernment : FactStatus
  /-- 已立即向上一级人民政府有关部门报告。 -/
  reportedToHigherLevelDepartment : FactStatus
  /-- 有关人民政府作为应急措施主体。 -/
  responsibleGovernment : FactStatus
  /-- 已采取防止或者减轻危害的有效措施。 -/
  effectiveMeasuresTaken : FactStatus
  /-- 已责令停止相关作业。 -/
  stopOrderIssued : FactStatus
  /-- 被责令停止的作业导致或者可能导致环境污染事故。 -/
  operationCausesOrMayCauseAccident : FactStatus
  /-- 责令停止系根据实际需要。 -/
  actualNeed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def hazardousEmergencyCondition
    (f : HazardousEmergencyFacts) : FactStatus :=
  f.seriousPollutionOrEvidencePossible.and f.threatensResidentsLifeOrProperty

@[legal_model] structure EmergencyReportingOutcome where
  reportBreach : FactStatus
  governmentMeasuresBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def emergencyReportingDuty :
    LegalModel (HazardousEmergencyFacts → EmergencyReportingOutcome) :=
  ⟨{ source := art541
     methods := [.literal]
     conclusion := "发生或者有证据证明可能发生危险废物严重污染、威胁居民生命财产安全时，生态环境主管部门和其他负有固体废物污染防治监督管理职责的部门未立即向本级人民政府和上一级人民政府有关部门报告的，报告职责未履行；有关人民政府未采取防止或者减轻危害的有效措施的，政府应急措施职责未履行。"
     scopeNote := "仅判断第 541 条第 1 句主管部门报告职责与政府应急措施职责；第 2 句责令停止作业权限由 `stopOrderAuthority` 单独建模。本模型不将责令停止作业建成义务，不判断报告内部程序或问责。"
     assumptions := ["将“发生或者有证据证明可能发生危险废物严重污染”与“威胁居民生命财产安全”作为并列紧急要件，二者均需核定；机关身份与报告对象分别核定，向本级人民政府与上一级人民政府有关部门两项报告均需履行。"]
     externalFacts := ["是否发生或者有证据证明可能发生危险废物严重污染；是否威胁居民生命财产安全；机关是否属于法定范围；是否立即向本级人民政府和上一级人民政府有关部门报告；有关人民政府是否采取防止或者减轻危害的有效措施。"] },
   fun f =>
     let condition := hazardousEmergencyCondition f
     ⟨breachOf (condition.and f.agencyWithinScope)
        [f.reportedToSameLevelGovernment, f.reportedToHigherLevelDepartment],
      breachOf (condition.and f.responsibleGovernment)
        [f.effectiveMeasuresTaken]⟩⟩

@[legal_model] structure StopOrderAuthorityOutcome where
  authorizedToStop : FactStatus
  ultraViresStop : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def stopOrderAuthority :
    LegalModel (HazardousEmergencyFacts → StopOrderAuthorityOutcome) :=
  ⟨{ source := art541
     methods := [.literal, .systematic]
     conclusion := "有关人民政府根据实际需要，可以责令停止导致或者可能导致环境污染事故的作业。政府主体、作业导致或者可能导致环境污染事故、根据实际需要三项条件齐备时为有权责令停止；已发出责令停止命令而欠缺任一条件时，构成本条授权范围外的越权责令。"
     scopeNote := "仅核第 541 条第 2 句责令停止作业的公权力授权边界；属于“可以”裁量授权，不将未责令停止作业建模为义务违反，不判断责令程序、期限、救济或处罚。第 1 句紧急状态是否作为第 2 句共同语境待法学复核，本模型不将其增设为额外前提。"
     assumptions := ["以第 2 句自身文义确定授权要件；政府主体、作业风险、实际需要分别核定，任一被否定且已责令停止时构成越权；未核定保留未决。"],
     externalFacts := ["作出责令的是否为有关人民政府；被责令停止的作业是否导致或者可能导致环境污染事故；是否根据实际需要；是否已发出责令停止命令。"] },
   fun f =>
     let authority := FactStatus.all
       [f.responsibleGovernment, f.operationCausesOrMayCauseAccident,
        f.actualNeed]
     ⟨authority, breachOf f.stopOrderIssued
        [f.responsibleGovernment, f.operationCausesOrMayCauseAccident,
         f.actualNeed]⟩⟩

theorem emergency_condition_iff (f : HazardousEmergencyFacts) :
    hazardousEmergencyCondition f = .established ↔
      f.seriousPollutionOrEvidencePossible = .established ∧
        f.threatensResidentsLifeOrProperty = .established := by
  change f.seriousPollutionOrEvidencePossible.and
    f.threatensResidentsLifeOrProperty = .established ↔ _
  rw [FactStatus.and_eq_established_iff]

theorem emergency_report_breach_iff (f : HazardousEmergencyFacts) :
    (emergencyReportingDuty.expected f).reportBreach = .established ↔
      hazardousEmergencyCondition f = .established ∧
        f.agencyWithinScope = .established ∧
        (f.reportedToSameLevelGovernment = .negated ∨
          f.reportedToHigherLevelDepartment = .negated) := by
  change breachOf (hazardousEmergencyCondition f |>.and f.agencyWithinScope)
    [f.reportedToSameLevelGovernment, f.reportedToHigherLevelDepartment] =
      .established ↔ _
  rw [breachOf_pair_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨hc, ha⟩, hr⟩
    exact ⟨hc, ha, hr⟩
  · rintro ⟨hc, ha, hr⟩
    exact ⟨⟨hc, ha⟩, hr⟩

theorem government_measures_breach_iff (f : HazardousEmergencyFacts) :
    (emergencyReportingDuty.expected f).governmentMeasuresBreach = .established ↔
      hazardousEmergencyCondition f = .established ∧
        f.responsibleGovernment = .established ∧
        f.effectiveMeasuresTaken = .negated := by
  change breachOf (hazardousEmergencyCondition f |>.and f.responsibleGovernment)
    [f.effectiveMeasuresTaken] = .established ↔ _
  rw [breachOf_singleton_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨hc, hg⟩, hm⟩
    exact ⟨hc, hg, hm⟩
  · rintro ⟨hc, hg, hm⟩
    exact ⟨⟨hc, hg⟩, hm⟩

theorem emergency_reporting_compliant (f : HazardousEmergencyFacts)
    (hc : hazardousEmergencyCondition f = .established)
    (ha : f.agencyWithinScope = .established)
    (hs : f.reportedToSameLevelGovernment = .established)
    (hh : f.reportedToHigherLevelDepartment = .established)
    (hg : f.responsibleGovernment = .established)
    (hm : f.effectiveMeasuresTaken = .established) :
    (emergencyReportingDuty.expected f).reportBreach = .negated ∧
      (emergencyReportingDuty.expected f).governmentMeasuresBreach = .negated := by
  simp [emergencyReportingDuty, breachOf, hc, ha, hs, hh, hg, hm]

theorem stop_order_authorized_iff (f : HazardousEmergencyFacts) :
    (stopOrderAuthority.expected f).authorizedToStop = .established ↔
      f.responsibleGovernment = .established ∧
        f.operationCausesOrMayCauseAccident = .established ∧
        f.actualNeed = .established := by
  change FactStatus.all
    [f.responsibleGovernment, f.operationCausesOrMayCauseAccident,
      f.actualNeed] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  constructor
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩
  · rintro ⟨hg, ho, hn⟩ x hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact hg
    · exact ho
    · exact hn

theorem stop_order_ultra_vires_iff (f : HazardousEmergencyFacts) :
    (stopOrderAuthority.expected f).ultraViresStop = .established ↔
      f.stopOrderIssued = .established ∧
        (f.responsibleGovernment = .negated ∨
          f.operationCausesOrMayCauseAccident = .negated ∨
          f.actualNeed = .negated) := by
  change breachOf f.stopOrderIssued
    [f.responsibleGovernment, f.operationCausesOrMayCauseAccident,
      f.actualNeed] = .established ↔ _
  rw [breachOf_triple_iff]

theorem stop_order_lawful_when_authorized (f : HazardousEmergencyFacts)
    (hg : f.responsibleGovernment = .established)
    (ho : f.operationCausesOrMayCauseAccident = .established)
    (hn : f.actualNeed = .established)
    (hi : f.stopOrderIssued = .established) :
    (stopOrderAuthority.expected f).authorizedToStop = .established ∧
      (stopOrderAuthority.expected f).ultraViresStop = .negated := by
  simp [stopOrderAuthority, breachOf, hg, ho, hn, hi]

theorem stop_order_not_issued_not_ultra_vires (f : HazardousEmergencyFacts)
    (hi : f.stopOrderIssued = .negated) :
    (stopOrderAuthority.expected f).ultraViresStop = .negated := by
  change breachOf f.stopOrderIssued
    [f.responsibleGovernment, f.operationCausesOrMayCauseAccident,
      f.actualNeed] = .negated
  simp [breachOf, hi]

theorem stop_order_boundaries (f : HazardousEmergencyFacts)
    (hi : f.stopOrderIssued = .established)
    (hg : f.responsibleGovernment = .established)
    (hn : f.actualNeed = .established) :
    (f.operationCausesOrMayCauseAccident = .negated →
      (stopOrderAuthority.expected f).ultraViresStop = .established) ∧
    (f.operationCausesOrMayCauseAccident = .undetermined →
      (stopOrderAuthority.expected f).ultraViresStop = .undetermined) := by
  constructor
  · intro ho
    change breachOf f.stopOrderIssued
      [f.responsibleGovernment, f.operationCausesOrMayCauseAccident,
        f.actualNeed] = .established
    rw [breachOf_triple_iff]
    exact ⟨hi, Or.inr (Or.inl ho)⟩
  · intro ho
    change breachOf f.stopOrderIssued
      [f.responsibleGovernment, f.operationCausesOrMayCauseAccident,
        f.actualNeed] = .undetermined
    simp [breachOf, hi, hg, ho, hn]

/-! ## 第 542 条：重点集中处置设施、场所退役前污染防治与退役费用 -/

@[legal_source] def art542 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15",
    ArticleId.ordinary 542, "1"⟩
  quotation := "重点危险废物集中处置设施、场所退役前，运营单位应当按照国家规定对设施、场所采取污染防治措施。退役的费用应当预提，列入投资概算或者生产成本，专门用于重点危险废物集中处置设施、场所的退役。具体提取和管理办法，由国务院财政部门、价格主管部门会同国务院生态环境主管部门制定。"

@[legal_model] structure DecommissioningFacts where
  /-- 属于重点危险废物集中处置设施、场所。 -/
  keyCentralizedDisposalFacility : FactStatus
  /-- 该单位为重点危险废物集中处置设施、场所的运营单位。 -/
  operatingUnit : FactStatus
  /-- 处于退役前阶段。 -/
  preDecommissioningStage : FactStatus
  /-- 已按照国家规定对设施、场所采取污染防治措施。 -/
  pollutionPreventionMeasuresTaken : FactStatus
  /-- 所采取的污染防治措施符合国家规定。 -/
  measuresConformToNationalRules : FactStatus
  /-- 退役费用已预提。 -/
  costsPreAccrued : FactStatus
  /-- 退役费用已列入投资概算。 -/
  includedInInvestmentEstimate : FactStatus
  /-- 退役费用已列入生产成本。 -/
  includedInProductionCost : FactStatus
  /-- 退役费用专门用于该设施、场所退役。 -/
  earmarkedForDecommissioning : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def decommissioningSubject
    (f : DecommissioningFacts) : FactStatus :=
  FactStatus.all [f.keyCentralizedDisposalFacility, f.operatingUnit,
    f.preDecommissioningStage]

@[legal_model] structure DecommissioningOutcome where
  measuresBreach : FactStatus
  costsBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def decommissioningDuty :
    LegalModel (DecommissioningFacts → DecommissioningOutcome) :=
  ⟨{ source := art542
     methods := [.literal]
     conclusion := "重点危险废物集中处置设施、场所退役前，运营单位未按照国家规定采取污染防治措施的，措施义务未履行；退役费用未预提、未列入投资概算或者生产成本、或者未专用于该设施场所退役的，费用预提与专项使用义务未履行。"
     scopeNote := "仅判断第 542 条前两句运营单位污染防治措施义务与退役费用预提、列支和专项使用义务；第三句具体提取和管理办法制定权限未编码为私人义务。是否属于重点设施场所、退役前阶段及“国家规定”内容由外部核定；投资概算与生产成本为择一路径。"
     assumptions := ["两项义务以运营单位、属于重点集中处置设施场所且处于退役前阶段为共同前提，三项前提分别核定；退役费用列支以投资概算或者生产成本择一即可，但预提与专用于退役均需满足。"]
     externalFacts := ["是否属于重点危险废物集中处置设施、场所；是否为其运营单位；是否处于退役前阶段；是否按照国家规定采取污染防治措施；退役费用是否预提；是否列入投资概算或者生产成本；是否专门用于该设施、场所退役。"] },
   fun f =>
     let subject := decommissioningSubject f
     let costArrangement :=
       (f.costsPreAccrued.and
         (f.includedInInvestmentEstimate.or f.includedInProductionCost)).and
         f.earmarkedForDecommissioning
     ⟨breachOf subject [f.pollutionPreventionMeasuresTaken,
        f.measuresConformToNationalRules],
      subject.and costArrangement.not⟩⟩

theorem decommissioning_subject_iff (f : DecommissioningFacts) :
    decommissioningSubject f = .established ↔
      f.keyCentralizedDisposalFacility = .established ∧
        f.operatingUnit = .established ∧
        f.preDecommissioningStage = .established := by
  change FactStatus.all
    [f.keyCentralizedDisposalFacility, f.operatingUnit,
      f.preDecommissioningStage] = .established ↔ _
  rw [FactStatus.all_eq_established_iff]
  constructor
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩
  · rintro ⟨hk, ho, hp⟩ x hx
    simp at hx
    rcases hx with rfl | rfl | rfl
    · exact hk
    · exact ho
    · exact hp

theorem decommissioning_measures_breach_iff (f : DecommissioningFacts) :
    (decommissioningDuty.expected f).measuresBreach = .established ↔
      decommissioningSubject f = .established ∧
        (f.pollutionPreventionMeasuresTaken = .negated ∨
          f.measuresConformToNationalRules = .negated) := by
  change breachOf (decommissioningSubject f)
    [f.pollutionPreventionMeasuresTaken,
      f.measuresConformToNationalRules] = .established ↔ _
  rw [breachOf_pair_iff]

theorem decommissioning_costs_breach_iff (f : DecommissioningFacts) :
    (decommissioningDuty.expected f).costsBreach = .established ↔
      decommissioningSubject f = .established ∧
        (f.costsPreAccrued = .negated ∨
          (f.includedInInvestmentEstimate = .negated ∧
            f.includedInProductionCost = .negated) ∨
          f.earmarkedForDecommissioning = .negated) := by
  change (decommissioningSubject f).and
    (((f.costsPreAccrued.and
        (f.includedInInvestmentEstimate.or f.includedInProductionCost)).and
        f.earmarkedForDecommissioning)).not = .established ↔ _
  rw [FactStatus.and_eq_established_iff, fs_not_and_eq_established_iff,
    fs_and_eq_negated_iff, fs_or_eq_negated_iff]
  constructor
  · rintro ⟨hs, (hp | ⟨hi1, hi2⟩) | he⟩
    · exact ⟨hs, Or.inl hp⟩
    · exact ⟨hs, Or.inr (Or.inl ⟨hi1, hi2⟩)⟩
    · exact ⟨hs, Or.inr (Or.inr he)⟩
  · rintro ⟨hs, hp | ⟨hi1, hi2⟩ | he⟩
    · exact ⟨hs, Or.inl (Or.inl hp)⟩
    · exact ⟨hs, Or.inl (Or.inr ⟨hi1, hi2⟩)⟩
    · exact ⟨hs, Or.inr he⟩

theorem decommissioning_compliant (f : DecommissioningFacts)
    (hs : decommissioningSubject f = .established)
    (hm : f.pollutionPreventionMeasuresTaken = .established)
    (hc : f.measuresConformToNationalRules = .established)
    (hp : f.costsPreAccrued = .established)
    (hi : f.includedInInvestmentEstimate = .established ∨
      f.includedInProductionCost = .established)
    (he : f.earmarkedForDecommissioning = .established) :
    (decommissioningDuty.expected f).measuresBreach = .negated ∧
      (decommissioningDuty.expected f).costsBreach = .negated := by
  rcases hi with hi | hi
  · simp [decommissioningDuty, breachOf, hs, hm, hc, hp, hi, he]
  · simp [decommissioningDuty, breachOf, hs, hm, hc, hp, hi, he]

theorem decommissioning_not_applicable (f : DecommissioningFacts)
  (hs : decommissioningSubject f = .negated) :
    (decommissioningDuty.expected f).measuresBreach = .negated ∧
      (decommissioningDuty.expected f).costsBreach = .negated := by
  simp [decommissioningDuty, breachOf, hs]

theorem decommissioning_open (f : DecommissioningFacts)
    (hs : decommissioningSubject f = .established)
    (hm : f.pollutionPreventionMeasuresTaken = .established)
    (hc : f.measuresConformToNationalRules = .undetermined)
    (hp : f.costsPreAccrued = .undetermined)
    (hi : f.includedInInvestmentEstimate = .established)
    (he : f.earmarkedForDecommissioning = .established) :
    (decommissioningDuty.expected f).measuresBreach = .undetermined ∧
      (decommissioningDuty.expected f).costsBreach = .undetermined := by
  simp [decommissioningDuty, breachOf, hs, hm, hc, hp, hi, he]

theorem decommissioning_cost_route_edges (f : DecommissioningFacts)
    (hs : decommissioningSubject f = .established)
    (hp : f.costsPreAccrued = .established)
    (he : f.earmarkedForDecommissioning = .established) :
    (f.includedInInvestmentEstimate = .negated →
      f.includedInProductionCost = .established →
      (decommissioningDuty.expected f).costsBreach = .negated) ∧
    (f.includedInInvestmentEstimate = .negated →
      f.includedInProductionCost = .negated →
      (decommissioningDuty.expected f).costsBreach = .established) := by
  constructor
  · intro hi hc
    simp [decommissioningDuty, breachOf, hs, hp, hi, hc, he]
  · intro hi hc
    simp [decommissioningDuty, breachOf, hs, hp, hi, hc, he]

-- 对照双语映射的条款顺序，防止规则结果未变而法源定位错移。
example :
    [art531, art532p1, art532p2, art532p3, art533p1, art535p1, art535p2,
     art536p1, art539, art540, art541, art542].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(531, "1"), (532, "1"), (532, "2"), (532, "3"), (533, "1"),
     (535, "1"), (535, "2"), (536, "1"), (539, "1"), (540, "1"),
     (541, "1"), (542, "1")] := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.HazardousWasteSupp
