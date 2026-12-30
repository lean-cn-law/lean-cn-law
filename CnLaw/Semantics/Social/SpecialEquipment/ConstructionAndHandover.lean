import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 特种设备施工告知、资料移交与监督检验
《中华人民共和国特种设备安全法》第23至25条。2013-06-29 通过，2014-01-01 施行。2026-12-31 核对。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html
https://zjw.sh.gov.cn/cmsres/35/3522cd08e108431780041a9543d90a13/66f2f11fae651fe8d433494e6d5f2413.pdf

每次只查同一设备、同一过程。先核适用范围，再查同一行为的各项事实。
目录、技术规范和作业性质由外部核定。处罚及其他使用条件另核。
-/

namespace CnLaw.Semantics.Social.SpecialEquipment.ConstructionAndHandover
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive EquipmentRule where
  | notice
  | handover
  | filing
  | supervision
  | release
  deriving Repr, DecidableEq

@[legal_model] def noticeClause : LegalModel (List EquipmentRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2013-06-29"⟩ (ArticleId.ordinary 23) "1"
       "特种设备安装、改造、修理的施工单位应当在施工前将拟进行的特种设备安装、改造、修理情况书面告知直辖市或者设区的市级人民政府负责特种设备安全监督管理的部门。"
     methods := [.literal]
     conclusion := "施工单位须在开工前向法定层级的主管部门书面告知拟施工情况。"
     scopeNote := "安装、改造和修理分别适用。只核告知，不增设审批条件。" },
    [.notice]⟩

@[legal_model] def noticeMapping : LegalModel.EnumerationMapping noticeClause :=
  noticeClause.mapSingleExplicit
    "特种设备安装、改造、修理的施工单位应当在施工前将拟进行的特种设备安装、改造、修理情况书面告知直辖市或者设区的市级人民政府负责特种设备安全监督管理的部门" [.notice]

@[norm_projection] def noticeProjection :
    LegalModel.EnumerationProjection noticeClause :=
  noticeMapping.statement .procedure "特种设备安装、改造、修理的施工单位"
    (decode := noticeMapping.decodeExact
      "在施工前将拟进行的特种设备安装、改造、修理情况书面告知直辖市或者设区的市级人民政府负责特种设备安全监督管理的部门"
      "特种设备安装、改造、修理的施工单位应当在施工前将拟进行的特种设备安装、改造、修理情况书面告知直辖市或者设区的市级人民政府负责特种设备安全监督管理的部门")
    (proceduralTiming := some "施工前")
    (wrongActors := ["检验机构"])

@[legal_model] def handoverClause : LegalModel (List EquipmentRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2013-06-29"⟩ (ArticleId.ordinary 24) "1"
       "特种设备安装、改造、修理竣工后，安装、改造、修理的施工单位应当在验收后三十日内将相关技术资料和文件移交特种设备使用单位。"
     methods := [.literal]
     conclusion := "竣工后，施工单位应在验收后三十日内向使用单位移交相关技术资料和文件。"
     scopeNote := "竣工是适用前提。期间从验收后计算。" },
    [.handover]⟩

@[legal_model] def handoverMapping : LegalModel.EnumerationMapping handoverClause :=
  handoverClause.mapSingleExplicit
    "特种设备安装、改造、修理竣工后，安装、改造、修理的施工单位应当在验收后三十日内将相关技术资料和文件移交特种设备使用单位" [.handover]

@[norm_projection] def handoverProjection :
    LegalModel.EnumerationProjection handoverClause :=
  handoverMapping.statement .procedure "特种设备安装、改造、修理的施工单位"
    (decode := handoverMapping.decodeExact
      "在验收后三十日内将相关技术资料和文件移交特种设备使用单位"
      "特种设备安装、改造、修理竣工后，安装、改造、修理的施工单位应当在验收后三十日内将相关技术资料和文件移交特种设备使用单位")
    (prerequisites := ["特种设备安装、改造、修理竣工后"])
    (proceduralTiming := some "验收后三十日内")
    (quantityConstraint := some "三十日")
    (wrongActors := ["档案管理部门"])

@[legal_model] def filingClause : LegalModel (List EquipmentRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2013-06-29"⟩ (ArticleId.ordinary 24) "1"
       "特种设备使用单位应当将其存入该特种设备的安全技术档案。"
     methods := [.literal]
     conclusion := "使用单位须将所接资料和文件存入本设备安全技术档案。"
     scopeNote := "限前句所指资料和文件。这里不移用施工单位的期限。" },
    [.filing]⟩

@[legal_model] def filingMapping : LegalModel.EnumerationMapping filingClause :=
  filingClause.mapSingleExplicit
    "特种设备使用单位应当将其存入该特种设备的安全技术档案" [.filing]

@[norm_projection] def filingProjection :
    LegalModel.EnumerationProjection filingClause :=
  filingMapping.statement .duty "特种设备使用单位"
    (decode := filingMapping.decodeExact
      "将相关技术资料和文件存入该特种设备的安全技术档案"
      "特种设备使用单位应当将其存入该特种设备的安全技术档案")
    (wrongActors := ["特种设备安装、改造、修理的施工单位"])

@[legal_model] def supervisionClause : LegalModel (List EquipmentRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2013-06-29"⟩ (ArticleId.ordinary 25) "1"
       "锅炉、压力容器、压力管道元件等特种设备的制造过程和锅炉、压力容器、压力管道、电梯、起重机械、客运索道、大型游乐设施的安装、改造、重大修理过程，应当经特种设备检验机构按照安全技术规范的要求进行监督检验；"
     methods := [.literal]
     conclusion := "两类法定过程均须由特种设备检验机构依安全技术规范进行监督检验。"
     scopeNote := "逐一核查两类过程，制造对象保留等字的范围，施工过程区分重大修理与其他修理。" },
    [.supervision]⟩

@[legal_model] def supervisionMapping : LegalModel.EnumerationMapping supervisionClause :=
  supervisionClause.mapSingleExplicit
    "锅炉、压力容器、压力管道元件等特种设备的制造过程和锅炉、压力容器、压力管道、电梯、起重机械、客运索道、大型游乐设施的安装、改造、重大修理过程，应当经特种设备检验机构按照安全技术规范的要求进行监督检验；" [.supervision]

@[norm_projection] def supervisionProjection :
    LegalModel.EnumerationProjection supervisionClause :=
  supervisionMapping.statement .duty "特种设备生产单位"
    (decode := supervisionMapping.decodeExact
      "制造过程或安装、改造、重大修理过程应当经特种设备检验机构按照安全技术规范的要求进行监督检验"
      "锅炉、压力容器、压力管道元件等特种设备的制造过程和锅炉、压力容器、压力管道、电梯、起重机械、客运索道、大型游乐设施的安装、改造、重大修理过程，应当经特种设备检验机构按照安全技术规范的要求进行监督检验；")
    (prerequisites := ["锅炉、压力容器、压力管道元件等特种设备的制造过程", "锅炉、压力容器、压力管道、电梯、起重机械、客运索道、大型游乐设施的安装、改造、重大修理过程"])
    (wrongActors := ["特种设备使用单位"])

@[legal_model] def releaseClause : LegalModel (List EquipmentRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_022", "2013-06-29"⟩ (ArticleId.ordinary 25) "1"
       "未经监督检验或者监督检验不合格的，不得出厂或者交付使用。"
     methods := [.literal]
     conclusion := "所列过程未监督检验或监督检验不合格时，禁止出厂和交付使用。"
     scopeNote := "不得由某一要件不成立推出出厂许可。程序偏差是否构成未检或不合格须另核。" },
    [.release]⟩

@[legal_model] def releaseMapping : LegalModel.EnumerationMapping releaseClause :=
  releaseClause.mapSingleExplicit
    "未经监督检验或者监督检验不合格的，不得出厂或者交付使用" [.release]

@[norm_projection] def releaseProjection :
    LegalModel.EnumerationProjection releaseClause :=
  releaseMapping.statement .prohibition "特种设备生产单位"
    (decode := releaseMapping.decodeExact
      "不得出厂或者交付使用未经监督检验或者监督检验不合格的特种设备"
      "未经监督检验或者监督检验不合格的，不得出厂或者交付使用")
    (prerequisites := ["未经监督检验或者监督检验不合格"])
    (wrongActors := ["特种设备使用单位"])

example :
    [noticeClause.expected, handoverClause.expected, filingClause.expected,
     supervisionClause.expected, releaseClause.expected].flatten =
     [.notice, .handover, .filing, .supervision, .release] := rfl
/-! ## 第23条 同一次施工告知 -/

@[legal_model] structure Work where
  contractor : FactStatus
  installationOrAlteration : FactStatus
  repair : FactStatus
  deriving Repr, DecidableEq

@[legal_model] structure Notice where
  beforeStart : FactStatus
  written : FactStatus
  describesPlannedWork : FactStatus
  municipal : FactStatus
  cityWithDistricts : FactStatus
  competentDepartment : FactStatus
  deriving Repr, DecidableEq

/-- 查候选告知能否履行本条义务。一个不合要求的候选不能排除另有有效告知。 -/
@[legal_model] def validNotice : LegalModel (Work → Notice → FactStatus) :=
  ⟨{ source := noticeClause.reading.source
     methods := [.literal]
     conclusion := "本次施工单位告知符合施工前书面告知的主体、时间、内容与受领机关要求。"
     scopeNote := "同一接收机关须同时符合层级和职能要求。一般修理也属于修理。"
     externalFacts := ["施工单位身份及本次特种设备安装、改造或修理的性质。",
       "同一告知是否在施工前、采用书面形式并说明拟施工情况。",
       "同一机关是否属直辖市或设区的市级人民政府，是否负责相应特种设备安全监督管理。"] },
    fun w n => (w.contractor.and (w.installationOrAlteration.or w.repair)).and
      (((n.beforeStart.and n.written).and n.describesPlannedWork).and
        ((n.municipal.or n.cityWithDistricts).and n.competentDepartment))⟩

theorem valid_notice_iff (w : Work) (n : Notice) :
    validNotice.expected w n = .established ↔
      (w.contractor = .established ∧
        (w.installationOrAlteration = .established ∨ w.repair = .established)) ∧
      (((n.beforeStart = .established ∧ n.written = .established) ∧
        n.describesPlannedWork = .established) ∧
        ((n.municipal = .established ∨ n.cityWithDistricts = .established) ∧
          n.competentDepartment = .established)) := by
  simp only [validNotice, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem valid_notice_excluded (w : Work) (n : Notice) :
    validNotice.expected w n = .negated ↔
      (w.contractor = .negated ∨
        (w.installationOrAlteration = .negated ∧ w.repair = .negated)) ∨
      (((n.beforeStart = .negated ∨ n.written = .negated) ∨
        n.describesPlannedWork = .negated) ∨
        ((n.municipal = .negated ∧ n.cityWithDistricts = .negated) ∨
          n.competentDepartment = .negated)) := by
  simp only [validNotice, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem notice_recipient_and_form :
    let w : Work := ⟨.established, .negated, .established⟩
    let n : Notice := ⟨.established, .established, .established, .negated, .established, .established⟩
    validNotice.expected w n = .established ∧
    validNotice.expected w { n with municipal := .established, cityWithDistricts := .negated } =
      .established ∧
    validNotice.expected w { n with competentDepartment := .undetermined } = .undetermined ∧
    validNotice.expected w { n with written := .negated } = .negated ∧
    validNotice.expected w { n with beforeStart := .negated } = .negated := by decide

theorem notice_source :
    noticeClause.reading.source.provision =
      ⟨.registered "cn_06_022", "2013-06-29", ArticleId.ordinary 23, "1"⟩ := rfl

/-! ## 第24条 竣工后的移交和使用单位归档 -/

/-- 仅输入验收后一次实际移交的依法计入日数。同日先验收后移交可给零，先后不明另核。 -/
@[legal_model] def window : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := handoverClause.reading.source
     methods := [.literal]
     conclusion := "从验收后计算，计入日数在三十日以内，含第三十日。"
     scopeNote := "这里只比上界，验收与移交的先后另核。未查明计入日数时给未定。"
     externalFacts := ["相对于验收的计入日数，起算、顺延及实际先后依法在外部核定。"] },
    fun days => match days with
      | none => .undetermined
      | some count => .ofBool (decide (count ≤ 30))⟩

theorem window_iff (d : Option Nat) :
    window.expected d = .established ↔ ∃ n, d = some n ∧ n < 31 := by
  cases d with
  | none => simp [window]
  | some n =>
    by_cases h : n ≤ 30 <;> simp [window, h, FactStatus.ofBool] <;> omega

theorem window_excluded (d : Option Nat) :
    (window.expected d = .negated ↔ ∃ n, d = some n ∧ 31 ≤ n) ∧
    (window.expected d = .undetermined ↔ d = none) := by
  cases d with
  | none => simp [window]
  | some n =>
    by_cases h : n ≤ 30 <;> simp [window, h, FactStatus.ofBool] <;> omega

@[legal_model] structure Transfer where
  afterCompletion : FactStatus
  afterAcceptance : FactStatus
  toUser : FactStatus
  technicalMaterials : FactStatus
  documents : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def properTransfer : LegalModel (Work → Transfer → Option Nat → FactStatus) :=
  ⟨{ source := handoverClause.reading.source
     methods := [.literal]
     conclusion := "本次移交符合施工单位在竣工后向使用单位及时完整移交资料和文件的要求。"
     scopeNote := "核查已发生的候选移交。未能确认某次移交合格不能直接推出届期未移交。"
     externalFacts := ["施工单位及作业类型，移交是否在竣工后和验收后，从验收计入的日数。",
       "受领人是否为该设备使用单位，所移交的相关技术资料、文件是否各自齐备。"] },
    fun w t days => (w.contractor.and (w.installationOrAlteration.or w.repair)).and
      (((t.afterCompletion.and t.afterAcceptance).and (window.expected days)).and
        (t.toUser.and (t.technicalMaterials.and t.documents)))⟩

theorem proper_transfer_iff (w : Work) (t : Transfer) (d : Option Nat) :
    properTransfer.expected w t d = .established ↔
      (w.contractor = .established ∧
        (w.installationOrAlteration = .established ∨ w.repair = .established)) ∧
      (((t.afterCompletion = .established ∧ t.afterAcceptance = .established) ∧
        (∃ n, d = some n ∧ n < 31)) ∧ (t.toUser = .established ∧
          (t.technicalMaterials = .established ∧ t.documents = .established))) := by
  simp only [properTransfer, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, window_iff]

theorem proper_transfer_excluded (w : Work) (t : Transfer) (d : Option Nat) :
    properTransfer.expected w t d = .negated ↔
      (w.contractor = .negated ∨
        (w.installationOrAlteration = .negated ∧ w.repair = .negated)) ∨
      (((t.afterCompletion = .negated ∨ t.afterAcceptance = .negated) ∨
        (∃ n, d = some n ∧ 31 ≤ n)) ∨ (t.toUser = .negated ∨
          (t.technicalMaterials = .negated ∨ t.documents = .negated))) := by
  simp only [properTransfer, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, (window_excluded d).1]

@[legal_model] def filingGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := filingClause.reading.source
     methods := [.literal]
     conclusion := "使用单位已接收相应资料和文件，但未全部存进该设备的安全技术档案。"
     scopeNote := "只查已收到的这批材料是否归入正确档案。未接收时不推断一般建档义务。"
     externalFacts := ["使用单位身份、该批移交材料的接收事实，技术资料和文件分别存入本设备安全技术档案的事实。"] },
    fun user received materialsFiled documentsFiled =>
      (user.and received).and (materialsFiled.and documentsFiled).not⟩

theorem filing_gap_iff (u r m f : FactStatus) :
    filingGap.expected u r m f = .established ↔
      (u = .established ∧ r = .established) ∧ (m = .negated ∨ f = .negated) := by
  simp only [filingGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem filing_gap_excluded (u r m f : FactStatus) :
    filingGap.expected u r m f = .negated ↔
      (u = .negated ∨ r = .negated) ∨ (m = .established ∧ f = .established) := by
  simp only [filingGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem transfer_dates_and_filing :
    let w : Work := ⟨.established, .established, .negated⟩
    let t : Transfer := ⟨.established, .established, .established, .established, .established⟩
    properTransfer.expected w t (some 0) = .established ∧
    properTransfer.expected w t (some 29) = .established ∧
    properTransfer.expected w t (some 30) = .established ∧
    properTransfer.expected w t (some 31) = .negated ∧
    properTransfer.expected w t none = .undetermined ∧
    properTransfer.expected w { t with afterAcceptance := .negated } none = .negated ∧
    properTransfer.expected w { t with documents := .negated } (some 1) = .negated ∧
    filingGap.expected .established .established .negated .established = .established ∧
    filingGap.expected .established .established .established .undetermined = .undetermined := by
  decide

theorem handover_sources :
    [handoverClause.reading, filingClause.reading].map (·.source.provision) =
      List.replicate 2 ⟨.registered "cn_06_022", "2013-06-29", ArticleId.ordinary 24, "1"⟩ := rfl

/-! ## 第25条 过程范围、监督检验和出厂或交付使用禁令 -/

@[legal_model] structure Process where
  productionUnit : FactStatus
  manufacturing : FactStatus
  manufacturingClass : FactStatus
  listedForWork : FactStatus
  installationOrAlteration : FactStatus
  majorRepair : FactStatus
  deriving Repr, DecidableEq

/-- 制造端按含“等”的范围外核。施工端逐项对照第二组设备，不把压力管道元件与压力管道混用。 -/
@[legal_model] def needsInspection : LegalModel (Process → FactStatus) :=
  ⟨{ source := supervisionClause.reading.source
     methods := [.literal]
     conclusion := "所查生产单位的过程属于本条监督检验范围。"
     scopeNote := "制造与施工两条路径独立适用。普通修理单独不能满足重大修理条件。"
     externalFacts := ["生产单位身份，是否为制造过程，对象是否属于锅炉、压力容器、压力管道元件等制造范围。",
       "是否为锅炉、压力容器、压力管道、电梯、起重机械、客运索道或大型游乐设施。",
       "是否安装或改造、是否重大修理，以本次作业和适用技术规范核定。"] },
    fun p => p.productionUnit.and ((p.manufacturing.and p.manufacturingClass).or
      (p.listedForWork.and (p.installationOrAlteration.or p.majorRepair)))⟩

theorem needs_inspection_iff (p : Process) :
    needsInspection.expected p = .established ↔
      p.productionUnit = .established ∧
      ((p.manufacturing = .established ∧ p.manufacturingClass = .established) ∨
        (p.listedForWork = .established ∧
          (p.installationOrAlteration = .established ∨ p.majorRepair = .established))) := by
  simp only [needsInspection, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem needs_inspection_excluded (p : Process) :
    needsInspection.expected p = .negated ↔
      p.productionUnit = .negated ∨
      ((p.manufacturing = .negated ∨ p.manufacturingClass = .negated) ∧
        (p.listedForWork = .negated ∨
          (p.installationOrAlteration = .negated ∧ p.majorRepair = .negated))) := by
  simp only [needsInspection, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

@[legal_model] def inspectionGap :
    LegalModel (Process → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := supervisionClause.reading.source
     methods := [.literal]
     conclusion := "属于应检范围的过程缺少监督检验、相应检验机构或依安全技术规范检验的要件。"
     scopeNote := "同一过程的监督检验程序与检验结果分开。程序缺口本身不决定检验结果。"
     externalFacts := ["生产单位及过程归类，过程是否经过监督检验，是否由特种设备检验机构实施，是否按照安全技术规范要求实施。"] },
    fun p inspected institution compliant =>
      (needsInspection.expected p).and ((inspected.and institution).and compliant).not⟩

theorem inspection_gap_iff (p : Process) (i a c : FactStatus) :
    inspectionGap.expected p i a c = .established ↔
      needsInspection.expected p = .established ∧
        ((i = .negated ∨ a = .negated) ∨ c = .negated) := by
  simp only [inspectionGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem inspection_gap_excluded (p : Process) (i a c : FactStatus) :
    inspectionGap.expected p i a c = .negated ↔
      needsInspection.expected p = .negated ∨
        ((i = .established ∧ a = .established) ∧ c = .established) := by
  simp only [inspectionGap, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

@[legal_model] def prohibitedStep :
    LegalModel (Process → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := releaseClause.reading.source
     methods := [.literal]
     conclusion := "未检或监督检验不合格时，所查出厂或交付使用行为落入本条禁止范围。"
     scopeNote := "未检与不合格分别核实，不能仅凭未见检验证明认定。未落入本禁令不产生许可。"
     externalFacts := ["同一生产单位和过程是否应检，是否经过监督检验，监督检验不合格是否已证实。",
       "所查行为是否为出厂、是否为交付使用。"] },
    fun p inspected failed dispatch delivery =>
      (needsInspection.expected p).and ((inspected.not.or failed).and (dispatch.or delivery))⟩

theorem prohibited_step_iff (p : Process) (i f d u : FactStatus) :
    prohibitedStep.expected p i f d u = .established ↔
      needsInspection.expected p = .established ∧
      ((i = .negated ∨ f = .established) ∧ (d = .established ∨ u = .established)) := by
  simp only [prohibitedStep, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem prohibited_step_excluded (p : Process) (i f d u : FactStatus) :
    prohibitedStep.expected p i f d u = .negated ↔
      needsInspection.expected p = .negated ∨
      ((i = .established ∧ f = .negated) ∨ (d = .negated ∧ u = .negated)) := by
  simp only [prohibitedStep, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem repair_and_manufacture :
    let p : Process := ⟨.established, .negated, .undetermined, .established, .negated, .negated⟩
    needsInspection.expected p = .negated ∧
    needsInspection.expected { p with majorRepair := .undetermined } = .undetermined ∧
    needsInspection.expected { p with majorRepair := .established } = .established ∧
    needsInspection.expected { p with
      manufacturing := .established, manufacturingClass := .established, listedForWork := .negated } = .established := by decide

theorem procedure_and_result :
    let p : Process := ⟨.established, .negated, .negated, .established, .established, .negated⟩
    inspectionGap.expected p .established .established .negated = .established ∧
    prohibitedStep.expected p .established .undetermined .negated .established = .undetermined ∧
    prohibitedStep.expected p .established .established .negated .established = .established ∧
    prohibitedStep.expected p .negated .undetermined .established .negated = .established ∧
    prohibitedStep.expected p .undetermined .undetermined .established .negated = .undetermined ∧
    prohibitedStep.expected p .established .negated .established .negated = .negated := by decide

theorem inspection_sources :
    [supervisionClause.reading, releaseClause.reading].map (·.source.provision) =
      List.replicate 2 ⟨.registered "cn_06_022", "2013-06-29", ArticleId.ordinary 25, "1"⟩ := rfl

end CnLaw.Semantics.Social.SpecialEquipment.ConstructionAndHandover
