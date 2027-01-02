import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《水土保持法》第25–28、32条：生产建设项目水土保持方案、三同时验收、弃渣处置与补偿费

《中华人民共和国水土保持法》（2010-12-25 修订通过，2011-03-01 施行，全国骨架 `cn_07_009`，
镜像锚点 `lexifina/china-law@8cfb75cfc5`）第三章（第 25–28 条）与第四章（第 32 条）：

- 第 25 条第 1 款：特定区域内可能造成水土流失的生产建设项目应当编制水土保持方案并报批；
- 第 25 条第 3 款：方案经批准后地点、规模发生重大变化，或水土保持措施需重大变更的，应当报原审批机关批准；
- 第 26 条：依法应当编制方案但未编制或未经批准的，不得开工建设；
- 第 27 条：水土保持设施未经验收或者验收不合格的，不得投产使用；
- 第 28 条：排弃砂、石、土、矸石、尾矿、废渣等应当综合利用；不能综合利用确需废弃的，应当堆放在专门存放地；
- 第 32 条第 1、2 款：造成水土流失的应当进行治理；特定区域损坏水土保持设施、地貌植被且不能恢复原有水土保持功能的，应当缴纳水土保持补偿费。

本模块只核对上述条文明列的条件与法律义务之间的三值强克莱尼逻辑关系；
“容易发生水土流失的区域”“可能造成水土流失”“重大变化/重大变更”“不能恢复原有水土保持功能”等实体认定
由外部规范或行政机关依事实核定。
-/

namespace CnLaw.Semantics.Ecology.SoilAndWaterConservation.ProductionProjects

open CnLaw CnLaw.Organization CnLaw.Semantics.Shared.ActionVocabulary

/-! ## 一、第 25 条第 1 款：应当编制水土保持方案 -/

@[legal_model] structure ProjectScopeFacts where
  /-- 位于山区、丘陵区、风沙区或水土保持规划确定的容易发生水土流失的其他区域。 -/
  inErosionProneArea : FactStatus
  /-- 拟开办的生产建设项目可能造成水土流失。 -/
  mayCauseSoilWaterLoss : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def schemeRequired : LegalModel (ProjectScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 25 "1"
       "在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办可能造成水土流失的生产建设项目，生产建设单位应当编制水土保持方案，报县级以上人民政府水行政主管部门审批，并按照经批准的水土保持方案，采取水土流失预防和治理措施。"
     methods := [.literal]
     conclusion := "位于规定易发生水土流失区域且可能造成水土流失时，生产建设单位应当编制水土保持方案并报水行政主管部门审批。"
     scopeNote := "仅判断方案编制与报批义务是否触发；不判断无力编制时的委托义务或方案审批结果。"
     externalFacts := ["项目选址是否落入法定易发生水土流失区域；项目是否可能造成水土流失。"] },
   fun f => f.inErosionProneArea.and f.mayCauseSoilWaterLoss⟩

theorem schemeRequired_established_iff (f : ProjectScopeFacts) :
    schemeRequired.expected f = .established ↔
      f.inErosionProneArea = .established ∧ f.mayCauseSoilWaterLoss = .established := by
  simp [schemeRequired, FactStatus.and_eq_established_iff]

theorem schemeRequired_negated_iff (f : ProjectScopeFacts) :
    schemeRequired.expected f = .negated ↔
      f.inErosionProneArea = .negated ∨ f.mayCauseSoilWaterLoss = .negated := by
  simp [schemeRequired, FactStatus.and_eq_negated_iff]

/-! ## 二、第 26 条：未编制或未经批准不得开工建设 -/

@[legal_model] structure CommencementFacts where
  /-- 依法应当编制水土保持方案。 -/
  schemeRequired : FactStatus
  /-- 已编制水土保持方案。 -/
  schemePrepared : FactStatus
  /-- 水土保持方案已获水行政主管部门批准。 -/
  schemeApproved : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def commencementBar : LegalModel (CommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 26 "1"
       "依法应当编制水土保持方案的生产建设项目，生产建设单位未编制水土保持方案或者水土保持方案未经水行政主管部门批准的，生产建设项目不得开工建设。"
     methods := [.literal]
     conclusion := "依法应当编制方案，且未编制或未经水行政主管部门批准的，项目不得开工建设。"
     scopeNote := "仅核查第 26 条禁开工门槛；不替代立项、环评或施工许可等其他前置手续。"
     externalFacts := ["是否依法应当编制方案；是否已完成编制及获得水行政主管部门批准。"] },
   fun f => f.schemeRequired.and (f.schemePrepared.not.or f.schemeApproved.not)⟩

theorem commencementBar_established_iff (f : CommencementFacts) :
    commencementBar.expected f = .established ↔
      f.schemeRequired = .established ∧
      (f.schemePrepared = .negated ∨ f.schemeApproved = .negated) := by
  simp [commencementBar, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem commencementBar_negated_iff (f : CommencementFacts) :
    commencementBar.expected f = .negated ↔
      f.schemeRequired = .negated ∨
      (f.schemePrepared = .established ∧ f.schemeApproved = .established) := by
  simp [commencementBar, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-! ## 三、第 25 条第 3 款：重大变化与重大变更重新报批 -/

@[legal_model] structure MajorChangeFacts where
  /-- 水土保持方案已经批准。 -/
  schemeApproved : FactStatus
  /-- 生产建设项目的地点、规模发生重大变化。 -/
  locationOrScaleMajorChange : FactStatus
  /-- 水土保持方案实施过程中水土保持措施需要作出重大变更。 -/
  measuresMajorChange : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def majorChangeReapproval : LegalModel (MajorChangeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 25 "3"
       "水土保持方案经批准后，生产建设项目的地点、规模发生重大变化的，应当补充或者修改水土保持方案并报原审批机关批准。水土保持方案实施过程中，水土保持措施需要作出重大变更的，应当经原审批机关批准。"
     methods := [.literal]
     conclusion := "方案经批准后，地点规模发生重大变化或措施需重大变更的，均须报原审批机关批准。"
     scopeNote := "仅核查重新报批义务是否触发；“重大变化”“重大变更”标准由外部规章认定。"
     externalFacts := ["方案是否已获批；是否发生重大地点规模变化或措施重大变更。"] },
   fun f => f.schemeApproved.and (f.locationOrScaleMajorChange.or f.measuresMajorChange)⟩

theorem majorChangeReapproval_established_iff (f : MajorChangeFacts) :
    majorChangeReapproval.expected f = .established ↔
      f.schemeApproved = .established ∧
      (f.locationOrScaleMajorChange = .established ∨ f.measuresMajorChange = .established) := by
  simp [majorChangeReapproval, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem majorChangeReapproval_negated_iff (f : MajorChangeFacts) :
    majorChangeReapproval.expected f = .negated ↔
      f.schemeApproved = .negated ∨
      (f.locationOrScaleMajorChange = .negated ∧ f.measuresMajorChange = .negated) := by
  simp [majorChangeReapproval, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

/-! ## 四、第 27 条：未经验收或验收不合格不得投产使用 -/

@[legal_model] structure CommissioningFacts where
  /-- 依法应当编制水土保持方案。 -/
  schemeRequired : FactStatus
  /-- 水土保持设施已经验收。 -/
  facilitiesAccepted : FactStatus
  /-- 水土保持设施验收合格。 -/
  acceptancePassed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def commissioningBar : LegalModel (CommissioningFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 27 "1"
       "依法应当编制水土保持方案的生产建设项目中的水土保持设施，应当与主体工程同时设计、同时施工、同时投产使用；生产建设项目竣工验收，应当验收水土保持设施；水土保持设施未经验收或者验收不合格的，生产建设项目不得投产使用。"
     methods := [.literal]
     conclusion := "依法应当编制方案的项目，水土保持设施未经验收或验收不合格的，不得投产使用。"
     scopeNote := "仅核查禁止投产使用门槛；不评判具体验收程序或自主验收细则。"
     externalFacts := ["是否依法应当编制方案；水土保持设施是否已验收及是否合格。"] },
   fun f => f.schemeRequired.and (f.facilitiesAccepted.not.or f.acceptancePassed.not)⟩

theorem commissioningBar_established_iff (f : CommissioningFacts) :
    commissioningBar.expected f = .established ↔
      f.schemeRequired = .established ∧
      (f.facilitiesAccepted = .negated ∨ f.acceptancePassed = .negated) := by
  simp [commissioningBar, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem commissioningBar_negated_iff (f : CommissioningFacts) :
    commissioningBar.expected f = .negated ↔
      f.schemeRequired = .negated ∨
      (f.facilitiesAccepted = .established ∧ f.acceptancePassed = .established) := by
  simp [commissioningBar, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

/-! ## 五、第 28 条：排弃砂石土矸石尾矿废渣处置义务 -/

@[legal_model] structure WasteDisposalFacts where
  /-- 依法应当编制水土保持方案。 -/
  schemeRequired : FactStatus
  /-- 生产建设活动中排弃砂、石、土、矸石、尾矿、废渣等。 -/
  hasWasteDischarged : FactStatus
  /-- 不能综合利用。 -/
  cannotUtilize : FactStatus
  /-- 确需废弃。 -/
  mustDiscard : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(应当综合利用, 应当堆放在专门存放地并采取防危害措施)`。 -/
@[legal_model] def wasteDisposalDuties :
    LegalModel (WasteDisposalFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 28 "1"
       "依法应当编制水土保持方案的生产建设项目，其生产建设活动中排弃的砂、石、土、矸石、尾矿、废渣等应当综合利用；不能综合利用，确需废弃的，应当堆放在水土保持方案确定的专门存放地，并采取措施保证不产生新的危害。"
     methods := [.literal]
     conclusion := "排弃弃渣应当优先综合利用；仅在不能综合利用且确需废弃时，应当堆放在方案确定的专门存放地并采取防新危害措施。"
     scopeNote := "仅核查两项义务各自是否触发；不评判具体存放地选址或防危害技术指标。"
     externalFacts := ["是否依法应当编制方案；是否存在排弃物；能否综合利用及是否确需废弃。"] },
   fun f =>
     let base := f.schemeRequired.and f.hasWasteDischarged
     (base, base.and (f.cannotUtilize.and f.mustDiscard))⟩

theorem wasteDisposal_utilize_iff (f : WasteDisposalFacts) :
    ((wasteDisposalDuties.expected f).1 = .established ↔
      f.schemeRequired = .established ∧ f.hasWasteDischarged = .established) ∧
    ((wasteDisposalDuties.expected f).1 = .negated ↔
      f.schemeRequired = .negated ∨ f.hasWasteDischarged = .negated) := by
  simp [wasteDisposalDuties, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem wasteDisposal_designatedSite_iff (f : WasteDisposalFacts) :
    ((wasteDisposalDuties.expected f).2 = .established ↔
      f.schemeRequired = .established ∧ f.hasWasteDischarged = .established ∧
      f.cannotUtilize = .established ∧ f.mustDiscard = .established) ∧
    ((wasteDisposalDuties.expected f).2 = .negated ↔
      f.schemeRequired = .negated ∨ f.hasWasteDischarged = .negated ∨
      f.cannotUtilize = .negated ∨ f.mustDiscard = .negated) := by
  simp [wasteDisposalDuties, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, and_assoc, or_assoc]

/-- 分量分离见证：可综合利用时应当综合利用成立，但专门存放地弃置义务不触发。 -/
theorem wasteDisposal_components_separate :
    wasteDisposalDuties.expected ⟨.established, .established, .negated, .negated⟩ =
      (.established, .negated) := by
  decide

/-! ## 六、第 32 条第 1、2 款：治理义务与水土保持补偿费缴纳义务 -/

@[legal_model] structure RestorationAndFeeFacts where
  /-- 开办生产建设项目或从事其他生产建设活动造成水土流失。 -/
  causesSoilWaterLoss : FactStatus
  /-- 位于山区、丘陵区、风沙区或水土保持规划确定的容易发生水土流失的其他区域。 -/
  inErosionProneArea : FactStatus
  /-- 损坏水土保持设施、地貌植被。 -/
  damagesFacilitiesOrVegetation : FactStatus
  /-- 不能恢复原有水土保持功能。 -/
  cannotRestoreOriginalFunction : FactStatus
  deriving DecidableEq, Repr

/-- 返回 `(应当进行治理, 应当缴纳水土保持补偿费)`。 -/
@[legal_model] def restorationAndFeeDuties :
    LegalModel (RestorationAndFeeFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_009", "2010-12-25"⟩ 32 "1"
       "开办生产建设项目或者从事其他生产建设活动造成水土流失的，应当进行治理。"
     supporting := [
       ⟨.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 32 "2"
         "在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办生产建设项目或者从事其他生产建设活动，损坏水土保持设施、地貌植被，不能恢复原有水土保持功能的，应当缴纳水土保持补偿费，专项用于水土流失预防和治理。",
         .relatedProvision, "第 32 条第 2 款确立水土保持补偿费缴纳义务。"⟩]
     methods := [.literal]
     conclusion := "造成水土流失触发治理义务；在易发生区域损坏设施、地貌植被且不能恢复原有水土保持功能的，另行触发补偿费缴纳义务。"
     scopeNote := "仅核查两项义务是否触发；补偿费征收标准、免征情形与财务会计处理（第 3 款）不纳入本模块。"
     externalFacts := ["是否造成水土流失；是否位于易发生区域；是否损坏设施地貌植被且不能恢复原功能。"] },
   fun f =>
     (f.causesSoilWaterLoss,
      f.inErosionProneArea.and
        (f.damagesFacilitiesOrVegetation.and f.cannotRestoreOriginalFunction))⟩

theorem restorationAndFee_restore_iff (f : RestorationAndFeeFacts) :
    ((restorationAndFeeDuties.expected f).1 = .established ↔
      f.causesSoilWaterLoss = .established) ∧
    ((restorationAndFeeDuties.expected f).1 = .negated ↔
      f.causesSoilWaterLoss = .negated) := by
  simp [restorationAndFeeDuties]

theorem restorationAndFee_fee_iff (f : RestorationAndFeeFacts) :
    ((restorationAndFeeDuties.expected f).2 = .established ↔
      f.inErosionProneArea = .established ∧
      f.damagesFacilitiesOrVegetation = .established ∧
      f.cannotRestoreOriginalFunction = .established) ∧
    ((restorationAndFeeDuties.expected f).2 = .negated ↔
      f.inErosionProneArea = .negated ∨
      f.damagesFacilitiesOrVegetation = .negated ∨
      f.cannotRestoreOriginalFunction = .negated) := by
  simp [restorationAndFeeDuties, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-- 分量分离见证：造成水土流失但可恢复原功能时，治理义务成立而补偿费义务不成立；
无明确否定时若功能能否恢复待核，则补偿费义务待核而治理义务仍可独立确定。 -/
theorem restorationAndFee_mixed_witness :
    restorationAndFeeDuties.expected ⟨.established, .established, .established, .negated⟩ =
      (.established, .negated) ∧
    restorationAndFeeDuties.expected ⟨.established, .established, .established, .undetermined⟩ =
      (.established, .undetermined) := by
  decide

/-! ## 规范核验逐句对照投影（第 25–28、32 条全款覆盖） -/

/-- 第 25 条第 1 款前句：水土保持方案编制报批与措施义务。 -/
@[legal_model] def art25p1SchemeActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 25 "1"
    "生产建设单位应当编制水土保持方案，报县级以上人民政府水行政主管部门审批，并按照经批准的水土保持方案，采取水土流失预防和治理措施。").literalModel
    "特定区域可能造成水土流失的生产建设项目应当编制并报批水土保持方案并落实措施。" "三值判定逻辑见本模块 schemeRequired。" [.prepare, .submit, .takeMeasure]

@[legal_model] def art25p1SchemeTerms : LegalModel.EnumerationMapping art25p1SchemeActions :=
  art25p1SchemeActions.mapSingleExplicit "生产建设单位应当编制水土保持方案，报县级以上人民政府水行政主管部门审批，并按照经批准的水土保持方案，采取水土流失预防和治理措施。" [.prepare, .submit, .takeMeasure]

@[norm_projection] def art25p1SchemeProjection : LegalModel.EnumerationProjection art25p1SchemeActions :=
  art25p1SchemeTerms.statement .duty "生产建设单位"
    (decode := art25p1SchemeTerms.decodeExact "编制水土保持方案，报县级以上人民政府水行政主管部门审批，并按照经批准的水土保持方案，采取水土流失预防和治理措施"
      "生产建设单位应当编制水土保持方案，报县级以上人民政府水行政主管部门审批，并按照经批准的水土保持方案，采取水土流失预防和治理措施。")
    (prerequisites := ["在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办可能造成水土流失的生产建设项目"])

/-- 第 25 条第 1 款后句：无力编制时的委托义务。 -/
@[legal_model] def art25p1DelegateActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 25 "1"
    "没有能力编制水土保持方案的，应当委托具备相应技术条件的机构编制。").literalModel
    "没有能力编制水土保持方案的生产建设单位应当委托具备相应技术条件的机构编制。" "机构技术条件认定由外部规定。" [.assign]

@[legal_model] def art25p1DelegateTerms : LegalModel.EnumerationMapping art25p1DelegateActions :=
  art25p1DelegateActions.mapSingleExplicit "没有能力编制水土保持方案的，应当委托具备相应技术条件的机构编制。" [.assign]

@[norm_projection] def art25p1DelegateProjection : LegalModel.EnumerationProjection art25p1DelegateActions :=
  art25p1DelegateTerms.statement .duty "没有能力编制水土保持方案的生产建设单位"
    (decode := art25p1DelegateTerms.decodeExact "委托具备相应技术条件的机构编制水土保持方案"
      "没有能力编制水土保持方案的，应当委托具备相应技术条件的机构编制。")
    (prerequisites := ["没有能力编制水土保持方案"])

/-- 第 25 条第 2 款：水土保持方案法定内容。 -/
@[legal_model] def art25p2ContentsActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 25 "2"
    "水土保持方案应当包括水土流失预防和治理的范围、目标、措施和投资等内容。").literalModel
    "水土保持方案应当包括范围、目标、措施和投资等内容。" "具体技术内容由行业规范细化。" [.prepare]

@[legal_model] def art25p2ContentsTerms : LegalModel.EnumerationMapping art25p2ContentsActions :=
  art25p2ContentsActions.mapSingleExplicit "水土保持方案应当包括水土流失预防和治理的范围、目标、措施和投资等内容。" [.prepare]

@[norm_projection] def art25p2ContentsProjection : LegalModel.EnumerationProjection art25p2ContentsActions :=
  art25p2ContentsTerms.statement .composition "水土保持方案"
    (decode := art25p2ContentsTerms.decodeExact "应当包括水土流失预防和治理的范围、目标、措施和投资等内容"
      "水土保持方案应当包括水土流失预防和治理的范围、目标、措施和投资等内容。")

/-- 第 25 条第 3 款前句：地点规模重大变化重新报批。 -/
@[legal_model] def art25p3ScaleChangeActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 25 "3"
    "水土保持方案经批准后，生产建设项目的地点、规模发生重大变化的，应当补充或者修改水土保持方案并报原审批机关批准。").literalModel
    "方案经批准后地点或规模发生重大变化须补充修改方案并报原审批机关批准。" "三值判定逻辑见本模块 majorChangeReapproval。" [.supplement, .amend, .submit]

@[legal_model] def art25p3ScaleChangeTerms : LegalModel.EnumerationMapping art25p3ScaleChangeActions :=
  art25p3ScaleChangeActions.mapSingleExplicit "水土保持方案经批准后，生产建设项目的地点、规模发生重大变化的，应当补充或者修改水土保持方案并报原审批机关批准。" [.supplement, .amend, .submit]

@[norm_projection] def art25p3ScaleChangeProjection : LegalModel.EnumerationProjection art25p3ScaleChangeActions :=
  art25p3ScaleChangeTerms.statement .duty "生产建设单位"
    (decode := art25p3ScaleChangeTerms.decodeExact "补充或者修改水土保持方案并报原审批机关批准"
      "水土保持方案经批准后，生产建设项目的地点、规模发生重大变化的，应当补充或者修改水土保持方案并报原审批机关批准。")
    (prerequisites := ["水土保持方案经批准后，生产建设项目的地点、规模发生重大变化"])

/-- 第 25 条第 3 款后句：措施重大变更报批。 -/
@[legal_model] def art25p3MeasureChangeActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 25 "3"
    "水土保持方案实施过程中，水土保持措施需要作出重大变更的，应当经原审批机关批准。").literalModel
    "方案实施过程中水土保持措施重大变更须经原审批机关批准。" "三值判定逻辑见本模块 majorChangeReapproval。" [.change, .submit]

@[legal_model] def art25p3MeasureChangeTerms : LegalModel.EnumerationMapping art25p3MeasureChangeActions :=
  art25p3MeasureChangeActions.mapSingleExplicit "水土保持方案实施过程中，水土保持措施需要作出重大变更的，应当经原审批机关批准。" [.change, .submit]

@[norm_projection] def art25p3MeasureChangeProjection : LegalModel.EnumerationProjection art25p3MeasureChangeActions :=
  art25p3MeasureChangeTerms.statement .duty "生产建设单位"
    (decode := art25p3MeasureChangeTerms.decodeExact "水土保持措施需要作出重大变更的，应当经原审批机关批准"
      "水土保持方案实施过程中，水土保持措施需要作出重大变更的，应当经原审批机关批准。")
    (prerequisites := ["水土保持方案实施过程中，水土保持措施需要作出重大变更"])

/-- 第 25 条第 4 款：编制和审批办法制定权。 -/
@[legal_model] def art25p4RulemakingActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 25 "4"
    "生产建设项目水土保持方案的编制和审批办法，由国务院水行政主管部门制定。").literalModel
    "国务院水行政主管部门负责制定生产建设项目水土保持方案编制和审批办法。" "不代拟部门规章内容。" [.enact]

@[legal_model] def art25p4RulemakingTerms : LegalModel.EnumerationMapping art25p4RulemakingActions :=
  art25p4RulemakingActions.mapSingleExplicit "生产建设项目水土保持方案的编制和审批办法，由国务院水行政主管部门制定。" [.enact]

@[norm_projection] def art25p4RulemakingProjection : LegalModel.EnumerationProjection art25p4RulemakingActions :=
  art25p4RulemakingTerms.statement .authority "国务院水行政主管部门"
    (decode := art25p4RulemakingTerms.decodeExact "制定生产建设项目水土保持方案的编制和审批办法"
      "生产建设项目水土保持方案的编制和审批办法，由国务院水行政主管部门制定。")

/-- 第 26 条：未编未批不得开工建设。 -/
@[legal_model] def art26NoStartActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 26 "1"
    "生产建设项目不得开工建设。").literalModel
    "依法应当编制方案但未编制或未经批准的项目不得开工建设。" "三值判定逻辑见本模块 commencementBar。" [.constrain]

@[legal_model] def art26NoStartTerms : LegalModel.EnumerationMapping art26NoStartActions :=
  art26NoStartActions.mapSingleExplicit "生产建设项目不得开工建设。" [.constrain]

@[norm_projection] def art26NoStartProjection : LegalModel.EnumerationProjection art26NoStartActions :=
  art26NoStartTerms.statement .prohibition "生产建设单位"
    (decode := art26NoStartTerms.decodeExact "生产建设项目不得开工建设"
      "生产建设项目不得开工建设。")
    (prerequisites := ["依法应当编制水土保持方案的生产建设项目", "未编制水土保持方案或者水土保持方案未经水行政主管部门批准"])

/-- 第 27 条第 1 句：水土保持设施“三同时”。 -/
@[legal_model] def art27ThreeSimActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 27 "1"
    "水土保持设施，应当与主体工程同时设计、同时施工、同时投产使用").literalModel
    "依法应编方案项目的水土保持设施须与主体工程同时设计、同时施工、同时投产使用。" "验收不合格不得投产见同款后句。" [.implement]

@[legal_model] def art27ThreeSimTerms : LegalModel.EnumerationMapping art27ThreeSimActions :=
  art27ThreeSimActions.mapSingleExplicit "水土保持设施，应当与主体工程同时设计、同时施工、同时投产使用" [.implement]

@[norm_projection] def art27ThreeSimProjection : LegalModel.EnumerationProjection art27ThreeSimActions :=
  art27ThreeSimTerms.statement .duty "生产建设单位"
    (decode := art27ThreeSimTerms.decodeExact "水土保持设施应当与主体工程同时设计、同时施工、同时投产使用"
      "水土保持设施，应当与主体工程同时设计、同时施工、同时投产使用")
    (prerequisites := ["依法应当编制水土保持方案的生产建设项目"])

/-- 第 27 条第 2 句：竣工验收时应当验收水土保持设施。 -/
@[legal_model] def art27AcceptanceActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 27 "1"
    "生产建设项目竣工验收，应当验收水土保持设施").literalModel
    "生产建设项目竣工验收时应当同步验收水土保持设施。" "具体验收规程由外部规定。" [.examine]

@[legal_model] def art27AcceptanceTerms : LegalModel.EnumerationMapping art27AcceptanceActions :=
  art27AcceptanceActions.mapSingleExplicit "生产建设项目竣工验收，应当验收水土保持设施" [.examine]

@[norm_projection] def art27AcceptanceProjection : LegalModel.EnumerationProjection art27AcceptanceActions :=
  art27AcceptanceTerms.statement .duty "生产建设单位"
    (decode := art27AcceptanceTerms.decodeExact "生产建设项目竣工验收，应当验收水土保持设施"
      "生产建设项目竣工验收，应当验收水土保持设施")
    (prerequisites := ["依法应当编制水土保持方案的生产建设项目"])
    (proceduralTiming := some "竣工验收时")

/-- 第 27 条第 3 句：未验收或不合格不得投产使用。 -/
@[legal_model] def art27NoCommissionActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 27 "1"
    "水土保持设施未经验收或者验收不合格的，生产建设项目不得投产使用。").literalModel
    "水土保持设施未经验收或者验收不合格的不得投产使用。" "三值判定逻辑见本模块 commissioningBar。" [.constrain]

@[legal_model] def art27NoCommissionTerms : LegalModel.EnumerationMapping art27NoCommissionActions :=
  art27NoCommissionActions.mapSingleExplicit "水土保持设施未经验收或者验收不合格的，生产建设项目不得投产使用。" [.constrain]

@[norm_projection] def art27NoCommissionProjection : LegalModel.EnumerationProjection art27NoCommissionActions :=
  art27NoCommissionTerms.statement .prohibition "生产建设单位"
    (decode := art27NoCommissionTerms.decodeExact "生产建设项目不得投产使用"
      "水土保持设施未经验收或者验收不合格的，生产建设项目不得投产使用。")
    (prerequisites := ["水土保持设施未经验收或者验收不合格"])

/-- 第 28 条第 1 句：排弃物综合利用义务。 -/
@[legal_model] def art28UtilizeActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 28 "1"
    "其生产建设活动中排弃的砂、石、土、矸石、尾矿、废渣等应当综合利用").literalModel
    "依法应编方案项目排弃砂、石、土、矸石、尾矿、废渣等应当综合利用。" "三值双分量判定见本模块 wasteDisposalDuties。" [.takeMeasure]

@[legal_model] def art28UtilizeTerms : LegalModel.EnumerationMapping art28UtilizeActions :=
  art28UtilizeActions.mapSingleExplicit "其生产建设活动中排弃的砂、石、土、矸石、尾矿、废渣等应当综合利用" [.takeMeasure]

@[norm_projection] def art28UtilizeProjection : LegalModel.EnumerationProjection art28UtilizeActions :=
  art28UtilizeTerms.statement .duty "生产建设单位"
    (decode := art28UtilizeTerms.decodeExact "排弃的砂、石、土、矸石、尾矿、废渣等应当综合利用"
      "其生产建设活动中排弃的砂、石、土、矸石、尾矿、废渣等应当综合利用")
    (prerequisites := ["依法应当编制水土保持方案的生产建设项目", "生产建设活动中排弃砂、石、土、矸石、尾矿、废渣等"])

/-- 第 28 条第 2 句：专门存放地堆放及防新危害义务。 -/
@[legal_model] def art28DesignatedSiteActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 28 "1"
    "不能综合利用，确需废弃的，应当堆放在水土保持方案确定的专门存放地，并采取措施保证不产生新的危害。").literalModel
    "不能综合利用且确需废弃的排弃物应当堆放在专门存放地并采取防新危害措施。" "三值双分量判定见本模块 wasteDisposalDuties。" [.takeMeasure, .protect]

@[legal_model] def art28DesignatedSiteTerms : LegalModel.EnumerationMapping art28DesignatedSiteActions :=
  art28DesignatedSiteActions.mapSingleExplicit "不能综合利用，确需废弃的，应当堆放在水土保持方案确定的专门存放地，并采取措施保证不产生新的危害。" [.takeMeasure, .protect]

@[norm_projection] def art28DesignatedSiteProjection : LegalModel.EnumerationProjection art28DesignatedSiteActions :=
  art28DesignatedSiteTerms.statement .duty "生产建设单位"
    (decode := art28DesignatedSiteTerms.decodeExact "堆放在水土保持方案确定的专门存放地，并采取措施保证不产生新的危害"
      "不能综合利用，确需废弃的，应当堆放在水土保持方案确定的专门存放地，并采取措施保证不产生新的危害。")
    (prerequisites := ["不能综合利用，确需废弃"])

/-- 第 32 条第 1 款：造成水土流失的治理义务。 -/
@[legal_model] def art32p1RestoreActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 32 "1"
    "开办生产建设项目或者从事其他生产建设活动造成水土流失的，应当进行治理。").literalModel
    "造成水土流失的生产建设单位或个人应当进行治理。" "三值双分量判定见本模块 restorationAndFeeDuties。" [.takeMeasure]

@[legal_model] def art32p1RestoreTerms : LegalModel.EnumerationMapping art32p1RestoreActions :=
  art32p1RestoreActions.mapSingleExplicit "开办生产建设项目或者从事其他生产建设活动造成水土流失的，应当进行治理。" [.takeMeasure]

@[norm_projection] def art32p1RestoreProjection : LegalModel.EnumerationProjection art32p1RestoreActions :=
  art32p1RestoreTerms.statement .duty "开办生产建设项目或者从事其他生产建设活动的单位或个人"
    (decode := art32p1RestoreTerms.decodeExact "应当进行治理"
      "开办生产建设项目或者从事其他生产建设活动造成水土流失的，应当进行治理。")
    (prerequisites := ["开办生产建设项目或者从事其他生产建设活动造成水土流失"])

/-- 第 32 条第 2 款第 1 句：水土保持补偿费缴纳义务。 -/
@[legal_model] def art32p2FeeActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 32 "2"
    "应当缴纳水土保持补偿费，专项用于水土流失预防和治理。").literalModel
    "易发生区损坏设施地貌植被且不能恢复原有功能的应当缴纳水土保持补偿费。" "三值双分量判定见本模块 restorationAndFeeDuties。" [.comply]

@[legal_model] def art32p2FeeTerms : LegalModel.EnumerationMapping art32p2FeeActions :=
  art32p2FeeActions.mapSingleExplicit "应当缴纳水土保持补偿费，专项用于水土流失预防和治理。" [.comply]

@[norm_projection] def art32p2FeeProjection : LegalModel.EnumerationProjection art32p2FeeActions :=
  art32p2FeeTerms.statement .duty "开办生产建设项目或者从事其他生产建设活动的单位或个人"
    (decode := art32p2FeeTerms.decodeExact "应当缴纳水土保持补偿费，专项用于水土流失预防和治理"
      "应当缴纳水土保持补偿费，专项用于水土流失预防和治理。")
    (prerequisites := ["在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办生产建设项目或者从事其他生产建设活动", "损坏水土保持设施、地貌植被，不能恢复原有水土保持功能"])

/-- 第 32 条第 2 款第 2 句：专项预防和治理组织实施职权。 -/
@[legal_model] def art32p2AdminActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 32 "2"
    "专项水土流失预防和治理由水行政主管部门负责组织实施。").literalModel
    "水行政主管部门负责组织实施专项水土流失预防和治理。" "具体资金拨付程序另查。" [.organize, .implement]

@[legal_model] def art32p2AdminTerms : LegalModel.EnumerationMapping art32p2AdminActions :=
  art32p2AdminActions.mapSingleExplicit "专项水土流失预防和治理由水行政主管部门负责组织实施。" [.organize, .implement]

@[norm_projection] def art32p2AdminProjection : LegalModel.EnumerationProjection art32p2AdminActions :=
  art32p2AdminTerms.statement .authority "水行政主管部门"
    (decode := art32p2AdminTerms.decodeExact "负责组织实施专项水土流失预防和治理"
      "专项水土流失预防和治理由水行政主管部门负责组织实施。")

/-- 第 32 条第 2 款第 3 句：补偿费收取使用管理办法制定权。 -/
@[legal_model] def art32p2RulesActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 32 "2"
    "水土保持补偿费的收取使用管理办法由国务院财政部门、国务院价格主管部门会同国务院水行政主管部门制定。").literalModel
    "财政、价格会同水行政主管部门制定水土保持补偿费收取使用管理办法。" "具体征收标准由配套办法规定。" [.enact]

@[legal_model] def art32p2RulesTerms : LegalModel.EnumerationMapping art32p2RulesActions :=
  art32p2RulesActions.mapSingleExplicit "水土保持补偿费的收取使用管理办法由国务院财政部门、国务院价格主管部门会同国务院水行政主管部门制定。" [.enact]

@[norm_projection] def art32p2RulesProjection : LegalModel.EnumerationProjection art32p2RulesActions :=
  art32p2RulesTerms.statement .authority "国务院财政部门、国务院价格主管部门会同国务院水行政主管部门"
    (decode := art32p2RulesTerms.decodeExact "制定水土保持补偿费的收取使用管理办法"
      "水土保持补偿费的收取使用管理办法由国务院财政部门、国务院价格主管部门会同国务院水行政主管部门制定。")

/-- 第 32 条第 3 款：水土保持费用财务会计处理。 -/
@[legal_model] def art32p3AccountingActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 32 "3"
    "生产建设项目在建设过程中和生产过程中发生的水土保持费用，按照国家统一的财务会计制度处理。").literalModel
    "水土保持费用按照国家统一的财务会计制度处理。" "具体会计科目由外部会计制度规定。" [.comply]

@[legal_model] def art32p3AccountingTerms : LegalModel.EnumerationMapping art32p3AccountingActions :=
  art32p3AccountingActions.mapSingleExplicit "生产建设项目在建设过程中和生产过程中发生的水土保持费用，按照国家统一的财务会计制度处理。" [.comply]

@[norm_projection] def art32p3AccountingProjection : LegalModel.EnumerationProjection art32p3AccountingActions :=
  art32p3AccountingTerms.statement .other "生产建设项目"
    (decode := art32p3AccountingTerms.decodeExact "发生的水土保持费用，按照国家统一的财务会计制度处理"
      "生产建设项目在建设过程中和生产过程中发生的水土保持费用，按照国家统一的财务会计制度处理。")
    (prerequisites := ["在建设过程中和生产过程中发生水土保持费用"])

/-- 第 25 条第 1 款前提条件：易发生水土流失区域与可能造成流失。 -/
@[legal_model] def art25p1ScopeActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 25 "1"
    "在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办可能造成水土流失的生产建设项目").literalModel
    "第 25 条第 1 款适用区域与可能造成水土流失前提。" "三值判定见 schemeRequired。" [.constrain]

@[legal_model] def art25p1ScopeTerms : LegalModel.EnumerationMapping art25p1ScopeActions :=
  art25p1ScopeActions.mapSingleExplicit "在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办可能造成水土流失的生产建设项目" [.constrain]

/-- 第 26 条前提条件：应编方案但未编或未经批准。 -/
@[legal_model] def art26CondActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 26 "1"
    "依法应当编制水土保持方案的生产建设项目，生产建设单位未编制水土保持方案或者水土保持方案未经水行政主管部门批准的").literalModel
    "第 26 条禁止开工建设之法定前提。" "三值判定见 commencementBar。" [.constrain]

@[legal_model] def art26CondTerms : LegalModel.EnumerationMapping art26CondActions :=
  art26CondActions.mapSingleExplicit "依法应当编制水土保持方案的生产建设项目，生产建设单位未编制水土保持方案或者水土保持方案未经水行政主管部门批准的" [.constrain]

/-- 第 27 条首句主体修饰：依法应当编制水土保持方案的项目。 -/
@[legal_model] def art27CondActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 27 "1"
    "依法应当编制水土保持方案的生产建设项目中的").literalModel
    "第 27 条三同时适用项目范围前提。" "三值判定见 commissioningBar。" [.implement]

@[legal_model] def art27CondTerms : LegalModel.EnumerationMapping art27CondActions :=
  art27CondActions.mapSingleExplicit "依法应当编制水土保持方案的生产建设项目中的" [.implement]

/-- 第 28 条首句前提：依法应当编制水土保持方案的项目。 -/
@[legal_model] def art28CondActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 28 "1"
    "依法应当编制水土保持方案的生产建设项目").literalModel
    "第 28 条弃渣处置义务适用项目范围前提。" "三值双分量判定见 wasteDisposalDuties。" [.takeMeasure]

@[legal_model] def art28CondTerms : LegalModel.EnumerationMapping art28CondActions :=
  art28CondActions.mapSingleExplicit "依法应当编制水土保持方案的生产建设项目" [.takeMeasure]

/-- 第 32 条第 2 款前提条件：区域、损坏且不能恢复原功能。 -/
@[legal_model] def art32p2CondActions : LegalModel (List Action) :=
  (LawSource.SourceText.inEdition ⟨"cn_07_009", "2010-12-25"⟩ 32 "2"
    "在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办生产建设项目或者从事其他生产建设活动，损坏水土保持设施、地貌植被，不能恢复原有水土保持功能的").literalModel
    "第 32 条第 2 款水土保持补偿费缴纳前提。" "三值双分量判定见 restorationAndFeeDuties。" [.comply]

@[legal_model] def art32p2CondTerms : LegalModel.EnumerationMapping art32p2CondActions :=
  art32p2CondActions.mapSingleExplicit "在山区、丘陵区、风沙区以及水土保持规划确定的容易发生水土流失的其他区域开办生产建设项目或者从事其他生产建设活动，损坏水土保持设施、地貌植被，不能恢复原有水土保持功能的" [.comply]

end CnLaw.Semantics.Ecology.SoilAndWaterConservation.ProductionProjects
