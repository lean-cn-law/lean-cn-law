import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》土壤污染防治补充规则（第 441–460 条）

2026 年通过，2026-08-15 施行。法源锚点为固定语料
`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 的
`_verify_new/src/第0441条.md` 至 `第0460条.md`。

本模块补充既有 `SoilPollution` 专题（已覆盖第 397、439、452、461、463 条）未处理的
土壤污染防治分编第 441–460 条中可判定的义务、禁令、公权力配置与程序规则。为避免重复，
第 452 条整体不纳入本模块；第 444 条“国家建立健全农用地分类管理制度”及三类划分属框架性
制度安排，本模块将其分类结果作为第 445、448、449、450、451 条的外部事实输入，不单独
改写为私人义务；第 449 条第 2 款的鼓励与政策支持、第 453 条第 1 款的名录制度宣示、
第 456 条第 2 款末句的省级具体管理办法制定授权，亦未编码为个别强制义务。

所有事实以 `FactStatus` 三值表示；未核定事实不推定为成立，也不推定为违法或越权。
各模型仅判断本条直接触发的义务、禁令、违反状态或公权力授权边界，不判断行政管辖、
裁量处罚、其他法律责任或行政许可效力；条文中的标准、名录、期限、主体资格与行为事实
均由外部证据核定，本模块不自行设定数值阈值或期限。第 448 条第 2 款第（四）项与
第 449 条第 1 款第（四）项“其他风险管控措施”存在“独立必选内容”与“开放式兜底”两种
文义读法，本模块并列呈现，不擅自择一，待法学复核。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.SoilPollutionSupp
open CnLaw CnLaw.Organization

/-! ## 三值逻辑辅助恒等式（非法律判断） -/

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by cases a <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_and_negated_right (a : FactStatus) :
    a.and .negated = .negated := by cases a <;> rfl

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_and_negated_left (b : FactStatus) :
    FactStatus.and .negated b = .negated := by cases b <;> rfl

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_established_right (a : FactStatus) :
    a.or .established = .established := by cases a <;> rfl

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_established_left (b : FactStatus) :
    FactStatus.or .established b = .established := by cases b <;> rfl

@[legal_auxiliary "三值逻辑恒等式，供各条定理化简复用"]
private theorem fs_or_negated_iff (a b : FactStatus) :
    a.or b = .negated ↔ a = .negated ∧ b = .negated :=
  FactStatus.or_eq_negated_iff a b

@[legal_auxiliary "三值合取成立条件的展开与重排"]
private theorem fs_and3_established_iff (a b c : FactStatus) :
    ((a.and b).and c) = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩; exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩; exact ⟨⟨ha, hb⟩, hc⟩

@[legal_auxiliary "三值合取成立条件的展开与重排"]
private theorem fs_and4_established_iff (a b c d : FactStatus) :
    (((a.and b).and c).and d) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
        d = .established := by
  rw [FactStatus.and_eq_established_iff, fs_and3_established_iff]
  constructor
  · rintro ⟨⟨ha, hb, hc⟩, hd⟩; exact ⟨ha, hb, hc, hd⟩
  · rintro ⟨ha, hb, hc, hd⟩; exact ⟨⟨ha, hb, hc⟩, hd⟩

@[legal_auxiliary "三值合取成立条件的展开与重排"]
private theorem fs_and5_established_iff (a b c d e : FactStatus) :
    ((((a.and b).and c).and d).and e) = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
        d = .established ∧ e = .established := by
  rw [FactStatus.and_eq_established_iff, fs_and4_established_iff]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd⟩, he⟩; exact ⟨ha, hb, hc, hd, he⟩
  · rintro ⟨ha, hb, hc, hd, he⟩; exact ⟨⟨ha, hb, hc, hd⟩, he⟩

@[legal_auxiliary "三值合取否定条件的展开与重排"]
private theorem fs_not_and2_established_iff (a b : FactStatus) :
    (a.and b).not = .established ↔ a = .negated ∨ b = .negated := by
  rw [fs_not_eq_established_iff, fs_and_eq_negated_iff]

@[legal_auxiliary "三值合取否定条件的展开与重排"]
private theorem fs_not_and3_established_iff (a b c : FactStatus) :
    ((a.and b).and c).not = .established ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  rw [fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_and_eq_negated_iff, or_assoc]

@[legal_auxiliary "三值合取否定条件的展开与重排"]
private theorem fs_not_and4_established_iff (a b c d : FactStatus) :
    (((a.and b).and c).and d).not = .established ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  rw [fs_not_eq_established_iff, fs_and_eq_negated_iff, fs_and_eq_negated_iff,
      fs_and_eq_negated_iff, or_assoc, or_assoc]

@[legal_auxiliary "三值合取等于否定状态的展开"]
private theorem fs_and3_eq_negated_iff (a b c : FactStatus) :
    ((a.and b).and c) = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  rw [fs_and_eq_negated_iff, fs_and_eq_negated_iff, or_assoc]

@[legal_auxiliary "三值合取等于否定状态的展开"]
private theorem fs_and4_eq_negated_iff (a b c d : FactStatus) :
    (((a.and b).and c).and d) = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  rw [fs_and_eq_negated_iff, fs_and3_eq_negated_iff, or_assoc, or_assoc]

@[legal_auxiliary "三值析取否定条件的展开与重排"]
private theorem fs_not_or2_established_iff (a b : FactStatus) :
    (a.or b).not = .established ↔ a = .negated ∧ b = .negated := by
  rw [fs_not_eq_established_iff, fs_or_negated_iff]

/-! ## 第 441 条：土壤污染责任人变更后的承继主体 -/

@[legal_source] def art441 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 441, "1"⟩
  quotation := "土壤污染责任人变更的，由变更后承继其债权、债务的单位和个人履行相关土壤污染风险管控和修复义务并承担相关费用。"

@[legal_model] structure Art441SuccessorCase where
  /-- 土壤污染责任人是否发生变更。 -/
  responsiblePersonChanged : FactStatus
  /-- 变更后的单位和个人是否承继原责任人的债权、债务。 -/
  inheritsClaimsAndDebts : FactStatus
  /-- 是否存在相关土壤污染风险管控、修复义务。 -/
  relevantObligationRequired : FactStatus
  /-- 是否已履行相关风险管控、修复义务。 -/
  obligationsPerformed : FactStatus
  /-- 是否发生相关费用。 -/
  relatedCostsIncurred : FactStatus
  /-- 是否已承担并支付相关费用。 -/
  costsPaid : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art441SuccessorSubject (c : Art441SuccessorCase) : FactStatus :=
  c.responsiblePersonChanged.and c.inheritsClaimsAndDebts

@[legal_model] def art441ObligationBreach (c : Art441SuccessorCase) : FactStatus :=
  ((art441SuccessorSubject c).and c.relevantObligationRequired).and
    c.obligationsPerformed.not

@[legal_model] def art441CostBreach (c : Art441SuccessorCase) : FactStatus :=
  ((art441SuccessorSubject c).and c.relatedCostsIncurred).and c.costsPaid.not

@[legal_model] structure Art441Outcome where
  successorSubject : FactStatus
  obligationBreach : FactStatus
  costBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art441Model :
    LegalModel (Art441SuccessorCase → Art441Outcome) :=
  ⟨{ source := art441
     methods := [.literal, .systematic]
     conclusion := "土壤污染责任人变更且变更后单位和个人承继其债权、债务的，该单位和个人成为相关风险管控、修复义务及费用的承继主体；未履行相关义务或未承担相关费用的，分别构成违反。"
     scopeNote := "仅判断责任人变更后的承继主体、风险管控修复义务违反与费用承担违反；不判断变更本身是否有效、债权债务承继范围、费用数额、追偿关系或原责任人的其他责任。"
     assumptions := ["以“变更后承继其债权、债务”作为承继主体要件；变更而未承继债权债务的，不依本条认定为承继主体。"]
     externalFacts := ["土壤污染责任人是否发生变更、变更后单位和个人是否承继其债权、债务、是否存在相关风险管控修复义务、义务是否履行、是否发生相关费用、费用是否承担。"] },
   fun c => ⟨art441SuccessorSubject c, art441ObligationBreach c, art441CostBreach c⟩⟩

theorem art441_successor_subject_iff (c : Art441SuccessorCase) :
    (art441Model.expected c).successorSubject = .established ↔
      c.responsiblePersonChanged = .established ∧
        c.inheritsClaimsAndDebts = .established := by
  change art441SuccessorSubject c = .established ↔ _
  unfold art441SuccessorSubject
  rw [FactStatus.and_eq_established_iff]

theorem art441_obligation_breach_iff (c : Art441SuccessorCase) :
    (art441Model.expected c).obligationBreach = .established ↔
      c.responsiblePersonChanged = .established ∧
        c.inheritsClaimsAndDebts = .established ∧
        c.relevantObligationRequired = .established ∧
        c.obligationsPerformed = .negated := by
  change art441ObligationBreach c = .established ↔ _
  unfold art441ObligationBreach art441SuccessorSubject
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art441_cost_breach_iff (c : Art441SuccessorCase) :
    (art441Model.expected c).costBreach = .established ↔
      c.responsiblePersonChanged = .established ∧
        c.inheritsClaimsAndDebts = .established ∧
        c.relatedCostsIncurred = .established ∧
        c.costsPaid = .negated := by
  change art441CostBreach c = .established ↔ _
  unfold art441CostBreach art441SuccessorSubject
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 承继关系未核定时，承继主体、义务违反与费用违反均保持未定。 -/
theorem art441_unknown_inheritance (c : Art441SuccessorCase)
    (hchanged : c.responsiblePersonChanged = .established)
    (hinherit : c.inheritsClaimsAndDebts = .undetermined)
    (hrequired : c.relevantObligationRequired = .established)
    (hperformed : c.obligationsPerformed = .negated)
    (hcost : c.relatedCostsIncurred = .established)
    (hpaid : c.costsPaid = .negated) :
    (art441Model.expected c).successorSubject = .undetermined ∧
      (art441Model.expected c).obligationBreach = .undetermined ∧
        (art441Model.expected c).costBreach = .undetermined := by
  change art441SuccessorSubject c = .undetermined ∧
    art441ObligationBreach c = .undetermined ∧
    art441CostBreach c = .undetermined
  simp only [art441SuccessorSubject, art441ObligationBreach, art441CostBreach,
    hchanged, hinherit, hrequired, hperformed, hcost, hpaid]
  decide

/-! ## 第 442 条：责任人不明确或者存在争议时的认定权限与认定办法制定权限 -/

@[legal_source] def art442 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 442, "1"⟩
  quotation := "土壤污染责任人不明确或者存在争议的，农用地由地方人民政府农业农村主管部门、林业草原主管部门会同生态环境主管部门、自然资源主管部门认定，建设用地由地方人民政府生态环境主管部门会同自然资源主管部门认定。认定办法由国务院生态环境主管部门会同有关部门制定。"

@[legal_model] structure Art442DeterminationCase where
  responsiblePersonUnclear : FactStatus
  responsiblePersonDisputed : FactStatus
  agriculturalLand : FactStatus
  constructionLand : FactStatus
  determinationMade : FactStatus
  localAgriOrForestryLeadDept : FactStatus
  localEcologyDept : FactStatus
  localNaturalResourcesDept : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art442Trigger (c : Art442DeterminationCase) : FactStatus :=
  c.responsiblePersonUnclear.or c.responsiblePersonDisputed

@[legal_model] def art442AgriAuthorized (c : Art442DeterminationCase) : FactStatus :=
  ((((art442Trigger c).and c.agriculturalLand).and
      c.localAgriOrForestryLeadDept).and c.localEcologyDept).and
    c.localNaturalResourcesDept

@[legal_model] def art442ConstructionAuthorized
    (c : Art442DeterminationCase) : FactStatus :=
  (((art442Trigger c).and c.constructionLand).and c.localEcologyDept).and
    c.localNaturalResourcesDept

@[legal_model] def art442AgriUltraVires (c : Art442DeterminationCase) : FactStatus :=
  (c.determinationMade.and c.agriculturalLand).and
    (art442AgriAuthorized c).not

@[legal_model] def art442ConstructionUltraVires
    (c : Art442DeterminationCase) : FactStatus :=
  (c.determinationMade.and c.constructionLand).and
    (art442ConstructionAuthorized c).not

@[legal_model] structure Art442DeterminationOutcome where
  trigger : FactStatus
  agriAuthorized : FactStatus
  constructionAuthorized : FactStatus
  agriUltraVires : FactStatus
  constructionUltraVires : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art442Determination :
    LegalModel (Art442DeterminationCase → Art442DeterminationOutcome) :=
  ⟨{ source := art442
     methods := [.literal, .systematic]
     conclusion := "土壤污染责任人不明确或者存在争议时，农用地由地方人民政府农业农村、林业草原主管部门会同生态环境、自然资源主管部门认定，建设用地由地方人民政府生态环境、自然资源主管部门认定；已作出认定而不具备该款授权配置的，超出本款授权范围。"
     scopeNote := "仅核对第 1 句公权力认定权限的触发与主体配置：农用地须由农业农村或者林业草原主管部门在各自职责范围内牵头并会同生态环境、自然资源主管部门，建设用地须由生态环境主管部门会同自然资源主管部门。不判断认定程序、举证责任、认定结论实体正确性或救济；农用地内部由农业农村或林业草原部门牵头以及二者是否须共同署名，由外部事实与职责范围核定。第 1 款末句认定办法制定权限另由 art442Measures 判断。"
     assumptions := ["“不明确或者存在争议”按择一即可触发处理；农用地牵头部门以农业农村或者林业草原主管部门在各自职责范围内牵头为要件，不将二者须同时署名设为硬性前提。"]
     externalFacts := ["责任人不明确或者存在争议、土地属于农用地或建设用地、认定是否作出、参与认定的是否为法定地方主管部门。"] },
   fun c => ⟨art442Trigger c, art442AgriAuthorized c,
     art442ConstructionAuthorized c, art442AgriUltraVires c,
     art442ConstructionUltraVires c⟩⟩

theorem art442_trigger_iff (c : Art442DeterminationCase) :
    (art442Determination.expected c).trigger = .established ↔
      c.responsiblePersonUnclear = .established ∨
        c.responsiblePersonDisputed = .established := by
  change art442Trigger c = .established ↔ _
  unfold art442Trigger
  rw [fs_or_eq_established_iff]

theorem art442_agri_authorized_iff (c : Art442DeterminationCase) :
    (art442Determination.expected c).agriAuthorized = .established ↔
      (c.responsiblePersonUnclear = .established ∨
        c.responsiblePersonDisputed = .established) ∧
        c.agriculturalLand = .established ∧
        c.localAgriOrForestryLeadDept = .established ∧
        c.localEcologyDept = .established ∧
        c.localNaturalResourcesDept = .established := by
  change art442AgriAuthorized c = .established ↔ _
  unfold art442AgriAuthorized
  rw [fs_and5_established_iff]
  unfold art442Trigger
  rw [fs_or_eq_established_iff]

theorem art442_construction_authorized_iff
    (c : Art442DeterminationCase) :
    (art442Determination.expected c).constructionAuthorized = .established ↔
      (c.responsiblePersonUnclear = .established ∨
        c.responsiblePersonDisputed = .established) ∧
        c.constructionLand = .established ∧
        c.localEcologyDept = .established ∧
        c.localNaturalResourcesDept = .established := by
  change art442ConstructionAuthorized c = .established ↔ _
  unfold art442ConstructionAuthorized
  rw [fs_and4_established_iff]
  unfold art442Trigger
  rw [fs_or_eq_established_iff]

theorem art442_agri_ultra_vires_iff (c : Art442DeterminationCase) :
    (art442Determination.expected c).agriUltraVires = .established ↔
      ((c.determinationMade = .established ∧
        c.agriculturalLand = .established) ∧
        art442AgriAuthorized c = .negated) := by
  change art442AgriUltraVires c = .established ↔ _
  unfold art442AgriUltraVires
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff]

theorem art442_construction_ultra_vires_iff
    (c : Art442DeterminationCase) :
    (art442Determination.expected c).constructionUltraVires = .established ↔
      ((c.determinationMade = .established ∧
        c.constructionLand = .established) ∧
        art442ConstructionAuthorized c = .negated) := by
  change art442ConstructionUltraVires c = .established ↔ _
  unfold art442ConstructionUltraVires
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff]

/-- 认定权限要件未核定时，不得推定农用地认定越权。 -/
theorem art442_agri_unknown_authorization (c : Art442DeterminationCase)
    (hmade : c.determinationMade = .established)
    (hagri : c.agriculturalLand = .established)
    (htrigger : art442Trigger c = .established)
    (hlead : c.localAgriOrForestryLeadDept = .established)
    (heco : c.localEcologyDept = .established)
    (hnr : c.localNaturalResourcesDept = .undetermined) :
    (art442Determination.expected c).agriUltraVires = .undetermined := by
  change art442AgriUltraVires c = .undetermined
  simp only [art442AgriUltraVires, art442AgriAuthorized,
    hmade, hagri, htrigger, hlead, heco, hnr]
  decide

@[legal_model] structure Art442MeasuresCase where
  measuresAdopted : FactStatus
  byStateCouncilEcologyDept : FactStatus
  jointlyWithRelevantDepartments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art442MeasuresUltraVires (c : Art442MeasuresCase) : FactStatus :=
  c.measuresAdopted.and
    (c.byStateCouncilEcologyDept.and c.jointlyWithRelevantDepartments).not

@[legal_model] def art442Measures : LegalModel (Art442MeasuresCase → FactStatus) :=
  ⟨{ source := art442
     methods := [.literal, .systematic]
     conclusion := "认定办法由国务院生态环境主管部门会同有关部门制定；已制定认定办法而非由国务院生态环境主管部门会同有关部门制定的，超出本条末句授权配置。"
     scopeNote := "仅核对认定办法制定主体与会同要件，不将制定职责改写为私人义务，不判断认定办法的内容、形式或效力；“有关部门”范围由外部核定。尚未制定认定办法的，不因本句直接推定违法。"
     assumptions := ["以实际制定认定办法为越权判断的触发事实；未制定时不依本句认定违法。"]
     externalFacts := ["是否已制定认定办法、制定主体是否国务院生态环境主管部门、是否会同有关部门制定。"] },
   art442MeasuresUltraVires⟩

theorem art442_measures_ultra_vires_iff (c : Art442MeasuresCase) :
    art442Measures.expected c = .established ↔
      c.measuresAdopted = .established ∧
        (c.byStateCouncilEcologyDept.and
          c.jointlyWithRelevantDepartments) = .negated := by
  change art442MeasuresUltraVires c = .established ↔ _
  unfold art442MeasuresUltraVires
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 未制定认定办法时，不因本条末句推定越权。 -/
theorem art442_measures_not_adopted (c : Art442MeasuresCase)
    (h : c.measuresAdopted = .negated) :
    art442Measures.expected c = .negated := by
  change art442MeasuresUltraVires c = .negated
  unfold art442MeasuresUltraVires
  rw [h]
  exact fs_and_negated_left _

/-- 制定主体与会同要件均具备时，不成立越权。 -/
theorem art442_measures_correct_actor_compliant (c : Art442MeasuresCase)
    (hactor : c.byStateCouncilEcologyDept = .established)
    (hjoint : c.jointlyWithRelevantDepartments = .established) :
    art442Measures.expected c = .negated := by
  have hpre : (c.byStateCouncilEcologyDept.and
      c.jointlyWithRelevantDepartments) = .established := by
    rw [hactor, hjoint]; rfl
  have hnot : (c.byStateCouncilEcologyDept.and
      c.jointlyWithRelevantDepartments).not = .negated := by
    rw [hpre]; rfl
  change art442MeasuresUltraVires c = .negated
  unfold art442MeasuresUltraVires
  rw [hnot]
  exact fs_and_negated_right _

/-! ## 第 443 条：突发事件可能造成土壤污染时的应急与后续工作义务 -/

@[legal_source] def art443 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 443, "1"⟩
  quotation := "发生突发事件可能造成土壤污染的，地方人民政府及其有关部门、有关企业事业单位和其他生产经营者应当立即采取应急措施，防止土壤污染，并依照本法规定做好土壤污染状况监测、调查和土壤污染风险评估、风险管控、修复等工作。"

@[legal_model] structure Art443EmergencyCase where
  emergencyIncidentOccurred : FactStatus
  mayCauseSoilPollution : FactStatus
  localGovernmentOrDepartment : FactStatus
  relevantEnterpriseInstitutionOrOperator : FactStatus
  localGovEmergencyMeasures : FactStatus
  localGovFollowUpCompleted : FactStatus
  enterpriseEmergencyMeasures : FactStatus
  enterpriseFollowUpCompleted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art443Trigger (c : Art443EmergencyCase) : FactStatus :=
  c.emergencyIncidentOccurred.and c.mayCauseSoilPollution

@[legal_model] def art443LocalGovEmergencyBreach (c : Art443EmergencyCase) : FactStatus :=
  ((art443Trigger c).and c.localGovernmentOrDepartment).and
    c.localGovEmergencyMeasures.not

@[legal_model] def art443LocalGovFollowUpBreach (c : Art443EmergencyCase) : FactStatus :=
  ((art443Trigger c).and c.localGovernmentOrDepartment).and
    c.localGovFollowUpCompleted.not

@[legal_model] def art443EnterpriseEmergencyBreach (c : Art443EmergencyCase) : FactStatus :=
  ((art443Trigger c).and c.relevantEnterpriseInstitutionOrOperator).and
    c.enterpriseEmergencyMeasures.not

@[legal_model] def art443EnterpriseFollowUpBreach (c : Art443EmergencyCase) : FactStatus :=
  ((art443Trigger c).and c.relevantEnterpriseInstitutionOrOperator).and
    c.enterpriseFollowUpCompleted.not

@[legal_model] structure Art443Outcome where
  trigger : FactStatus
  localGovEmergencyBreach : FactStatus
  localGovFollowUpBreach : FactStatus
  enterpriseEmergencyBreach : FactStatus
  enterpriseFollowUpBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art443Model : LegalModel (Art443EmergencyCase → Art443Outcome) :=
  ⟨{ source := art443
     methods := [.literal, .systematic]
     conclusion := "发生突发事件可能造成土壤污染的，地方人民政府及其有关部门、有关企业事业单位和其他生产经营者应当立即采取应急措施，并依照本法做好监测、调查、风险评估、风险管控和修复等工作；各主体未立即采取应急措施或未完成后续工作的，分别构成相应违反。"
     scopeNote := "仅判断突发事件可能造成土壤污染时两类主体的应急措施义务与法定后续工作义务；不判断突发事件等级、应急预案启动程序、“立即”与“可能造成”的具体认定，也不判断政府内部部门分工、其他生产经营者的具体范围或处罚。"
     assumptions := ["“可能造成土壤污染”作为独立触发事实；未核定是否可能造成土壤污染时不推定应急义务已触发。", "后续工作以“依照本法规定做好监测、调查、风险评估、风险管控、修复等工作”的聚合完成状态表示。"]
     externalFacts := ["是否发生突发事件、是否可能造成土壤污染、主体是否属于地方人民政府及其有关部门或有关企业事业单位和其他生产经营者、是否立即采取应急措施、是否完成法定后续工作。"] },
   fun c => ⟨art443Trigger c, art443LocalGovEmergencyBreach c,
     art443LocalGovFollowUpBreach c, art443EnterpriseEmergencyBreach c,
     art443EnterpriseFollowUpBreach c⟩⟩

theorem art443_trigger_iff (c : Art443EmergencyCase) :
    (art443Model.expected c).trigger = .established ↔
      c.emergencyIncidentOccurred = .established ∧
        c.mayCauseSoilPollution = .established := by
  change art443Trigger c = .established ↔ _
  unfold art443Trigger
  rw [FactStatus.and_eq_established_iff]

theorem art443_local_gov_emergency_breach_iff (c : Art443EmergencyCase) :
    (art443Model.expected c).localGovEmergencyBreach = .established ↔
      c.emergencyIncidentOccurred = .established ∧
        c.mayCauseSoilPollution = .established ∧
        c.localGovernmentOrDepartment = .established ∧
        c.localGovEmergencyMeasures = .negated := by
  change art443LocalGovEmergencyBreach c = .established ↔ _
  unfold art443LocalGovEmergencyBreach art443Trigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art443_local_gov_follow_up_breach_iff (c : Art443EmergencyCase) :
    (art443Model.expected c).localGovFollowUpBreach = .established ↔
      c.emergencyIncidentOccurred = .established ∧
        c.mayCauseSoilPollution = .established ∧
        c.localGovernmentOrDepartment = .established ∧
        c.localGovFollowUpCompleted = .negated := by
  change art443LocalGovFollowUpBreach c = .established ↔ _
  unfold art443LocalGovFollowUpBreach art443Trigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art443_enterprise_emergency_breach_iff (c : Art443EmergencyCase) :
    (art443Model.expected c).enterpriseEmergencyBreach = .established ↔
      c.emergencyIncidentOccurred = .established ∧
        c.mayCauseSoilPollution = .established ∧
        c.relevantEnterpriseInstitutionOrOperator = .established ∧
        c.enterpriseEmergencyMeasures = .negated := by
  change art443EnterpriseEmergencyBreach c = .established ↔ _
  unfold art443EnterpriseEmergencyBreach art443Trigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art443_enterprise_follow_up_breach_iff (c : Art443EmergencyCase) :
    (art443Model.expected c).enterpriseFollowUpBreach = .established ↔
      c.emergencyIncidentOccurred = .established ∧
        c.mayCauseSoilPollution = .established ∧
        c.relevantEnterpriseInstitutionOrOperator = .established ∧
        c.enterpriseFollowUpCompleted = .negated := by
  change art443EnterpriseFollowUpBreach c = .established ↔ _
  unfold art443EnterpriseFollowUpBreach art443Trigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 是否可能造成土壤污染未核定时，两类主体的应急与后续违反状态均保持未定。 -/
theorem art443_unknown_risk (c : Art443EmergencyCase)
    (hinc : c.emergencyIncidentOccurred = .established)
    (hrisk : c.mayCauseSoilPollution = .undetermined)
    (hlocal : c.localGovernmentOrDepartment = .established)
    (hent : c.relevantEnterpriseInstitutionOrOperator = .established)
    (hle : c.localGovEmergencyMeasures = .negated)
    (hlf : c.localGovFollowUpCompleted = .negated)
    (hee : c.enterpriseEmergencyMeasures = .negated)
    (hef : c.enterpriseFollowUpCompleted = .negated) :
    (art443Model.expected c).localGovEmergencyBreach = .undetermined ∧
      (art443Model.expected c).localGovFollowUpBreach = .undetermined ∧
      (art443Model.expected c).enterpriseEmergencyBreach = .undetermined ∧
      (art443Model.expected c).enterpriseFollowUpBreach = .undetermined := by
  change art443LocalGovEmergencyBreach c = .undetermined ∧
    art443LocalGovFollowUpBreach c = .undetermined ∧
    art443EnterpriseEmergencyBreach c = .undetermined ∧
    art443EnterpriseFollowUpBreach c = .undetermined
  simp only [art443LocalGovEmergencyBreach, art443LocalGovFollowUpBreach,
    art443EnterpriseEmergencyBreach, art443EnterpriseFollowUpBreach,
    art443Trigger, hinc, hrisk, hlocal, hent, hle, hlf, hee, hef]
  decide

/-- 地方人民政府及其有关部门不具备本条主体身份时，其应急与后续违反均不成立。 -/
theorem art443_local_gov_not_subject (c : Art443EmergencyCase)
    (h : c.localGovernmentOrDepartment = .negated) :
    (art443Model.expected c).localGovEmergencyBreach = .negated ∧
      (art443Model.expected c).localGovFollowUpBreach = .negated := by
  change art443LocalGovEmergencyBreach c = .negated ∧
    art443LocalGovFollowUpBreach c = .negated
  simp only [art443LocalGovEmergencyBreach, art443LocalGovFollowUpBreach, h,
    fs_and_negated_right, fs_and_negated_left]
  decide

/-! ## 第 445 条：优先保护类耕地划为永久基本农田与永久基本农田集中区域管控 -/

@[legal_source] def art445p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 445, "1"⟩
  quotation := "县级以上地方人民政府应当依法将符合条件的优先保护类耕地划为永久基本农田，实行严格保护。"

@[legal_model] structure Art445PriorityFarmlandCase where
  localGovernmentAtCountyOrAbove : FactStatus
  priorityProtectionCropland : FactStatus
  qualifying : FactStatus
  designatedAsPermanentBasicFarmland : FactStatus
  strictProtectionImplemented : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art445PriorityDuty (c : Art445PriorityFarmlandCase) : FactStatus :=
  (c.localGovernmentAtCountyOrAbove.and c.priorityProtectionCropland).and c.qualifying

@[legal_model] def art445DesignationBreach (c : Art445PriorityFarmlandCase) : FactStatus :=
  (art445PriorityDuty c).and c.designatedAsPermanentBasicFarmland.not

@[legal_model] def art445StrictProtectionBreach
    (c : Art445PriorityFarmlandCase) : FactStatus :=
  (art445PriorityDuty c).and c.strictProtectionImplemented.not

@[legal_model] structure Art445PriorityFarmlandOutcome where
  priorityDuty : FactStatus
  designationBreach : FactStatus
  strictProtectionBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art445PriorityFarmland :
    LegalModel (Art445PriorityFarmlandCase → Art445PriorityFarmlandOutcome) :=
  ⟨{ source := art445p1
     methods := [.literal, .systematic]
     conclusion := "县级以上地方人民政府应将符合条件的优先保护类耕地划为永久基本农田并实行严格保护；主体、耕地类别与条件三项均成立时义务触发，未划定或者未实行严格保护分别构成相应违反。"
     scopeNote := "仅判断第 1 款优先保护类耕地划为永久基本农田及严格保护的义务；不判断“依法”“符合条件”的具体标准、划定程序、永久基本农田储备区制度或严格保护的具体措施清单。"
     assumptions := ["“优先保护类耕地”“符合条件”由第 444 条分类结果及相关规范外部核定。", "严格保护以是否已实行的聚合事实表示，不自行列举措施。"]
     externalFacts := ["主体是否县级以上地方人民政府、是否属于优先保护类耕地、是否符合划定条件、是否已划为永久基本农田、是否实行严格保护。"] },
   fun c => ⟨art445PriorityDuty c, art445DesignationBreach c,
     art445StrictProtectionBreach c⟩⟩

theorem art445_priority_duty_iff (c : Art445PriorityFarmlandCase) :
    (art445PriorityFarmland.expected c).priorityDuty = .established ↔
      c.localGovernmentAtCountyOrAbove = .established ∧
        c.priorityProtectionCropland = .established ∧
        c.qualifying = .established := by
  change art445PriorityDuty c = .established ↔ _
  unfold art445PriorityDuty
  rw [fs_and3_established_iff]

theorem art445_designation_breach_iff (c : Art445PriorityFarmlandCase) :
    (art445PriorityFarmland.expected c).designationBreach = .established ↔
      c.localGovernmentAtCountyOrAbove = .established ∧
        c.priorityProtectionCropland = .established ∧
        c.qualifying = .established ∧
        c.designatedAsPermanentBasicFarmland = .negated := by
  change art445DesignationBreach c = .established ↔ _
  unfold art445DesignationBreach art445PriorityDuty
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art445_strict_protection_breach_iff (c : Art445PriorityFarmlandCase) :
    (art445PriorityFarmland.expected c).strictProtectionBreach = .established ↔
      c.localGovernmentAtCountyOrAbove = .established ∧
        c.priorityProtectionCropland = .established ∧
        c.qualifying = .established ∧
        c.strictProtectionImplemented = .negated := by
  change art445StrictProtectionBreach c = .established ↔ _
  unfold art445StrictProtectionBreach art445PriorityDuty
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 是否符合划定条件未核定时，划定与严格保护违反均保持未定。 -/
theorem art445_unknown_qualification (c : Art445PriorityFarmlandCase)
    (hlocal : c.localGovernmentAtCountyOrAbove = .established)
    (hpriority : c.priorityProtectionCropland = .established)
    (hqual : c.qualifying = .undetermined)
    (hdes : c.designatedAsPermanentBasicFarmland = .negated)
    (hstrict : c.strictProtectionImplemented = .negated) :
    (art445PriorityFarmland.expected c).priorityDuty = .undetermined ∧
      (art445PriorityFarmland.expected c).designationBreach = .undetermined ∧
      (art445PriorityFarmland.expected c).strictProtectionBreach = .undetermined := by
  change art445PriorityDuty c = .undetermined ∧
    art445DesignationBreach c = .undetermined ∧
    art445StrictProtectionBreach c = .undetermined
  simp only [art445PriorityDuty, art445DesignationBreach,
    art445StrictProtectionBreach, hlocal, hpriority, hqual, hdes, hstrict]
  decide

/-- 不符合划定条件的，不因本款成立划定或严格保护违反。 -/
theorem art445_nonqualifying_no_breach (c : Art445PriorityFarmlandCase)
    (hqual : c.qualifying = .negated) :
    (art445PriorityFarmland.expected c).designationBreach = .negated ∧
      (art445PriorityFarmland.expected c).strictProtectionBreach = .negated := by
  change art445DesignationBreach c = .negated ∧
    art445StrictProtectionBreach c = .negated
  simp only [art445DesignationBreach, art445StrictProtectionBreach,
    art445PriorityDuty, hqual, fs_and_negated_right, fs_and_negated_left]
  decide

@[legal_source] def art445p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 445, "2"⟩
  quotation := "在永久基本农田集中区域，不得新建可能造成土壤污染的建设项目；已建成的，应当限期拆除或者关闭。"

@[legal_model] structure Art445PermanentBasicFarmAreaCase where
  withinConcentratedPermanentBasicFarmArea : FactStatus
  newConstruction : FactStatus
  mayCauseSoilPollutionProject : FactStatus
  projectAlreadyBuilt : FactStatus
  deadlineExpired : FactStatus
  dismantled : FactStatus
  closed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art445NewConstructionBan
    (c : Art445PermanentBasicFarmAreaCase) : FactStatus :=
  ((c.withinConcentratedPermanentBasicFarmArea.and c.newConstruction).and
    c.mayCauseSoilPollutionProject)

@[legal_model] def art445ExistingProjectSubject
    (c : Art445PermanentBasicFarmAreaCase) : FactStatus :=
  ((c.withinConcentratedPermanentBasicFarmArea.and c.projectAlreadyBuilt).and
    c.mayCauseSoilPollutionProject)

@[legal_model] def art445ExistingProjectBreach
    (c : Art445PermanentBasicFarmAreaCase) : FactStatus :=
  ((art445ExistingProjectSubject c).and c.deadlineExpired).and
    (c.dismantled.or c.closed).not

@[legal_model] structure Art445PermanentBasicFarmAreaOutcome where
  newConstructionBan : FactStatus
  existingProjectSubject : FactStatus
  existingProjectBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art445PermanentBasicFarmArea :
    LegalModel (Art445PermanentBasicFarmAreaCase → Art445PermanentBasicFarmAreaOutcome) :=
  ⟨{ source := art445p2
     methods := [.literal, .systematic]
     conclusion := "在永久基本农田集中区域新建可能造成土壤污染的建设项目落入禁止；已建成的可能造成土壤污染的建设项目应在规定期限内拆除或者关闭，逾期既未拆除也未关闭的构成违反。"
     scopeNote := "仅判断第 2 款集中区域新建禁止与已建成项目限期拆除或关闭义务。将“已建成的”按上下文限定为可能造成土壤污染的建设项目；不判断“可能造成土壤污染”“集中区域”的认定、拆除或关闭的执行程序及其他法律责任。"
     assumptions := ["“已建成的”承接前句“可能造成土壤污染的建设项目”，以项目已建成且可能造成土壤污染为要件。", "“拆除或者关闭”按择一完成即可，不以同时拆除并关闭为要件。"]
     externalFacts := ["是否位于永久基本农田集中区域、是否新建、是否为可能造成土壤污染的建设项目、项目是否已建成、规定期限是否届满、是否已拆除、是否已关闭。"] },
   fun c => ⟨art445NewConstructionBan c, art445ExistingProjectSubject c,
     art445ExistingProjectBreach c⟩⟩

theorem art445_new_construction_ban_iff (c : Art445PermanentBasicFarmAreaCase) :
    (art445PermanentBasicFarmArea.expected c).newConstructionBan = .established ↔
      c.withinConcentratedPermanentBasicFarmArea = .established ∧
        c.newConstruction = .established ∧
        c.mayCauseSoilPollutionProject = .established := by
  change art445NewConstructionBan c = .established ↔ _
  unfold art445NewConstructionBan
  rw [fs_and3_established_iff]

/-- 新建的是非可能造成土壤污染的建设项目时，不落入本款禁止。 -/
theorem art445_polluting_project_negated_no_ban (c : Art445PermanentBasicFarmAreaCase)
    (h : c.mayCauseSoilPollutionProject = .negated) :
    (art445PermanentBasicFarmArea.expected c).newConstructionBan = .negated := by
  change art445NewConstructionBan c = .negated
  simp only [art445NewConstructionBan, h, fs_and_negated_right]

theorem art445_existing_project_subject_iff
    (c : Art445PermanentBasicFarmAreaCase) :
    (art445PermanentBasicFarmArea.expected c).existingProjectSubject = .established ↔
      c.withinConcentratedPermanentBasicFarmArea = .established ∧
        c.projectAlreadyBuilt = .established ∧
        c.mayCauseSoilPollutionProject = .established := by
  change art445ExistingProjectSubject c = .established ↔ _
  unfold art445ExistingProjectSubject
  rw [fs_and3_established_iff]

theorem art445_existing_project_breach_iff
    (c : Art445PermanentBasicFarmAreaCase) :
    (art445PermanentBasicFarmArea.expected c).existingProjectBreach = .established ↔
      c.withinConcentratedPermanentBasicFarmArea = .established ∧
        c.projectAlreadyBuilt = .established ∧
        c.mayCauseSoilPollutionProject = .established ∧
        c.deadlineExpired = .established ∧
        (c.dismantled = .negated ∧ c.closed = .negated) := by
  change art445ExistingProjectBreach c = .established ↔ _
  unfold art445ExistingProjectBreach art445ExistingProjectSubject
  rw [fs_and5_established_iff, fs_not_or2_established_iff]

/-- 已拆除或者已关闭任一成立的，限期拆除或关闭义务不成立违反。 -/
theorem art445_dismantled_or_closed_compliant
    (c : Art445PermanentBasicFarmAreaCase)
    (hsubject : art445ExistingProjectSubject c = .established)
    (hdeadline : c.deadlineExpired = .established)
    (hdismantled : c.dismantled = .established) :
    (art445PermanentBasicFarmArea.expected c).existingProjectBreach = .negated := by
  change art445ExistingProjectBreach c = .negated
  unfold art445ExistingProjectBreach
  have hdeadlineCompliant : (c.dismantled.or c.closed).not = .negated := by
    rw [fs_not_eq_negated_iff, hdismantled]
    exact fs_or_established_left c.closed
  rw [hsubject, hdeadline, hdeadlineCompliant]
  rfl

/-- 期限是否届满未核定时，已建成项目拆除或关闭违反保持未定。 -/
theorem art445_unknown_deadline_compliance (c : Art445PermanentBasicFarmAreaCase)
    (hsubject : art445ExistingProjectSubject c = .established)
    (hdeadline : c.deadlineExpired = .undetermined)
    (hdismantled : c.dismantled = .negated)
    (hclosed : c.closed = .negated) :
    (art445PermanentBasicFarmArea.expected c).existingProjectBreach = .undetermined := by
  change art445ExistingProjectBreach c = .undetermined
  simp only [art445ExistingProjectBreach, hsubject, hdeadline, hdismantled, hclosed]
  decide

/-! ## 第 446 条：未利用地、复垦土地等拟开垦为耕地的调查与分类管理 -/

@[legal_source] def art446 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 446, "1"⟩
  quotation := "未利用地、复垦土地等拟开垦为耕地的，地方人民政府农业农村主管部门会同生态环境主管部门、自然资源主管部门进行土壤污染状况调查，依法进行分类管理。"

@[legal_model] structure Art446ReclaimedLandCase where
  unusedOrReclaimedLand : FactStatus
  proposedToBeCultivated : FactStatus
  statutoryJointAuthority : FactStatus
  investigationConducted : FactStatus
  classifiedManagementImplemented : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art446Trigger (c : Art446ReclaimedLandCase) : FactStatus :=
  c.unusedOrReclaimedLand.and c.proposedToBeCultivated

@[legal_model] def art446InvestigationBreach (c : Art446ReclaimedLandCase) : FactStatus :=
  ((art446Trigger c).and c.statutoryJointAuthority).and c.investigationConducted.not

@[legal_model] def art446ClassificationBreach (c : Art446ReclaimedLandCase) : FactStatus :=
  ((art446Trigger c).and c.statutoryJointAuthority).and
    c.classifiedManagementImplemented.not

@[legal_model] structure Art446ReclaimedLandOutcome where
  trigger : FactStatus
  investigationBreach : FactStatus
  classificationBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art446Model :
    LegalModel (Art446ReclaimedLandCase → Art446ReclaimedLandOutcome) :=
  ⟨{ source := art446
     methods := [.literal, .systematic]
     conclusion := "未利用地、复垦土地等拟开垦为耕地的，地方人民政府农业农村主管部门会同生态环境、自然资源主管部门进行土壤污染状况调查并依法分类管理；未进行调查或者未实施分类管理分别构成违反。"
     scopeNote := "仅判断本款调查义务与分类管理义务的触发及违反；不判断“未利用地、复垦土地等”的开放范围、拟开垦认定、分类标准、调查程序或分类管理具体措施。"
     assumptions := ["“等”按开放列举由外部事实核定，不将未列举地类自动纳入或排除。", "调查与分类管理以是否完成的聚合事实表示。"]
     externalFacts := ["土地是否属于未利用地、复垦土地等、是否拟开垦为耕地、实施主体是否为地方人民政府农业农村主管部门会同生态环境和自然资源主管部门、是否进行调查、是否依法实施分类管理。"] },
   fun c => ⟨art446Trigger c, art446InvestigationBreach c,
     art446ClassificationBreach c⟩⟩

theorem art446_trigger_iff (c : Art446ReclaimedLandCase) :
    (art446Model.expected c).trigger = .established ↔
      c.unusedOrReclaimedLand = .established ∧
        c.proposedToBeCultivated = .established := by
  change art446Trigger c = .established ↔ _
  unfold art446Trigger
  rw [FactStatus.and_eq_established_iff]

theorem art446_investigation_breach_iff (c : Art446ReclaimedLandCase) :
    (art446Model.expected c).investigationBreach = .established ↔
      c.unusedOrReclaimedLand = .established ∧
        c.proposedToBeCultivated = .established ∧
        c.statutoryJointAuthority = .established ∧
        c.investigationConducted = .negated := by
  change art446InvestigationBreach c = .established ↔ _
  unfold art446InvestigationBreach art446Trigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art446_classification_breach_iff (c : Art446ReclaimedLandCase) :
    (art446Model.expected c).classificationBreach = .established ↔
      c.unusedOrReclaimedLand = .established ∧
        c.proposedToBeCultivated = .established ∧
        c.statutoryJointAuthority = .established ∧
        c.classifiedManagementImplemented = .negated := by
  change art446ClassificationBreach c = .established ↔ _
  unfold art446ClassificationBreach art446Trigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 拟开垦为耕地的事实未核定时，调查与分类管理违反均保持未定。 -/
theorem art446_unknown_cultivation_proposal (c : Art446ReclaimedLandCase)
    (hland : c.unusedOrReclaimedLand = .established)
    (hproposal : c.proposedToBeCultivated = .undetermined)
    (hauthority : c.statutoryJointAuthority = .established)
    (hinv : c.investigationConducted = .negated)
    (hclass : c.classifiedManagementImplemented = .negated) :
    (art446Model.expected c).investigationBreach = .undetermined ∧
      (art446Model.expected c).classificationBreach = .undetermined := by
  change art446InvestigationBreach c = .undetermined ∧
    art446ClassificationBreach c = .undetermined
  simp only [art446InvestigationBreach, art446ClassificationBreach,
    art446Trigger, hland, hproposal, hauthority, hinv, hclass]
  decide

/-! ## 第 447 条：风险农用地调查与超标农用地风险评估及分类管理 -/

@[legal_source] def art447p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 447, "1"⟩
  quotation := "对土壤污染状况普查、详查和监测、现场检查表明有土壤污染风险的农用地地块，地方人民政府农业农村主管部门、林业草原主管部门会同生态环境主管部门、自然资源主管部门进行土壤污染状况调查。"

@[legal_model] structure Art447RiskInvestigationCase where
  agriculturalLandParcel : FactStatus
  riskShownByStatutoryProcess : FactStatus
  statutoryJointAuthority : FactStatus
  investigationConducted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art447RiskTrigger (c : Art447RiskInvestigationCase) : FactStatus :=
  c.agriculturalLandParcel.and c.riskShownByStatutoryProcess

@[legal_model] def art447RiskInvestigationBreach
    (c : Art447RiskInvestigationCase) : FactStatus :=
  ((art447RiskTrigger c).and c.statutoryJointAuthority).and
    c.investigationConducted.not

@[legal_model] structure Art447RiskInvestigationOutcome where
  trigger : FactStatus
  investigationBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art447RiskInvestigation :
    LegalModel (Art447RiskInvestigationCase → Art447RiskInvestigationOutcome) :=
  ⟨{ source := art447p1
     methods := [.literal, .systematic]
     conclusion := "土壤污染状况普查、详查和监测、现场检查表明有土壤污染风险的农用地地块，地方人民政府农业农村、林业草原主管部门会同生态环境、自然资源主管部门进行土壤污染状况调查；未进行调查的构成违反。"
     scopeNote := "仅判断第 1 款农用地地块风险调查义务的触发与违反；不判断普查、详查、监测、现场检查的具体程序与风险判断标准，也不判断农用地内部农业农村与林业草原部门的牵头分工。"
     assumptions := ["四类法定信息渠道任一表明有土壤污染风险，以聚合事实“风险已由法定程序表明”表示。"]
     externalFacts := ["是否属于农用地地块、是否由普查、详查、监测或现场检查表明有土壤污染风险、实施主体是否为法定共同主管部门、是否进行调查。"] },
   fun c => ⟨art447RiskTrigger c, art447RiskInvestigationBreach c⟩⟩

theorem art447_risk_trigger_iff (c : Art447RiskInvestigationCase) :
    (art447RiskInvestigation.expected c).trigger = .established ↔
      c.agriculturalLandParcel = .established ∧
        c.riskShownByStatutoryProcess = .established := by
  change art447RiskTrigger c = .established ↔ _
  unfold art447RiskTrigger
  rw [FactStatus.and_eq_established_iff]

theorem art447_risk_investigation_breach_iff (c : Art447RiskInvestigationCase) :
    (art447RiskInvestigation.expected c).investigationBreach = .established ↔
      c.agriculturalLandParcel = .established ∧
        c.riskShownByStatutoryProcess = .established ∧
        c.statutoryJointAuthority = .established ∧
        c.investigationConducted = .negated := by
  change art447RiskInvestigationBreach c = .established ↔ _
  unfold art447RiskInvestigationBreach art447RiskTrigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 是否有土壤污染风险未核定时，调查义务违反保持未定。 -/
theorem art447_unknown_risk_investigation (c : Art447RiskInvestigationCase)
    (hagri : c.agriculturalLandParcel = .established)
    (hrisk : c.riskShownByStatutoryProcess = .undetermined)
    (hauthority : c.statutoryJointAuthority = .established)
    (hinv : c.investigationConducted = .negated) :
    (art447RiskInvestigation.expected c).investigationBreach = .undetermined := by
  change art447RiskInvestigationBreach c = .undetermined
  simp only [art447RiskInvestigationBreach, art447RiskTrigger,
    hagri, hrisk, hauthority, hinv]
  decide

@[legal_source] def art447p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 447, "2"⟩
  quotation := "对土壤污染状况调查表明污染物含量超过土壤污染风险管控标准的农用地地块，地方人民政府农业农村主管部门、林业草原主管部门会同生态环境主管部门、自然资源主管部门组织进行土壤污染风险评估，并按照农用地分类管理制度管理。"

@[legal_model] structure Art447ExceedanceCase where
  agriculturalLandParcel : FactStatus
  investigationShowsExceedsRiskControlStandard : FactStatus
  statutoryJointAuthority : FactStatus
  riskAssessmentOrganized : FactStatus
  classifiedManagementApplied : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art447ExceedanceTrigger (c : Art447ExceedanceCase) : FactStatus :=
  c.agriculturalLandParcel.and c.investigationShowsExceedsRiskControlStandard

@[legal_model] def art447ExceedanceDuty (c : Art447ExceedanceCase) : FactStatus :=
  (art447ExceedanceTrigger c).and c.statutoryJointAuthority

@[legal_model] def art447RiskAssessmentBreach (c : Art447ExceedanceCase) : FactStatus :=
  (art447ExceedanceDuty c).and c.riskAssessmentOrganized.not

@[legal_model] def art447ClassifiedManagementBreach
    (c : Art447ExceedanceCase) : FactStatus :=
  (art447ExceedanceDuty c).and c.classifiedManagementApplied.not

@[legal_model] structure Art447ExceedanceOutcome where
  trigger : FactStatus
  riskAssessmentBreach : FactStatus
  classifiedManagementBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art447Exceedance :
    LegalModel (Art447ExceedanceCase → Art447ExceedanceOutcome) :=
  ⟨{ source := art447p2
     methods := [.literal, .systematic]
     conclusion := "调查表明农用地地块污染物含量超过土壤污染风险管控标准的，地方人民政府农业农村、林业草原主管部门会同生态环境、自然资源主管部门组织进行风险评估，并按照农用地分类管理制度管理；未组织评估或者未按分类制度管理分别构成违反。"
     scopeNote := "仅判断第 2 款超标农用地风险评估组织义务与分类管理义务的触发及违反；不判断风险管控标准数值、超标认定、风险评估程序或三类分类的具体适用。"
     assumptions := ["“污染物含量超过土壤污染风险管控标准”由调查结论与适用标准外部核定。"]
     externalFacts := ["是否属于农用地地块、调查是否表明污染物含量超过风险管控标准、实施主体是否为法定共同主管部门、是否组织风险评估、是否按农用地分类管理制度管理。"] },
   fun c => ⟨art447ExceedanceTrigger c, art447RiskAssessmentBreach c,
     art447ClassifiedManagementBreach c⟩⟩

theorem art447_exceedance_trigger_iff (c : Art447ExceedanceCase) :
    (art447Exceedance.expected c).trigger = .established ↔
      c.agriculturalLandParcel = .established ∧
        c.investigationShowsExceedsRiskControlStandard = .established := by
  change art447ExceedanceTrigger c = .established ↔ _
  unfold art447ExceedanceTrigger
  rw [FactStatus.and_eq_established_iff]

theorem art447_risk_assessment_breach_iff (c : Art447ExceedanceCase) :
    (art447Exceedance.expected c).riskAssessmentBreach = .established ↔
      c.agriculturalLandParcel = .established ∧
        c.investigationShowsExceedsRiskControlStandard = .established ∧
        c.statutoryJointAuthority = .established ∧
        c.riskAssessmentOrganized = .negated := by
  change art447RiskAssessmentBreach c = .established ↔ _
  unfold art447RiskAssessmentBreach art447ExceedanceDuty art447ExceedanceTrigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art447_classified_management_breach_iff (c : Art447ExceedanceCase) :
    (art447Exceedance.expected c).classifiedManagementBreach = .established ↔
      c.agriculturalLandParcel = .established ∧
        c.investigationShowsExceedsRiskControlStandard = .established ∧
        c.statutoryJointAuthority = .established ∧
        c.classifiedManagementApplied = .negated := by
  change art447ClassifiedManagementBreach c = .established ↔ _
  unfold art447ClassifiedManagementBreach art447ExceedanceDuty art447ExceedanceTrigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 是否超过风险管控标准未核定时，风险评估与分类管理违反均保持未定。 -/
theorem art447_unknown_exceedance (c : Art447ExceedanceCase)
    (hagri : c.agriculturalLandParcel = .established)
    (hexceed : c.investigationShowsExceedsRiskControlStandard = .undetermined)
    (hauthority : c.statutoryJointAuthority = .established)
    (hassess : c.riskAssessmentOrganized = .negated)
    (hclass : c.classifiedManagementApplied = .negated) :
    (art447Exceedance.expected c).riskAssessmentBreach = .undetermined ∧
      (art447Exceedance.expected c).classifiedManagementBreach = .undetermined := by
  change art447RiskAssessmentBreach c = .undetermined ∧
    art447ClassifiedManagementBreach c = .undetermined
  simp only [art447RiskAssessmentBreach, art447ClassifiedManagementBreach,
    art447ExceedanceDuty, art447ExceedanceTrigger,
    hagri, hexceed, hauthority, hassess, hclass]
  decide

/-! ## 第 448 条：安全利用类农用地安全利用方案及方案内容 -/

@[legal_source] def art448p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 448, "1"⟩
  quotation := "对安全利用类农用地地块，地方人民政府农业农村主管部门、林业草原主管部门，应当在各自职责范围内结合主要作物品种和种植习惯等情况，制定并实施安全利用方案。"

@[legal_model] structure Art448SafePlanCase where
  safeUtilizationClassParcel : FactStatus
  departmentWithinScope : FactStatus
  planFormulated : FactStatus
  cropVarietiesAndHabitsConsidered : FactStatus
  planImplemented : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art448PlanScope (c : Art448SafePlanCase) : FactStatus :=
  c.safeUtilizationClassParcel.and c.departmentWithinScope

@[legal_model] def art448PlanFormulationBreach (c : Art448SafePlanCase) : FactStatus :=
  (art448PlanScope c).and
    (c.planFormulated.and c.cropVarietiesAndHabitsConsidered).not

@[legal_model] def art448PlanImplementationBreach (c : Art448SafePlanCase) : FactStatus :=
  (art448PlanScope c).and c.planImplemented.not

@[legal_model] structure Art448SafePlanOutcome where
  planScope : FactStatus
  planFormulationBreach : FactStatus
  planImplementationBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art448SafeUtilizationPlan :
    LegalModel (Art448SafePlanCase → Art448SafePlanOutcome) :=
  ⟨{ source := art448p1
     methods := [.literal, .systematic]
     conclusion := "对安全利用类农用地地块，地方人民政府农业农村、林业草原主管部门在各自职责范围内结合主要作物品种和种植习惯等情况制定并实施安全利用方案；未制定方案、制定时未结合相关情况或者未实施方案的，分别构成相应违反。"
     scopeNote := "仅判断第 1 款安全利用方案制定（含结合主要作物品种和种植习惯）与实施义务；不判断部门间职责分工、方案审批或备案程序、“结合”的具体程度或方案技术内容。第 2 款方案内容另由并列读法模型处理。"
     assumptions := ["“结合主要作物品种和种植习惯等情况”作为方案制定义务的组成部分，与“制定”合并判断；制定而未结合相关情况的，构成制定义务违反。"]
     externalFacts := ["是否属于安全利用类农用地地块、主体是否在法定职责范围内、是否制定安全利用方案、制定时是否结合主要作物品种和种植习惯等情况、是否实施安全利用方案。"] },
   fun c => ⟨art448PlanScope c, art448PlanFormulationBreach c,
     art448PlanImplementationBreach c⟩⟩

theorem art448_plan_scope_iff (c : Art448SafePlanCase) :
    (art448SafeUtilizationPlan.expected c).planScope = .established ↔
      c.safeUtilizationClassParcel = .established ∧
        c.departmentWithinScope = .established := by
  change art448PlanScope c = .established ↔ _
  unfold art448PlanScope
  rw [FactStatus.and_eq_established_iff]

theorem art448_plan_formulation_breach_iff (c : Art448SafePlanCase) :
    (art448SafeUtilizationPlan.expected c).planFormulationBreach = .established ↔
      (c.safeUtilizationClassParcel = .established ∧
        c.departmentWithinScope = .established) ∧
        (c.planFormulated = .negated ∨
          c.cropVarietiesAndHabitsConsidered = .negated) := by
  change art448PlanFormulationBreach c = .established ↔ _
  unfold art448PlanFormulationBreach art448PlanScope
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_and2_established_iff]

theorem art448_plan_implementation_breach_iff (c : Art448SafePlanCase) :
    (art448SafeUtilizationPlan.expected c).planImplementationBreach = .established ↔
      c.safeUtilizationClassParcel = .established ∧
        c.departmentWithinScope = .established ∧
        c.planImplemented = .negated := by
  change art448PlanImplementationBreach c = .established ↔ _
  unfold art448PlanImplementationBreach art448PlanScope
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 计划是否实施未核定时，实施方案义务违反保持未定。 -/
theorem art448_unknown_implementation (c : Art448SafePlanCase)
    (hclass : c.safeUtilizationClassParcel = .established)
    (hdept : c.departmentWithinScope = .established)
    (himpl : c.planImplemented = .undetermined) :
    (art448SafeUtilizationPlan.expected c).planImplementationBreach = .undetermined := by
  change art448PlanImplementationBreach c = .undetermined
  simp only [art448PlanImplementationBreach, art448PlanScope, hclass, hdept, himpl]
  decide

/-- 是否结合主要作物品种和种植习惯未核定时，方案制定违反保持未定。 -/
theorem art448_unknown_crop_consideration (c : Art448SafePlanCase)
    (hclass : c.safeUtilizationClassParcel = .established)
    (hdept : c.departmentWithinScope = .established)
    (hplan : c.planFormulated = .established)
    (hcrop : c.cropVarietiesAndHabitsConsidered = .undetermined) :
    (art448SafeUtilizationPlan.expected c).planFormulationBreach = .undetermined := by
  change art448PlanFormulationBreach c = .undetermined
  simp only [art448PlanFormulationBreach, art448PlanScope,
    hclass, hdept, hplan, hcrop]
  decide

@[legal_source] def art448p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 448, "2"⟩
  quotation := "安全利用方案应当包括下列内容：\n（一）农艺调控、替代种植；\n（二）定期开展土壤和农产品协同监测与评价；\n（三）对农民、农民专业合作社及其他农业生产经营主体进行技术指导和培训；\n（四）其他风险管控措施。"

@[legal_model] structure Art448PlanContentCase where
  safeUtilizationClassParcel : FactStatus
  departmentWithinScope : FactStatus
  planFormulated : FactStatus
  agronomicControlOrAlternativePlanting : FactStatus
  periodicJointMonitoringAndEvaluation : FactStatus
  technicalGuidanceAndTraining : FactStatus
  otherRiskControlMeasures : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art448ContentScope (c : Art448PlanContentCase) : FactStatus :=
  (c.safeUtilizationClassParcel.and c.departmentWithinScope).and c.planFormulated

@[legal_model] def art448ContentCumulativeBreach (c : Art448PlanContentCase) : FactStatus :=
  (art448ContentScope c).and
    ((((c.agronomicControlOrAlternativePlanting.and
        c.periodicJointMonitoringAndEvaluation).and
        c.technicalGuidanceAndTraining).and c.otherRiskControlMeasures).not)

@[legal_model] def art448ContentOpenBreach (c : Art448PlanContentCase) : FactStatus :=
  (art448ContentScope c).and
    (((c.agronomicControlOrAlternativePlanting.and
        c.periodicJointMonitoringAndEvaluation).and
        c.technicalGuidanceAndTraining).not)

@[legal_model] def art448PlanContentCumulative :
    LegalModel (Art448PlanContentCase → FactStatus) :=
  ⟨{ source := art448p2
     methods := [.literal, .systematic]
     conclusion := "安全利用方案应当包括第（一）至（四）项内容；将第（四）项“其他风险管控措施”作为与前三项并列的独立必选内容，方案缺少任何一项，包括未另行采取其他风险管控措施的，构成方案内容违反。"
     scopeNote := "本模型为第 2 款内容要求的并列读法之一：将第（四）项“其他风险管控措施”理解为独立必选内容。与将其理解为开放式兜底的第 448 条 open 读法并列待法学复核，不自行认定其中一种为唯一正确解释。仅判断方案内容是否齐全，不判断前三项措施的具体技术标准、数量或实施效果。"
     assumptions := ["以安全利用类农用地、主体在职责范围内且方案已制定为内容审查前提；方案未制定的，由第 1 款方案制定违反处理。", "将第（四）项“其他风险管控措施”作为独立必选内容；方案已含前三项但未另行采取其他措施的，本读法认定内容违反。" ]
     externalFacts := ["是否属于安全利用类农用地地块、主体是否在法定职责范围内、方案是否制定、方案是否包括前三项具体内容、方案是否另外包括其他风险管控措施。"] },
   art448ContentCumulativeBreach⟩

@[legal_model] def art448PlanContentOpen :
    LegalModel (Art448PlanContentCase → FactStatus) :=
  ⟨{ source := art448p2
     methods := [.literal, .systematic]
     conclusion := "安全利用方案应当包括第（一）至（三）项内容；第（四）项“其他风险管控措施”为开放式兜底，不属于须另行具备的独立必选内容，方案包括前三项但未另行采取其他风险管控措施的，不因本项成立内容违反。"
     scopeNote := "本模型为第 2 款内容要求的并列读法之一：将第（四）项“其他风险管控措施”理解为开放式兜底而非独立必选内容。与要求独立必选内容的第 448 条 cumulative 读法并列待法学复核，不自行认定其中一种为唯一正确解释。仅判断方案内容是否齐全，不判断前三项措施的具体技术标准、数量或实施效果。"
     assumptions := ["以安全利用类农用地、主体在职责范围内且方案已制定为内容审查前提；方案未制定的，由第 1 款方案制定违反处理。", "将第（四）项“其他风险管控措施”视为开放兜底，不将其缺失单独解释为内容违反。"]
     externalFacts := ["是否属于安全利用类农用地地块、主体是否在法定职责范围内、方案是否制定、方案是否包括前三项具体内容。"] },
   art448ContentOpenBreach⟩

theorem art448_plan_content_cumulative_breach_iff (c : Art448PlanContentCase) :
    art448PlanContentCumulative.expected c = .established ↔
      (c.safeUtilizationClassParcel = .established ∧
        c.departmentWithinScope = .established ∧
        c.planFormulated = .established) ∧
        (c.agronomicControlOrAlternativePlanting = .negated ∨
          c.periodicJointMonitoringAndEvaluation = .negated ∨
          c.technicalGuidanceAndTraining = .negated ∨
          c.otherRiskControlMeasures = .negated) := by
  change art448ContentCumulativeBreach c = .established ↔ _
  unfold art448ContentCumulativeBreach art448ContentScope
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_and3_established_iff, fs_and4_eq_negated_iff]

theorem art448_plan_content_open_breach_iff (c : Art448PlanContentCase) :
    art448PlanContentOpen.expected c = .established ↔
      (c.safeUtilizationClassParcel = .established ∧
        c.departmentWithinScope = .established ∧
        c.planFormulated = .established) ∧
        (c.agronomicControlOrAlternativePlanting = .negated ∨
          c.periodicJointMonitoringAndEvaluation = .negated ∨
          c.technicalGuidanceAndTraining = .negated) := by
  change art448ContentOpenBreach c = .established ↔ _
  unfold art448ContentOpenBreach art448ContentScope
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_and3_established_iff, fs_and3_eq_negated_iff]

@[legal_auxiliary "用于呈现第448条第2款第（四）项两种内容读法分歧的同一事实场景"]
private def safePlanMissingOtherMeasureCase : Art448PlanContentCase where
  safeUtilizationClassParcel := .established
  departmentWithinScope := .established
  planFormulated := .established
  agronomicControlOrAlternativePlanting := .established
  periodicJointMonitoringAndEvaluation := .established
  technicalGuidanceAndTraining := .established
  otherRiskControlMeasures := .negated

/-- 方案已含前三项但未另行采取其他风险管控措施时，独立必选读法成立违反，开放兜底读法不成立。 -/
theorem art448_plan_content_readings_disagree :
    art448PlanContentCumulative.expected safePlanMissingOtherMeasureCase = .established ∧
      art448PlanContentOpen.expected safePlanMissingOtherMeasureCase = .negated := by
  change art448ContentCumulativeBreach safePlanMissingOtherMeasureCase = .established ∧
    art448ContentOpenBreach safePlanMissingOtherMeasureCase = .negated
  simp only [art448ContentCumulativeBreach, art448ContentOpenBreach,
    art448ContentScope, safePlanMissingOtherMeasureCase]
  decide

@[legal_auxiliary "将第448条第2款两种内容读法投影为候选解释"]
private def art448ContentCandidate (id : String)
    (model : LegalModel (Art448PlanContentCase → FactStatus)) :
    Interpretation.Candidate Art448PlanContentCase where
  id := id
  provisionId := "cn_07_001:448:2"
  methods := model.reading.methods
  basis := { kind := .statutoryText, sourceTitle := "中华人民共和国生态环境法典第448条第2款"
             effectiveDate := some 20260815, scopeNote := model.reading.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun c => (model.expected c) = .established

theorem art448_plan_content_readings_disagree_on :
    Interpretation.DisagreeOn (fun _ : Art448PlanContentCase => True)
      (art448ContentCandidate "cumulative" art448PlanContentCumulative).holds
      (art448ContentCandidate "open" art448PlanContentOpen).holds := by
  refine ⟨safePlanMissingOtherMeasureCase, trivial, Or.inl ⟨?_, ?_⟩⟩
  · change art448ContentCumulativeBreach safePlanMissingOtherMeasureCase = .established
    simp only [art448ContentCumulativeBreach, art448ContentScope,
      safePlanMissingOtherMeasureCase]
    decide
  · change ¬ (art448ContentOpenBreach safePlanMissingOtherMeasureCase = .established)
    simp only [art448ContentOpenBreach, art448ContentScope,
      safePlanMissingOtherMeasureCase]
    decide

/-! ## 第 449 条：严格管控类农用地风险管控措施及鼓励政策 -/

@[legal_source] def art449p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 449, "1"⟩
  quotation := "对严格管控类农用地地块，地方人民政府农业农村主管部门、林业草原主管部门应当在各自职责范围内采取下列风险管控措施：\n（一）提出划定特定农产品禁止生产区域的建议，报本级人民政府批准后实施；\n（二）按照规定开展土壤和农产品协同监测与评价；\n（三）对农民、农民专业合作社及其他农业生产经营主体进行技术指导和培训；\n（四）其他风险管控措施。"

@[legal_model] structure Art449StrictControlCase where
  strictControlClassParcel : FactStatus
  departmentWithinScope : FactStatus
  prohibitedProductionAreaProposalSubmitted : FactStatus
  prohibitedProductionAreaApproved : FactStatus
  prohibitedProductionAreaImplemented : FactStatus
  coordinatedMonitoringConducted : FactStatus
  technicalGuidanceAndTrainingCompleted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art449ControlScope (c : Art449StrictControlCase) : FactStatus :=
  c.strictControlClassParcel.and c.departmentWithinScope

@[legal_model] def art449ProposalBreach (c : Art449StrictControlCase) : FactStatus :=
  (art449ControlScope c).and c.prohibitedProductionAreaProposalSubmitted.not

@[legal_model] def art449ImplementationTrigger (c : Art449StrictControlCase) : FactStatus :=
  ((art449ControlScope c).and c.prohibitedProductionAreaProposalSubmitted).and
    c.prohibitedProductionAreaApproved

@[legal_model] def art449ImplementationBreach (c : Art449StrictControlCase) : FactStatus :=
  (art449ImplementationTrigger c).and c.prohibitedProductionAreaImplemented.not

@[legal_model] def art449MonitoringBreach (c : Art449StrictControlCase) : FactStatus :=
  (art449ControlScope c).and c.coordinatedMonitoringConducted.not

@[legal_model] def art449GuidanceBreach (c : Art449StrictControlCase) : FactStatus :=
  (art449ControlScope c).and c.technicalGuidanceAndTrainingCompleted.not

@[legal_model] structure Art449StrictControlOutcome where
  proposalBreach : FactStatus
  implementationBreach : FactStatus
  monitoringBreach : FactStatus
  guidanceBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art449StrictControl :
    LegalModel (Art449StrictControlCase → Art449StrictControlOutcome) :=
  ⟨{ source := art449p1
     methods := [.literal, .systematic]
     conclusion := "对严格管控类农用地地块，地方人民政府农业农村、林业草原主管部门在各自职责范围内应提出划定特定农产品禁止生产区域的建议并报本级人民政府批准后实施，按规定开展土壤和农产品协同监测与评价，并对农民、农民专业合作社及其他农业生产经营主体进行技术指导和培训；未提出建议、经批准后未实施、未按规定监测评价或未开展技术指导培训的，分别构成相应违反。第（四）项“其他风险管控措施”另由并列读法模型处理。"
     scopeNote := "仅判断第 1 款第（一）至（三）项风险管控措施义务；第（四）项“其他风险管控措施”的独立必选与开放兜底两种读法另行并列建模，不在本模型内择一。不判断严格管控类分类认定、禁止生产区域范围、监测评价频次或技术指导培训形式；第 2 款鼓励与政策支持未编码为个别强制义务。"
     assumptions := ["第（一）项以提出建议并报本级人民政府批准为前置；本级人民政府未批准时，实施义务不先行触发。", "是否属于严格管控类农用地、主体是否在各自职责范围内由外部核定。"]
     externalFacts := ["是否属于严格管控类农用地地块、主体是否在法定职责范围内、是否提出划定特定农产品禁止生产区域的建议、是否报本级人民政府批准、批准后是否实施、是否按规定开展协同监测与评价、是否进行技术指导和培训。"] },
   fun c => ⟨art449ProposalBreach c, art449ImplementationBreach c,
     art449MonitoringBreach c, art449GuidanceBreach c⟩⟩

theorem art449_proposal_breach_iff (c : Art449StrictControlCase) :
    (art449StrictControl.expected c).proposalBreach = .established ↔
      c.strictControlClassParcel = .established ∧
        c.departmentWithinScope = .established ∧
        c.prohibitedProductionAreaProposalSubmitted = .negated := by
  change art449ProposalBreach c = .established ↔ _
  unfold art449ProposalBreach art449ControlScope
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem art449_implementation_breach_iff (c : Art449StrictControlCase) :
    (art449StrictControl.expected c).implementationBreach = .established ↔
      c.strictControlClassParcel = .established ∧
        c.departmentWithinScope = .established ∧
        c.prohibitedProductionAreaProposalSubmitted = .established ∧
        c.prohibitedProductionAreaApproved = .established ∧
        c.prohibitedProductionAreaImplemented = .negated := by
  change art449ImplementationBreach c = .established ↔ _
  unfold art449ImplementationBreach art449ImplementationTrigger art449ControlScope
  rw [fs_and5_established_iff, fs_not_eq_established_iff]

theorem art449_monitoring_breach_iff (c : Art449StrictControlCase) :
    (art449StrictControl.expected c).monitoringBreach = .established ↔
      c.strictControlClassParcel = .established ∧
        c.departmentWithinScope = .established ∧
        c.coordinatedMonitoringConducted = .negated := by
  change art449MonitoringBreach c = .established ↔ _
  unfold art449MonitoringBreach art449ControlScope
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem art449_guidance_breach_iff (c : Art449StrictControlCase) :
    (art449StrictControl.expected c).guidanceBreach = .established ↔
      c.strictControlClassParcel = .established ∧
        c.departmentWithinScope = .established ∧
        c.technicalGuidanceAndTrainingCompleted = .negated := by
  change art449GuidanceBreach c = .established ↔ _
  unfold art449GuidanceBreach art449ControlScope
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 本级人民政府是否批准未核定时，禁止生产区域实施义务违反保持未定。 -/
theorem art449_unknown_approval (c : Art449StrictControlCase)
    (hclass : c.strictControlClassParcel = .established)
    (hdept : c.departmentWithinScope = .established)
    (hproposal : c.prohibitedProductionAreaProposalSubmitted = .established)
    (happroval : c.prohibitedProductionAreaApproved = .undetermined)
    (himpl : c.prohibitedProductionAreaImplemented = .negated) :
    (art449StrictControl.expected c).implementationBreach = .undetermined := by
  change art449ImplementationBreach c = .undetermined
  simp only [art449ImplementationBreach, art449ImplementationTrigger,
    art449ControlScope, hclass, hdept, hproposal, happroval, himpl]
  decide

@[legal_model] structure Art449OtherMeasureCase where
  strictControlClassParcel : FactStatus
  departmentWithinScope : FactStatus
  otherRiskControlMeasuresAdopted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art449OtherMeasureScope (c : Art449OtherMeasureCase) : FactStatus :=
  c.strictControlClassParcel.and c.departmentWithinScope

@[legal_model] def art449OtherMeasureCumulativeBreach
    (c : Art449OtherMeasureCase) : FactStatus :=
  (art449OtherMeasureScope c).and c.otherRiskControlMeasuresAdopted.not

@[legal_model] def art449OtherMeasureOpenBreach
    (c : Art449OtherMeasureCase) : FactStatus :=
  (art449OtherMeasureScope c).and FactStatus.negated

@[legal_model] def art449OtherMeasureCumulative :
    LegalModel (Art449OtherMeasureCase → FactStatus) :=
  ⟨{ source := art449p1
     methods := [.literal, .systematic]
     conclusion := "第（四）项“其他风险管控措施”为与前三项并列的独立必选内容；严格管控类农用地主体在职责范围内未另行采取其他风险管控措施的，构成本项违反。"
     scopeNote := "本模型为第 1 款第（四）项的并列读法之一：将“其他风险管控措施”理解为独立必选内容。与将其理解为开放式兜底的第 449 条 open 读法并列待法学复核，不自行认定其中一种为唯一正确解释。不判断何种措施属于“其他风险管控措施”及其数量、技术标准。"
     assumptions := ["以严格管控类农用地且主体在各自职责范围内为前提。", "将第（四）项作为独立必选内容；未另行采取其他措施的，本读法认定本项违反。"]
     externalFacts := ["是否属于严格管控类农用地地块、主体是否在法定职责范围内、是否另行采取其他风险管控措施。"] },
   art449OtherMeasureCumulativeBreach⟩

@[legal_model] def art449OtherMeasureOpen :
    LegalModel (Art449OtherMeasureCase → FactStatus) :=
  ⟨{ source := art449p1
     methods := [.literal, .systematic]
     conclusion := "第（四）项“其他风险管控措施”为开放式兜底，不属于须另行具备的独立必选内容；未另行采取其他风险管控措施本身不成立本项违反。"
     scopeNote := "本模型为第 1 款第（四）项的并列读法之一：将“其他风险管控措施”理解为开放式兜底而非独立必选内容。与要求独立必选内容的第 449 条 cumulative 读法并列待法学复核，不自行认定其中一种为唯一正确解释。不判断何种措施属于“其他风险管控措施”。"
     assumptions := ["将第（四）项视为开放兜底，不将其缺失单独解释为违反。"]
     externalFacts := ["是否属于严格管控类农用地地块、主体是否在法定职责范围内。"] },
   art449OtherMeasureOpenBreach⟩

theorem art449_other_measure_cumulative_breach_iff (c : Art449OtherMeasureCase) :
    art449OtherMeasureCumulative.expected c = .established ↔
      c.strictControlClassParcel = .established ∧
        c.departmentWithinScope = .established ∧
        c.otherRiskControlMeasuresAdopted = .negated := by
  change art449OtherMeasureCumulativeBreach c = .established ↔ _
  unfold art449OtherMeasureCumulativeBreach art449OtherMeasureScope
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 开放式兜底读法下，未另行采取其他风险管控措施本身不成立独立违反。 -/
theorem art449_other_measure_open_not_breach (c : Art449OtherMeasureCase) :
    art449OtherMeasureOpen.expected c = .negated := by
  change art449OtherMeasureOpenBreach c = .negated
  unfold art449OtherMeasureOpenBreach
  exact fs_and_negated_right _

@[legal_auxiliary "用于呈现第449条第1款第（四）项两种读法分歧的同一事实场景"]
private def strictControlMissingOtherMeasureCase : Art449OtherMeasureCase where
  strictControlClassParcel := .established
  departmentWithinScope := .established
  otherRiskControlMeasuresAdopted := .negated

/-- 未另行采取其他风险管控措施时，独立必选读法成立违反，开放兜底读法不成立。 -/
theorem art449_other_measure_readings_disagree :
    art449OtherMeasureCumulative.expected strictControlMissingOtherMeasureCase = .established ∧
      art449OtherMeasureOpen.expected strictControlMissingOtherMeasureCase = .negated := by
  change art449OtherMeasureCumulativeBreach strictControlMissingOtherMeasureCase = .established ∧
    art449OtherMeasureOpenBreach strictControlMissingOtherMeasureCase = .negated
  simp only [art449OtherMeasureCumulativeBreach, art449OtherMeasureOpenBreach,
    art449OtherMeasureScope, strictControlMissingOtherMeasureCase]
  decide

@[legal_auxiliary "将第449条第1款第（四）项两种读法投影为候选解释"]
private def art449OtherMeasureCandidate (id : String)
    (model : LegalModel (Art449OtherMeasureCase → FactStatus)) :
    Interpretation.Candidate Art449OtherMeasureCase where
  id := id
  provisionId := "cn_07_001:449:1"
  methods := model.reading.methods
  basis := { kind := .statutoryText, sourceTitle := "中华人民共和国生态环境法典第449条第1款"
             effectiveDate := some 20260815, scopeNote := model.reading.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun c => (model.expected c) = .established

theorem art449_other_measure_readings_disagree_on :
    Interpretation.DisagreeOn (fun _ : Art449OtherMeasureCase => True)
      (art449OtherMeasureCandidate "cumulative" art449OtherMeasureCumulative).holds
      (art449OtherMeasureCandidate "open" art449OtherMeasureOpen).holds := by
  refine ⟨strictControlMissingOtherMeasureCase, trivial, Or.inl ⟨?_, ?_⟩⟩
  · change art449OtherMeasureCumulativeBreach strictControlMissingOtherMeasureCase =
      .established
    simp only [art449OtherMeasureCumulativeBreach, art449OtherMeasureScope,
      strictControlMissingOtherMeasureCase]
    decide
  · change ¬ (art449OtherMeasureOpenBreach strictControlMissingOtherMeasureCase =
      .established)
    simp only [art449OtherMeasureOpenBreach, art449OtherMeasureScope,
      strictControlMissingOtherMeasureCase]
    decide

/-! ## 第 450 条：农用地土壤污染影响地下水、饮用水水源安全时的防治方案 -/

@[legal_source] def art450 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 450, "1"⟩
  quotation := "安全利用类和严格管控类农用地地块的土壤污染影响或者可能影响地下水、饮用水水源安全的，地方人民政府生态环境主管部门会同农业农村、林业草原等有关部门制定防治污染的方案，并采取相应的措施。"

@[legal_model] structure Art450GroundwaterCase where
  safeUtilizationClassParcel : FactStatus
  strictControlClassParcel : FactStatus
  actuallyAffectsGroundwaterOrDrinkingWaterSafety : FactStatus
  mayAffectGroundwaterOrDrinkingWaterSafety : FactStatus
  statutoryEcologyDeptWithRelevantDepartments : FactStatus
  preventionPlanFormulated : FactStatus
  correspondingMeasuresTaken : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art450ClassTrigger (c : Art450GroundwaterCase) : FactStatus :=
  c.safeUtilizationClassParcel.or c.strictControlClassParcel

@[legal_model] def art450ImpactTrigger (c : Art450GroundwaterCase) : FactStatus :=
  c.actuallyAffectsGroundwaterOrDrinkingWaterSafety.or
    c.mayAffectGroundwaterOrDrinkingWaterSafety

@[legal_model] def art450Trigger (c : Art450GroundwaterCase) : FactStatus :=
  (art450ClassTrigger c).and (art450ImpactTrigger c)

@[legal_model] def art450PlanBreach (c : Art450GroundwaterCase) : FactStatus :=
  ((art450Trigger c).and c.statutoryEcologyDeptWithRelevantDepartments).and
    c.preventionPlanFormulated.not

@[legal_model] def art450MeasuresBreach (c : Art450GroundwaterCase) : FactStatus :=
  ((art450Trigger c).and c.statutoryEcologyDeptWithRelevantDepartments).and
    c.correspondingMeasuresTaken.not

@[legal_model] structure Art450GroundwaterOutcome where
  classTrigger : FactStatus
  impactTrigger : FactStatus
  planBreach : FactStatus
  measuresBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art450Model :
    LegalModel (Art450GroundwaterCase → Art450GroundwaterOutcome) :=
  ⟨{ source := art450
     methods := [.literal, .systematic]
     conclusion := "安全利用类或者严格管控类农用地地块的土壤污染实际影响或者可能影响地下水、饮用水水源安全时，地方人民政府生态环境主管部门会同农业农村、林业草原等有关部门制定防治污染方案并采取相应措施；未制定方案或者未采取相应措施的，分别构成违反。"
     scopeNote := "仅判断本款两类农用地、实际影响或者可能影响、法定共同主管部门、防治污染方案制定与相应措施义务；不判断地下水、饮用水水源安全标准、影响程度、方案内容或措施充分性，也不判断农业农村、林业草原等有关部门的具体组成。"
     assumptions := ["“影响或者可能影响”按实际影响与可能影响择一即可触发；二者均未核定时不推定触发。", "“会同农业农村、林业草原等有关部门”以生态环境主管部门会同相关部门的聚合主体事实表示。"]
     externalFacts := ["是否属于安全利用类或者严格管控类农用地地块、土壤污染是否实际影响或者可能影响地下水或饮用水水源安全、主体是否为地方人民政府生态环境主管部门会同有关部门、是否制定防治污染方案、是否采取相应措施。"] },
   fun c => ⟨art450ClassTrigger c, art450ImpactTrigger c,
     art450PlanBreach c, art450MeasuresBreach c⟩⟩

theorem art450_class_trigger_iff (c : Art450GroundwaterCase) :
    (art450Model.expected c).classTrigger = .established ↔
      c.safeUtilizationClassParcel = .established ∨
        c.strictControlClassParcel = .established := by
  change art450ClassTrigger c = .established ↔ _
  unfold art450ClassTrigger
  rw [fs_or_eq_established_iff]

theorem art450_impact_trigger_iff (c : Art450GroundwaterCase) :
    (art450Model.expected c).impactTrigger = .established ↔
      c.actuallyAffectsGroundwaterOrDrinkingWaterSafety = .established ∨
        c.mayAffectGroundwaterOrDrinkingWaterSafety = .established := by
  change art450ImpactTrigger c = .established ↔ _
  unfold art450ImpactTrigger
  rw [fs_or_eq_established_iff]

theorem art450_plan_breach_iff (c : Art450GroundwaterCase) :
    (art450Model.expected c).planBreach = .established ↔
      art450ClassTrigger c = .established ∧
        art450ImpactTrigger c = .established ∧
        c.statutoryEcologyDeptWithRelevantDepartments = .established ∧
        c.preventionPlanFormulated = .negated := by
  change art450PlanBreach c = .established ↔ _
  unfold art450PlanBreach art450Trigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art450_measures_breach_iff (c : Art450GroundwaterCase) :
    (art450Model.expected c).measuresBreach = .established ↔
      art450ClassTrigger c = .established ∧
        art450ImpactTrigger c = .established ∧
        c.statutoryEcologyDeptWithRelevantDepartments = .established ∧
        c.correspondingMeasuresTaken = .negated := by
  change art450MeasuresBreach c = .established ↔ _
  unfold art450MeasuresBreach art450Trigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 是否可能影响地下水、饮用水水源安全未核定时，方案与措施违反均保持未定。 -/
theorem art450_unknown_impact (c : Art450GroundwaterCase)
    (hclass : art450ClassTrigger c = .established)
    (hactual : c.actuallyAffectsGroundwaterOrDrinkingWaterSafety = .negated)
    (hmay : c.mayAffectGroundwaterOrDrinkingWaterSafety = .undetermined)
    (hauthority : c.statutoryEcologyDeptWithRelevantDepartments = .established)
    (hplan : c.preventionPlanFormulated = .negated)
    (hmeasures : c.correspondingMeasuresTaken = .negated) :
    (art450Model.expected c).planBreach = .undetermined ∧
      (art450Model.expected c).measuresBreach = .undetermined := by
  change art450PlanBreach c = .undetermined ∧ art450MeasuresBreach c = .undetermined
  simp only [art450PlanBreach, art450MeasuresBreach, art450Trigger, art450ImpactTrigger,
    hclass, hactual, hmay, hauthority, hplan, hmeasures]
  decide

/-- 实际影响与可能影响均被否定时，不触发本款方案与措施义务。 -/
theorem art450_no_impact_no_duty (c : Art450GroundwaterCase)
    (hactual : c.actuallyAffectsGroundwaterOrDrinkingWaterSafety = .negated)
    (hmay : c.mayAffectGroundwaterOrDrinkingWaterSafety = .negated) :
    (art450Model.expected c).planBreach = .negated ∧
      (art450Model.expected c).measuresBreach = .negated := by
  have himpact : art450ImpactTrigger c = .negated := by
    change c.actuallyAffectsGroundwaterOrDrinkingWaterSafety.or
      c.mayAffectGroundwaterOrDrinkingWaterSafety = .negated
    rw [hactual, hmay]
    rfl
  change art450PlanBreach c = .negated ∧ art450MeasuresBreach c = .negated
  simp only [art450PlanBreach, art450MeasuresBreach, art450Trigger, himpact,
    fs_and_negated_right, fs_and_negated_left]
  decide

/-! ## 第 451 条：安全利用类、严格管控类农用地责任人的风险管控与报告义务 -/

@[legal_source] def art451 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 451, "1"⟩
  quotation := "对安全利用类和严格管控类农用地地块，土壤污染责任人应当按照国家规定以及土壤污染风险评估报告的要求，采取相应的风险管控措施，并定期向地方人民政府农业农村主管部门、林业草原主管部门报告。"

@[legal_model] structure Art451RiskControlCase where
  safeUtilizationClassParcel : FactStatus
  strictControlClassParcel : FactStatus
  responsiblePerson : FactStatus
  riskControlMeasuresTaken : FactStatus
  measuresConformToStateRulesAndRiskReport : FactStatus
  periodicReportMade : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art451ClassTrigger (c : Art451RiskControlCase) : FactStatus :=
  c.safeUtilizationClassParcel.or c.strictControlClassParcel

@[legal_model] def art451SubjectScope (c : Art451RiskControlCase) : FactStatus :=
  (art451ClassTrigger c).and c.responsiblePerson

@[legal_model] def art451MeasuresCompliant (c : Art451RiskControlCase) : FactStatus :=
  c.riskControlMeasuresTaken.and c.measuresConformToStateRulesAndRiskReport

@[legal_model] def art451RiskControlBreach (c : Art451RiskControlCase) : FactStatus :=
  (art451SubjectScope c).and (art451MeasuresCompliant c).not

@[legal_model] def art451ReportingBreach (c : Art451RiskControlCase) : FactStatus :=
  (art451SubjectScope c).and c.periodicReportMade.not

@[legal_model] structure Art451RiskControlOutcome where
  classTrigger : FactStatus
  riskControlBreach : FactStatus
  reportingBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art451Model :
    LegalModel (Art451RiskControlCase → Art451RiskControlOutcome) :=
  ⟨{ source := art451
     methods := [.literal, .systematic]
     conclusion := "对安全利用类和严格管控类农用地地块，土壤污染责任人应按国家规定以及土壤污染风险评估报告的要求采取相应风险管控措施，并定期向地方人民政府农业农村、林业草原主管部门报告；未按要求采取措施或者未定期报告的，分别构成违反。"
     scopeNote := "仅判断本款责任人风险管控措施义务与定期报告义务；不判断责任人认定、国家规定与风险评估报告的具体要求、报告周期或报告形式。"
     assumptions := ["“按照……要求”以采取措施且符合国家规定与风险评估报告要求的合成事实表示。", "“定期报告”以是否已作定期报告的聚合事实表示，不自行设定报告期限。"]
     externalFacts := ["是否属于安全利用类或者严格管控类农用地地块、是否为土壤污染责任人、是否采取风险管控措施、措施是否符合国家规定及风险评估报告要求、是否定期报告。"] },
   fun c => ⟨art451ClassTrigger c, art451RiskControlBreach c,
     art451ReportingBreach c⟩⟩

theorem art451_class_trigger_iff (c : Art451RiskControlCase) :
    (art451Model.expected c).classTrigger = .established ↔
      c.safeUtilizationClassParcel = .established ∨
        c.strictControlClassParcel = .established := by
  change art451ClassTrigger c = .established ↔ _
  unfold art451ClassTrigger
  rw [fs_or_eq_established_iff]

theorem art451_risk_control_breach_iff (c : Art451RiskControlCase) :
    (art451Model.expected c).riskControlBreach = .established ↔
      (art451ClassTrigger c = .established ∧ c.responsiblePerson = .established) ∧
        (c.riskControlMeasuresTaken = .negated ∨
          c.measuresConformToStateRulesAndRiskReport = .negated) := by
  change art451RiskControlBreach c = .established ↔ _
  unfold art451RiskControlBreach art451MeasuresCompliant art451SubjectScope
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff, fs_and_eq_negated_iff]

theorem art451_reporting_breach_iff (c : Art451RiskControlCase) :
    (art451Model.expected c).reportingBreach = .established ↔
      art451ClassTrigger c = .established ∧
        c.responsiblePerson = .established ∧
        c.periodicReportMade = .negated := by
  change art451ReportingBreach c = .established ↔ _
  unfold art451ReportingBreach art451SubjectScope
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 措施是否符合国家规定及风险评估报告要求未核定时，风险管控违反保持未定。 -/
theorem art451_unknown_measures (c : Art451RiskControlCase)
    (hclass : art451ClassTrigger c = .established)
    (hresponsible : c.responsiblePerson = .established)
    (h_taken : c.riskControlMeasuresTaken = .undetermined)
    (hconform : c.measuresConformToStateRulesAndRiskReport = .established) :
    (art451Model.expected c).riskControlBreach = .undetermined := by
  change art451RiskControlBreach c = .undetermined
  simp only [art451RiskControlBreach, art451MeasuresCompliant, art451SubjectScope,
    hclass, hresponsible, h_taken, hconform]
  decide

/-! ## 第 453 条：建设用地土壤污染风险管控和修复名录的制定、公开与更新 -/

@[legal_source] def art453p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 453, "2"⟩
  quotation := "建设用地土壤污染风险管控和修复名录由省级人民政府生态环境主管部门会同自然资源等有关部门制定，按照规定向社会公开，并根据风险管控、修复情况适时更新。"

@[legal_model] structure Art453ConstructionListCase where
  provincialEcologyDeptWithRelevantDepts : FactStatus
  listFormulated : FactStatus
  disclosedToSocietyAsRequired : FactStatus
  riskControlRemediationChanged : FactStatus
  updatedTimely : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art453FormulationBreach (c : Art453ConstructionListCase) : FactStatus :=
  c.provincialEcologyDeptWithRelevantDepts.and c.listFormulated.not

@[legal_model] def art453DisclosureBreach (c : Art453ConstructionListCase) : FactStatus :=
  (c.provincialEcologyDeptWithRelevantDepts.and c.listFormulated).and
    c.disclosedToSocietyAsRequired.not

@[legal_model] def art453UpdateBreach (c : Art453ConstructionListCase) : FactStatus :=
  (((c.provincialEcologyDeptWithRelevantDepts.and c.listFormulated).and
      c.riskControlRemediationChanged).and c.updatedTimely.not)

@[legal_model] structure Art453ConstructionListOutcome where
  formulationBreach : FactStatus
  disclosureBreach : FactStatus
  updateBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art453ConstructionList :
    LegalModel (Art453ConstructionListCase → Art453ConstructionListOutcome) :=
  ⟨{ source := art453p2
     methods := [.literal, .systematic]
     conclusion := "建设用地土壤污染风险管控和修复名录由省级人民政府生态环境主管部门会同自然资源等有关部门制定，按规定向社会公开，并根据风险管控、修复情况适时更新；未制定、未按规定公开或者应更新而未及时更新分别构成相应违反。"
     scopeNote := "仅判断第 2 款名录制定、公开与更新义务；第 1 款名录制度宣示不单独编码为私人义务。不判断名录制定程序、公开渠道与期限、“适时”更新的具体时限、更新内容或名录内容实体正确性。"
     assumptions := ["更新义务以风险管控、修复情况发生变化且需要更新为触发事实；未发生该情况时不推定未更新违法。", "公开与更新义务以名录已制定为前提，未制定时报制定违反而不重复以公开、更新违反归责。"]
     externalFacts := ["主体是否为省级人民政府生态环境主管部门会同自然资源等有关部门、是否制定名录、是否按规定向社会公开、风险管控修复情况是否发生变化、是否适时更新。"] },
   fun c => ⟨art453FormulationBreach c, art453DisclosureBreach c,
     art453UpdateBreach c⟩⟩

theorem art453_formulation_breach_iff (c : Art453ConstructionListCase) :
    (art453ConstructionList.expected c).formulationBreach = .established ↔
      c.provincialEcologyDeptWithRelevantDepts = .established ∧
        c.listFormulated = .negated := by
  change art453FormulationBreach c = .established ↔ _
  unfold art453FormulationBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem art453_disclosure_breach_iff (c : Art453ConstructionListCase) :
    (art453ConstructionList.expected c).disclosureBreach = .established ↔
      c.provincialEcologyDeptWithRelevantDepts = .established ∧
        c.listFormulated = .established ∧
        c.disclosedToSocietyAsRequired = .negated := by
  change art453DisclosureBreach c = .established ↔ _
  unfold art453DisclosureBreach
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem art453_update_breach_iff (c : Art453ConstructionListCase) :
    (art453ConstructionList.expected c).updateBreach = .established ↔
      c.provincialEcologyDeptWithRelevantDepts = .established ∧
        c.listFormulated = .established ∧
        c.riskControlRemediationChanged = .established ∧
        c.updatedTimely = .negated := by
  change art453UpdateBreach c = .established ↔ _
  unfold art453UpdateBreach
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 名录是否已制定未核定时，制定、公开与更新违反均保持未定。 -/
theorem art453_unknown_list_status (c : Art453ConstructionListCase)
    (hauthority : c.provincialEcologyDeptWithRelevantDepts = .established)
    (hlist : c.listFormulated = .undetermined)
    (hdisclosed : c.disclosedToSocietyAsRequired = .negated)
    (hchanged : c.riskControlRemediationChanged = .established)
    (hupdated : c.updatedTimely = .negated) :
    (art453ConstructionList.expected c).formulationBreach = .undetermined ∧
      (art453ConstructionList.expected c).disclosureBreach = .undetermined ∧
      (art453ConstructionList.expected c).updateBreach = .undetermined := by
  change art453FormulationBreach c = .undetermined ∧
    art453DisclosureBreach c = .undetermined ∧
    art453UpdateBreach c = .undetermined
  simp only [art453FormulationBreach, art453DisclosureBreach, art453UpdateBreach,
    hauthority, hlist, hdisclosed, hchanged, hupdated]
  decide

/-- 风险管控、修复情况未发生变化时，不成立未及时更新违反。 -/
theorem art453_no_change_no_update_breach (c : Art453ConstructionListCase)
    (hchanged : c.riskControlRemediationChanged = .negated) :
    (art453ConstructionList.expected c).updateBreach = .negated := by
  change art453UpdateBreach c = .negated
  simp only [art453UpdateBreach, hchanged, fs_and_negated_right, fs_and_negated_left]

/-! ## 第 454 条：建设用地土壤污染状况调查的责令、用途变更前调查与报告评审 -/

@[legal_source] def art454p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 454, "1"⟩
  quotation := "对土壤污染状况普查、详查和监测、现场检查表明有土壤污染风险的建设用地地块，地方人民政府生态环境主管部门应当要求土地使用权人按照规定进行土壤污染状况调查。"

@[legal_model] structure Art454RiskRequirementCase where
  constructionLandParcel : FactStatus
  riskShownByStatutoryProcess : FactStatus
  localEcologyDept : FactStatus
  requiredHolderToInvestigate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art454RiskTrigger (c : Art454RiskRequirementCase) : FactStatus :=
  c.constructionLandParcel.and c.riskShownByStatutoryProcess

@[legal_model] def art454RiskRequirementBreach
    (c : Art454RiskRequirementCase) : FactStatus :=
  ((art454RiskTrigger c).and c.localEcologyDept).and
    c.requiredHolderToInvestigate.not

@[legal_model] structure Art454RiskRequirementOutcome where
  trigger : FactStatus
  requirementBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art454RiskRequirement :
    LegalModel (Art454RiskRequirementCase → Art454RiskRequirementOutcome) :=
  ⟨{ source := art454p1
     methods := [.literal, .systematic]
     conclusion := "土壤污染状况普查、详查和监测、现场检查表明有土壤污染风险的建设用地地块，地方人民政府生态环境主管部门应当要求土地使用权人按规定进行土壤污染状况调查；未提出要求的构成违反。"
     scopeNote := "仅判断第 1 款地方人民政府生态环境主管部门要求土地使用权人调查的公权力义务；不判断普查、详查、监测、现场检查的具体程序、风险标准或土地使用权人接到要求后的调查责任。"
     assumptions := ["四类法定信息渠道任一表明有污染风险，以聚合事实表示。", "本款直接义务落在生态环境主管部门的“要求”行为；土地使用权人的调查义务由第 2 款及主管部门要求另行触发。"]
     externalFacts := ["是否属于建设用地地块、是否由普查、详查、监测或现场检查表明有土壤污染风险、主体是否为地方人民政府生态环境主管部门、是否要求土地使用权人调查。"] },
   fun c => ⟨art454RiskTrigger c, art454RiskRequirementBreach c⟩⟩

theorem art454_risk_trigger_iff (c : Art454RiskRequirementCase) :
    (art454RiskRequirement.expected c).trigger = .established ↔
      c.constructionLandParcel = .established ∧
        c.riskShownByStatutoryProcess = .established := by
  change art454RiskTrigger c = .established ↔ _
  unfold art454RiskTrigger
  rw [FactStatus.and_eq_established_iff]

theorem art454_risk_requirement_breach_iff (c : Art454RiskRequirementCase) :
    (art454RiskRequirement.expected c).requirementBreach = .established ↔
      c.constructionLandParcel = .established ∧
        c.riskShownByStatutoryProcess = .established ∧
        c.localEcologyDept = .established ∧
        c.requiredHolderToInvestigate = .negated := by
  change art454RiskRequirementBreach c = .established ↔ _
  unfold art454RiskRequirementBreach art454RiskTrigger
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 是否有土壤污染风险未核定时，责令调查义务违反保持未定。 -/
theorem art454_unknown_risk_requirement (c : Art454RiskRequirementCase)
    (hland : c.constructionLandParcel = .established)
    (hrisk : c.riskShownByStatutoryProcess = .undetermined)
    (heco : c.localEcologyDept = .established)
    (hreq : c.requiredHolderToInvestigate = .negated) :
    (art454RiskRequirement.expected c).requirementBreach = .undetermined := by
  change art454RiskRequirementBreach c = .undetermined
  simp only [art454RiskRequirementBreach, art454RiskTrigger,
    hland, hrisk, heco, hreq]
  decide

@[legal_source] def art454p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 454, "2"⟩
  quotation := "用途变更为居住、公共管理与公共服务用地的，变更前应当按照规定进行土壤污染状况调查。土壤污染状况调查应当在省、自治区、直辖市确定的时限前完成。"

@[legal_model] structure Art454UseChangeCase where
  useChangeToResidentialOrPublicService : FactStatus
  investigationCompletedBeforeChange : FactStatus
  investigationCompletedBeforeProvincialDeadline : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art454BeforeChangeBreach (c : Art454UseChangeCase) : FactStatus :=
  c.useChangeToResidentialOrPublicService.and c.investigationCompletedBeforeChange.not

@[legal_model] def art454ProvincialDeadlineBreach
    (c : Art454UseChangeCase) : FactStatus :=
  c.useChangeToResidentialOrPublicService.and
    c.investigationCompletedBeforeProvincialDeadline.not

@[legal_model] structure Art454UseChangeOutcome where
  beforeChangeBreach : FactStatus
  provincialDeadlineBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art454UseChange :
    LegalModel (Art454UseChangeCase → Art454UseChangeOutcome) :=
  ⟨{ source := art454p2
     methods := [.literal, .systematic]
     conclusion := "用途变更为居住、公共管理与公共服务用地的，变更前应当按规定进行土壤污染状况调查，并在省、自治区、直辖市确定的时限前完成；未在变更前完成或者未在省级时限前完成分别构成相应违反。"
     scopeNote := "仅判断第 2 款用途变更前的调查义务与省级时限前完成义务。本模型将“土壤污染状况调查应当在省、自治区、直辖市确定的时限前完成”限于本款用途变更调查；该句是否同时适用于第 1 款风险触发调查，留待法学复核。不判断用途变更审批、调查程序或省级时限的具体日期。"
     assumptions := ["用途变更完成前是否已调查与省级时限前是否已完成调查分别作为两项义务事实；两项可同时成立违反。", "不将省级时限具体天数硬编码，由外部时限核定。"]
     externalFacts := ["用途是否变更为居住、公共管理与公共服务用地、变更前是否完成土壤污染状况调查、是否在省、自治区、直辖市确定的时限前完成调查。"] },
   fun c => ⟨art454BeforeChangeBreach c, art454ProvincialDeadlineBreach c⟩⟩

theorem art454_before_change_breach_iff (c : Art454UseChangeCase) :
    (art454UseChange.expected c).beforeChangeBreach = .established ↔
      c.useChangeToResidentialOrPublicService = .established ∧
        c.investigationCompletedBeforeChange = .negated := by
  change art454BeforeChangeBreach c = .established ↔ _
  unfold art454BeforeChangeBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem art454_provincial_deadline_breach_iff (c : Art454UseChangeCase) :
    (art454UseChange.expected c).provincialDeadlineBreach = .established ↔
      c.useChangeToResidentialOrPublicService = .established ∧
        c.investigationCompletedBeforeProvincialDeadline = .negated := by
  change art454ProvincialDeadlineBreach c = .established ↔ _
  unfold art454ProvincialDeadlineBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- 是否在省级时限前完成调查未核定时，时限违反保持未定。 -/
theorem art454_unknown_provincial_deadline (c : Art454UseChangeCase)
    (hchange : c.useChangeToResidentialOrPublicService = .established)
    (hdeadline : c.investigationCompletedBeforeProvincialDeadline = .undetermined) :
    (art454UseChange.expected c).provincialDeadlineBreach = .undetermined := by
  change art454ProvincialDeadlineBreach c = .undetermined
  simp only [art454ProvincialDeadlineBreach, hchange, hdeadline]
  decide

/-- 未发生本款用途变更时，变更前调查与省级时限违反均不成立。 -/
theorem art454_no_use_change_no_duty (c : Art454UseChangeCase)
    (hchange : c.useChangeToResidentialOrPublicService = .negated) :
    (art454UseChange.expected c).beforeChangeBreach = .negated ∧
      (art454UseChange.expected c).provincialDeadlineBreach = .negated := by
  change art454BeforeChangeBreach c = .negated ∧
    art454ProvincialDeadlineBreach c = .negated
  simp only [art454BeforeChangeBreach, art454ProvincialDeadlineBreach, hchange,
    fs_and_negated_left]
  decide

@[legal_source] def art454p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 454, "3"⟩
  quotation := "前两款规定的土壤污染状况调查报告应当报送地方人民政府生态环境主管部门，由地方人民政府生态环境主管部门会同自然资源主管部门组织评审。"

@[legal_model] structure Art454ReportReviewCase where
  investigationReportRequired : FactStatus
  reportSubmittedToLocalEcologyDept : FactStatus
  localEcologyDeptWithNaturalResources : FactStatus
  reviewOrganized : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art454ReportSubmissionBreach
    (c : Art454ReportReviewCase) : FactStatus :=
  c.investigationReportRequired.and c.reportSubmittedToLocalEcologyDept.not

@[legal_model] def art454ReportReviewBreach
    (c : Art454ReportReviewCase) : FactStatus :=
  ((c.investigationReportRequired.and c.reportSubmittedToLocalEcologyDept).and
      c.localEcologyDeptWithNaturalResources).and c.reviewOrganized.not

@[legal_model] structure Art454ReportReviewOutcome where
  submissionBreach : FactStatus
  reviewBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art454ReportReview :
    LegalModel (Art454ReportReviewCase → Art454ReportReviewOutcome) :=
  ⟨{ source := art454p3
     methods := [.literal, .systematic]
     conclusion := "前两款规定的土壤污染状况调查报告应当报送地方人民政府生态环境主管部门，并由其会同自然资源主管部门组织评审；未报送或者报告报送后未组织评审的，分别构成相应违反。"
     scopeNote := "仅判断第 3 款调查报告报送义务与生态环境主管部门会同自然资源主管部门组织评审义务；不判断报送主体、报送期限、评审程序、评审结论或评审未通过的处理。"
     assumptions := ["评审义务以调查报告已报送并应适用前两款为前提；报告未报送的，以报送违反归责，不重复以未评审归责。"]
     externalFacts := ["是否属于前两款规定的土壤污染状况调查报告、报告是否报送地方人民政府生态环境主管部门、组织评审主体是否为生态环境主管部门会同自然资源主管部门、是否组织评审。"] },
   fun c => ⟨art454ReportSubmissionBreach c, art454ReportReviewBreach c⟩⟩

theorem art454_report_submission_breach_iff (c : Art454ReportReviewCase) :
    (art454ReportReview.expected c).submissionBreach = .established ↔
      c.investigationReportRequired = .established ∧
        c.reportSubmittedToLocalEcologyDept = .negated := by
  change art454ReportSubmissionBreach c = .established ↔ _
  unfold art454ReportSubmissionBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem art454_report_review_breach_iff (c : Art454ReportReviewCase) :
    (art454ReportReview.expected c).reviewBreach = .established ↔
      c.investigationReportRequired = .established ∧
        c.reportSubmittedToLocalEcologyDept = .established ∧
        c.localEcologyDeptWithNaturalResources = .established ∧
        c.reviewOrganized = .negated := by
  change art454ReportReviewBreach c = .established ↔ _
  unfold art454ReportReviewBreach
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 报告是否报送未核定时，报送与评审违反均保持未定。 -/
theorem art454_unknown_report_submission (c : Art454ReportReviewCase)
    (hreq : c.investigationReportRequired = .established)
    (hsubmitted : c.reportSubmittedToLocalEcologyDept = .undetermined)
    (hauthority : c.localEcologyDeptWithNaturalResources = .established)
    (hreview : c.reviewOrganized = .negated) :
    (art454ReportReview.expected c).submissionBreach = .undetermined ∧
      (art454ReportReview.expected c).reviewBreach = .undetermined := by
  change art454ReportSubmissionBreach c = .undetermined ∧
    art454ReportReviewBreach c = .undetermined
  simp only [art454ReportSubmissionBreach, art454ReportReviewBreach,
    hreq, hsubmitted, hauthority, hreview]
  decide

/-! ## 第 455 条：超标建设用地的风险评估与报告报送义务 -/

@[legal_source] def art455 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 455, "1"⟩
  quotation := "对土壤污染状况调查报告评审表明污染物含量超过土壤污染风险管控标准的建设用地地块，土壤污染责任人、土地使用权人应当按照国务院生态环境主管部门的规定进行土壤污染风险评估，并将土壤污染风险评估报告报送省级人民政府生态环境主管部门。"

@[legal_model] structure Art455RiskAssessmentCase where
  reviewShowsExceedsRiskControlStandard : FactStatus
  soilPollutionResponsiblePerson : FactStatus
  landUseRightHolder : FactStatus
  responsiblePersonAssessmentConductedPerRules : FactStatus
  responsiblePersonReportSubmitted : FactStatus
  landHolderAssessmentConductedPerRules : FactStatus
  landHolderReportSubmitted : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art455ResponsibleAssessmentBreach
    (c : Art455RiskAssessmentCase) : FactStatus :=
  (c.reviewShowsExceedsRiskControlStandard.and c.soilPollutionResponsiblePerson).and
    c.responsiblePersonAssessmentConductedPerRules.not

@[legal_model] def art455ResponsibleReportBreach
    (c : Art455RiskAssessmentCase) : FactStatus :=
  (((c.reviewShowsExceedsRiskControlStandard.and c.soilPollutionResponsiblePerson).and
      c.responsiblePersonAssessmentConductedPerRules).and
      c.responsiblePersonReportSubmitted.not)

@[legal_model] def art455LandHolderAssessmentBreach
    (c : Art455RiskAssessmentCase) : FactStatus :=
  (c.reviewShowsExceedsRiskControlStandard.and c.landUseRightHolder).and
    c.landHolderAssessmentConductedPerRules.not

@[legal_model] def art455LandHolderReportBreach
    (c : Art455RiskAssessmentCase) : FactStatus :=
  (((c.reviewShowsExceedsRiskControlStandard.and c.landUseRightHolder).and
      c.landHolderAssessmentConductedPerRules).and
      c.landHolderReportSubmitted.not)

@[legal_model] structure Art455RiskAssessmentOutcome where
  responsibleAssessmentBreach : FactStatus
  responsibleReportBreach : FactStatus
  landHolderAssessmentBreach : FactStatus
  landHolderReportBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art455RiskAssessment :
    LegalModel (Art455RiskAssessmentCase → Art455RiskAssessmentOutcome) :=
  ⟨{ source := art455
     methods := [.literal, .systematic]
     conclusion := "调查报告评审表明污染物含量超过土壤污染风险管控标准的建设用地地块，土壤污染责任人和土地使用权人应分别按国务院生态环境主管部门规定进行土壤污染风险评估，并将风险评估报告报送省级人民政府生态环境主管部门；责任人或者使用权人未评估、未报送报告的，分别构成相应违反。"
     scopeNote := "仅判断第 455 条土壤污染责任人与土地使用权人各自的评估义务及报告报送义务；不判断二者之间内部责任分担、责任人认定、风险评估技术规范、报告报送方式或省级主管部门受理程序。"
     assumptions := ["按原文并列主体，土壤污染责任人与土地使用权人各自独立承担评估与报送义务；未将两者设为择一关系，也未以责任人存在排除土地使用权人义务。", "报告报送义务以已完成评估为前提，未评估的以评估违反归责，不重复以未报送归责。"]
     externalFacts := ["调查报告评审是否表明污染物含量超过土壤污染风险管控标准、是否为土壤污染责任人或者土地使用权人、是否按国务院生态环境主管部门规定进行评估、是否将风险评估报告报送省级人民政府生态环境主管部门。"] },
   fun c => ⟨art455ResponsibleAssessmentBreach c, art455ResponsibleReportBreach c,
     art455LandHolderAssessmentBreach c, art455LandHolderReportBreach c⟩⟩

theorem art455_responsible_assessment_breach_iff (c : Art455RiskAssessmentCase) :
    (art455RiskAssessment.expected c).responsibleAssessmentBreach = .established ↔
      c.reviewShowsExceedsRiskControlStandard = .established ∧
        c.soilPollutionResponsiblePerson = .established ∧
        c.responsiblePersonAssessmentConductedPerRules = .negated := by
  change art455ResponsibleAssessmentBreach c = .established ↔ _
  unfold art455ResponsibleAssessmentBreach
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem art455_responsible_report_breach_iff (c : Art455RiskAssessmentCase) :
    (art455RiskAssessment.expected c).responsibleReportBreach = .established ↔
      c.reviewShowsExceedsRiskControlStandard = .established ∧
        c.soilPollutionResponsiblePerson = .established ∧
        c.responsiblePersonAssessmentConductedPerRules = .established ∧
        c.responsiblePersonReportSubmitted = .negated := by
  change art455ResponsibleReportBreach c = .established ↔ _
  unfold art455ResponsibleReportBreach
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art455_land_holder_assessment_breach_iff (c : Art455RiskAssessmentCase) :
    (art455RiskAssessment.expected c).landHolderAssessmentBreach = .established ↔
      c.reviewShowsExceedsRiskControlStandard = .established ∧
        c.landUseRightHolder = .established ∧
        c.landHolderAssessmentConductedPerRules = .negated := by
  change art455LandHolderAssessmentBreach c = .established ↔ _
  unfold art455LandHolderAssessmentBreach
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem art455_land_holder_report_breach_iff (c : Art455RiskAssessmentCase) :
    (art455RiskAssessment.expected c).landHolderReportBreach = .established ↔
      c.reviewShowsExceedsRiskControlStandard = .established ∧
        c.landUseRightHolder = .established ∧
        c.landHolderAssessmentConductedPerRules = .established ∧
        c.landHolderReportSubmitted = .negated := by
  change art455LandHolderReportBreach c = .established ↔ _
  unfold art455LandHolderReportBreach
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

/-- 评审是否表明超过风险管控标准未核定时，双方评估与报告违反均保持未定。 -/
theorem art455_unknown_exceedance (c : Art455RiskAssessmentCase)
    (hexceed : c.reviewShowsExceedsRiskControlStandard = .undetermined)
    (hresponsible : c.soilPollutionResponsiblePerson = .established)
    (hholder : c.landUseRightHolder = .established)
    (hrespAssess : c.responsiblePersonAssessmentConductedPerRules = .undetermined)
    (hrespReport : c.responsiblePersonReportSubmitted = .negated)
    (hholderAssess : c.landHolderAssessmentConductedPerRules = .undetermined)
    (hholderReport : c.landHolderReportSubmitted = .negated) :
    (art455RiskAssessment.expected c).responsibleAssessmentBreach = .undetermined ∧
      (art455RiskAssessment.expected c).responsibleReportBreach = .undetermined ∧
      (art455RiskAssessment.expected c).landHolderAssessmentBreach = .undetermined ∧
      (art455RiskAssessment.expected c).landHolderReportBreach = .undetermined := by
  change art455ResponsibleAssessmentBreach c = .undetermined ∧
    art455ResponsibleReportBreach c = .undetermined ∧
    art455LandHolderAssessmentBreach c = .undetermined ∧
    art455LandHolderReportBreach c = .undetermined
  simp only [art455ResponsibleAssessmentBreach, art455ResponsibleReportBreach,
    art455LandHolderAssessmentBreach, art455LandHolderReportBreach,
    hexceed, hresponsible, hholder, hrespAssess, hrespReport,
    hholderAssess, hholderReport]
  decide

/-! ## 第 456 条：风险评估报告评审、名录纳入与名录内用途禁止 -/

@[legal_source] def art456p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 456, "1"⟩
  quotation := "省级人民政府生态环境主管部门会同自然资源等有关部门按照国务院生态环境主管部门的规定，对土壤污染风险评估报告组织评审，及时将需要实施风险管控、修复的地块纳入建设用地土壤污染风险管控和修复名录，并定期向国务院生态环境主管部门、自然资源主管部门报告。"

@[legal_model] structure Art456ListManagementCase where
  provincialEcologyDeptWithRelevantDepts : FactStatus
  riskAssessmentReportSubmitted : FactStatus
  reviewOrganized : FactStatus
  parcelNeedsRiskControlOrRemediation : FactStatus
  includedInListTimely : FactStatus
  periodicReportingDue : FactStatus
  periodicReportToStateCouncilDeptsMade : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art456ReviewBreach (c : Art456ListManagementCase) : FactStatus :=
  ((c.provincialEcologyDeptWithRelevantDepts.and
      c.riskAssessmentReportSubmitted).and c.reviewOrganized.not)

@[legal_model] def art456ListInclusionBreach
    (c : Art456ListManagementCase) : FactStatus :=
  ((c.provincialEcologyDeptWithRelevantDepts.and
      c.parcelNeedsRiskControlOrRemediation).and c.includedInListTimely.not)

@[legal_model] def art456PeriodicReportBreach
    (c : Art456ListManagementCase) : FactStatus :=
  ((c.provincialEcologyDeptWithRelevantDepts.and c.periodicReportingDue).and
    c.periodicReportToStateCouncilDeptsMade.not)

@[legal_model] structure Art456ListManagementOutcome where
  reviewBreach : FactStatus
  listInclusionBreach : FactStatus
  periodicReportBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art456ListManagement :
    LegalModel (Art456ListManagementCase → Art456ListManagementOutcome) :=
  ⟨{ source := art456p1
     methods := [.literal, .systematic]
     conclusion := "省级人民政府生态环境主管部门会同自然资源等有关部门按国务院生态环境主管部门规定组织风险评估报告评审，及时将需要实施风险管控、修复的地块纳入名录，并定期向国务院生态环境主管部门、自然资源主管部门报告；未组织评审、应纳入而未及时纳入、应定期报告而未报告分别构成相应违反。"
     scopeNote := "仅判断第 1 款省级主管部门组织评审、及时纳入名录与定期报告义务；不判断评审程序、评审结论、“及时”与“定期”的具体期限、名录纳入实体标准或报告内容。"
     assumptions := ["评审义务以风险评估报告已报送为前提；名录纳入义务以地块确需风险管控或修复为前提；定期报告义务以报告期届至为前提。", "“及时”以是否在应予期限内纳入的聚合事实表示，不自行设定天数。"]
     externalFacts := ["主体是否为省级人民政府生态环境主管部门会同自然资源等有关部门、风险评估报告是否报送、是否组织评审、地块是否需要风险管控或修复、是否及时纳入名录、定期报告期是否届至、是否向国务院生态环境主管部门和自然资源主管部门报告。"] },
   fun c => ⟨art456ReviewBreach c, art456ListInclusionBreach c,
     art456PeriodicReportBreach c⟩⟩

theorem art456_review_breach_iff (c : Art456ListManagementCase) :
    (art456ListManagement.expected c).reviewBreach = .established ↔
      c.provincialEcologyDeptWithRelevantDepts = .established ∧
        c.riskAssessmentReportSubmitted = .established ∧
        c.reviewOrganized = .negated := by
  change art456ReviewBreach c = .established ↔ _
  unfold art456ReviewBreach
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem art456_list_inclusion_breach_iff (c : Art456ListManagementCase) :
    (art456ListManagement.expected c).listInclusionBreach = .established ↔
      c.provincialEcologyDeptWithRelevantDepts = .established ∧
        c.parcelNeedsRiskControlOrRemediation = .established ∧
        c.includedInListTimely = .negated := by
  change art456ListInclusionBreach c = .established ↔ _
  unfold art456ListInclusionBreach
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

theorem art456_periodic_report_breach_iff (c : Art456ListManagementCase) :
    (art456ListManagement.expected c).periodicReportBreach = .established ↔
      c.provincialEcologyDeptWithRelevantDepts = .established ∧
        c.periodicReportingDue = .established ∧
        c.periodicReportToStateCouncilDeptsMade = .negated := by
  change art456PeriodicReportBreach c = .established ↔ _
  unfold art456PeriodicReportBreach
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 地块是否需要风险管控、修复未核定时，名录纳入违反保持未定。 -/
theorem art456_unknown_list_need (c : Art456ListManagementCase)
    (hauthority : c.provincialEcologyDeptWithRelevantDepts = .established)
    (hneed : c.parcelNeedsRiskControlOrRemediation = .undetermined)
    (hincluded : c.includedInListTimely = .negated) :
    (art456ListManagement.expected c).listInclusionBreach = .undetermined := by
  change art456ListInclusionBreach c = .undetermined
  simp only [art456ListInclusionBreach, hauthority, hneed, hincluded]
  decide

/-- 地块不需要实施风险管控、修复时，不成立未纳入名录违反。 -/
theorem art456_no_list_need_no_inclusion_breach (c : Art456ListManagementCase)
    (hneed : c.parcelNeedsRiskControlOrRemediation = .negated) :
    (art456ListManagement.expected c).listInclusionBreach = .negated := by
  change art456ListInclusionBreach c = .negated
  simp only [art456ListInclusionBreach, hneed, fs_and_negated_right,
    fs_and_negated_left]

@[legal_source] def art456p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 456, "2"⟩
  quotation := "列入建设用地土壤污染风险管控和修复名录的地块，不得作为居住、公共管理与公共服务用地。具体管理办法由省、自治区、直辖市制定。"

@[legal_model] structure Art456ListedUseCase where
  parcelInList : FactStatus
  usedAsResidentialOrPublicServiceLand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art456ListedUseBan (c : Art456ListedUseCase) : FactStatus :=
  c.parcelInList.and c.usedAsResidentialOrPublicServiceLand

@[legal_model] def art456ListedUseModel :
    LegalModel (Art456ListedUseCase → FactStatus) :=
  ⟨{ source := art456p2
     methods := [.literal, .systematic]
     conclusion := "列入建设用地土壤污染风险管控和修复名录的地块不得作为居住、公共管理与公共服务用地；地块已列入且被作为该类用地使用的，落入禁止。"
     scopeNote := "仅判断第 2 款前句名录内地块作为居住、公共管理与公共服务用地的禁止；第 2 款后句省级具体管理办法制定授权未编码为个别强制义务，不判断用地审批、规划许可或实际使用行为的行政认定。"
     assumptions := ["以地块已列入名录且实际作为居住、公共管理与公共服务用地使用为两项独立事实。"]
     externalFacts := ["地块是否列入建设用地土壤污染风险管控和修复名录、是否作为居住或者公共管理与公共服务用地使用。"] },
   art456ListedUseBan⟩

theorem art456_listed_use_ban_iff (c : Art456ListedUseCase) :
    art456ListedUseModel.expected c = .established ↔
      c.parcelInList = .established ∧
        c.usedAsResidentialOrPublicServiceLand = .established := by
  change art456ListedUseBan c = .established ↔ _
  unfold art456ListedUseBan
  rw [FactStatus.and_eq_established_iff]

/-- 地块是否列入名录未核定时，用途禁止保持未定。 -/
theorem art456_unknown_list_status_use (c : Art456ListedUseCase)
    (hlist : c.parcelInList = .undetermined)
    (hused : c.usedAsResidentialOrPublicServiceLand = .established) :
    art456ListedUseModel.expected c = .undetermined := by
  change art456ListedUseBan c = .undetermined
  unfold art456ListedUseBan
  rw [hlist, hused]
  decide

/-- 地块未列入名录时，不落入本款用途禁止。 -/
theorem art456_unlisted_use_not_banned (c : Art456ListedUseCase)
    (hlist : c.parcelInList = .negated) :
    art456ListedUseModel.expected c = .negated := by
  change art456ListedUseBan c = .negated
  unfold art456ListedUseBan
  rw [hlist]
  exact fs_and_negated_left _

/-! ## 第 457 条：名录内建设用地责任人的风险管控与报告义务 -/

@[legal_source] def art457 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 457, "1"⟩
  quotation := "对建设用地土壤污染风险管控和修复名录中的地块，土壤污染责任人应当按照国家规定以及土壤污染风险评估报告的要求，采取相应的风险管控措施，并定期向地方人民政府生态环境主管部门报告。风险管控措施应当包括地下水污染防治的内容。"

@[legal_model] structure Art457RiskControlCase where
  parcelInList : FactStatus
  responsiblePerson : FactStatus
  riskControlMeasuresTaken : FactStatus
  measuresConformToStateRulesAndRiskReport : FactStatus
  groundwaterPreventionIncluded : FactStatus
  periodicReportMade : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art457Scope (c : Art457RiskControlCase) : FactStatus :=
  c.parcelInList.and c.responsiblePerson

@[legal_model] def art457MeasuresCompliant (c : Art457RiskControlCase) : FactStatus :=
  c.riskControlMeasuresTaken.and c.measuresConformToStateRulesAndRiskReport

@[legal_model] def art457RiskControlBreach (c : Art457RiskControlCase) : FactStatus :=
  (art457Scope c).and (art457MeasuresCompliant c).not

@[legal_model] def art457GroundwaterContentBreach
    (c : Art457RiskControlCase) : FactStatus :=
  ((art457Scope c).and c.riskControlMeasuresTaken).and
    c.groundwaterPreventionIncluded.not

@[legal_model] def art457ReportingBreach (c : Art457RiskControlCase) : FactStatus :=
  (art457Scope c).and c.periodicReportMade.not

@[legal_model] structure Art457RiskControlOutcome where
  riskControlBreach : FactStatus
  groundwaterContentBreach : FactStatus
  reportingBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art457Model :
    LegalModel (Art457RiskControlCase → Art457RiskControlOutcome) :=
  ⟨{ source := art457
     methods := [.literal, .systematic]
     conclusion := "对建设用地土壤污染风险管控和修复名录中的地块，土壤污染责任人应按国家规定以及土壤污染风险评估报告要求采取相应风险管控措施，措施应包括地下水污染防治内容，并定期向地方人民政府生态环境主管部门报告；未按要求采取措施、措施未包括地下水污染防治内容或者未定期报告的，分别构成相应违反。"
     scopeNote := "仅判断第 457 条名录内建设用地责任人风险管控措施义务、地下水污染防治内容要求与定期报告义务；不判断名录纳入程序、责任人认定、国家规定与风险评估报告要求、报告周期或措施技术标准。"
     assumptions := ["地下水污染防治内容要求以已采取风险管控措施为前提；未采取任何措施的，以风险管控措施违反归责，不重复以内容缺失归责。", "“定期报告”以是否已作定期报告的聚合事实表示，不自行设定报告期限。"]
     externalFacts := ["地块是否列入建设用地土壤污染风险管控和修复名录、是否为土壤污染责任人、是否采取风险管控措施、措施是否符合国家规定及风险评估报告要求、措施是否包括地下水污染防治内容、是否定期向地方人民政府生态环境主管部门报告。"] },
   fun c => ⟨art457RiskControlBreach c, art457GroundwaterContentBreach c,
     art457ReportingBreach c⟩⟩

theorem art457_risk_control_breach_iff (c : Art457RiskControlCase) :
    (art457Model.expected c).riskControlBreach = .established ↔
      (c.parcelInList = .established ∧ c.responsiblePerson = .established) ∧
        (c.riskControlMeasuresTaken = .negated ∨
          c.measuresConformToStateRulesAndRiskReport = .negated) := by
  change art457RiskControlBreach c = .established ↔ _
  unfold art457RiskControlBreach art457MeasuresCompliant art457Scope
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff, fs_and_eq_negated_iff]

theorem art457_groundwater_content_breach_iff (c : Art457RiskControlCase) :
    (art457Model.expected c).groundwaterContentBreach = .established ↔
      c.parcelInList = .established ∧
        c.responsiblePerson = .established ∧
        c.riskControlMeasuresTaken = .established ∧
        c.groundwaterPreventionIncluded = .negated := by
  change art457GroundwaterContentBreach c = .established ↔ _
  unfold art457GroundwaterContentBreach art457Scope
  rw [fs_and4_established_iff, fs_not_eq_established_iff]

theorem art457_reporting_breach_iff (c : Art457RiskControlCase) :
    (art457Model.expected c).reportingBreach = .established ↔
      c.parcelInList = .established ∧
        c.responsiblePerson = .established ∧
        c.periodicReportMade = .negated := by
  change art457ReportingBreach c = .established ↔ _
  unfold art457ReportingBreach art457Scope
  rw [fs_and3_established_iff, fs_not_eq_established_iff]

/-- 是否已采取风险管控措施未核定时，风险管控违反保持未定。 -/
theorem art457_unknown_measures (c : Art457RiskControlCase)
    (hlist : c.parcelInList = .established)
    (hresponsible : c.responsiblePerson = .established)
    (htaken : c.riskControlMeasuresTaken = .undetermined)
    (hconform : c.measuresConformToStateRulesAndRiskReport = .established) :
    (art457Model.expected c).riskControlBreach = .undetermined := by
  change art457RiskControlBreach c = .undetermined
  simp only [art457RiskControlBreach, art457MeasuresCompliant, art457Scope,
    hlist, hresponsible, htaken, hconform]
  decide

/-! ## 第 458 条：名录内建设用地风险管控措施的裁量授权 -/

@[legal_source] def art458p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 458, "1"⟩
  quotation := "对建设用地土壤污染风险管控和修复名录中的地块，地方人民政府生态环境主管部门可以根据实际情况采取下列风险管控措施：\n（一）提出划定隔离区域的建议，报本级人民政府批准后实施；\n（二）进行土壤及地下水污染状况监测；\n（三）其他风险管控措施。"

@[legal_model] structure Art458DiscretionaryCase where
  parcelInList : FactStatus
  localEcologyDept : FactStatus
  actualSituationBasis : FactStatus
  anyMeasureTaken : FactStatus
  quarantineZoneImplemented : FactStatus
  approvedBySameLevelGovernment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art458DiscretionaryScope
    (c : Art458DiscretionaryCase) : FactStatus :=
  (c.parcelInList.and c.localEcologyDept).and c.actualSituationBasis

@[legal_model] def art458QuarantineCondition
    (c : Art458DiscretionaryCase) : FactStatus :=
  (art458DiscretionaryScope c).and c.approvedBySameLevelGovernment

@[legal_model] def art458UnauthorizedMeasure
    (c : Art458DiscretionaryCase) : FactStatus :=
  c.anyMeasureTaken.and (art458DiscretionaryScope c).not

@[legal_model] def art458QuarantineImplementationBreach
    (c : Art458DiscretionaryCase) : FactStatus :=
  c.quarantineZoneImplemented.and (art458QuarantineCondition c).not

@[legal_model] structure Art458DiscretionaryOutcome where
  discretionaryScope : FactStatus
  unauthorizedMeasureTaken : FactStatus
  quarantineImplementationBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art458Model :
    LegalModel (Art458DiscretionaryCase → Art458DiscretionaryOutcome) :=
  ⟨{ source := art458p1
     methods := [.literal, .systematic]
     supporting :=
       [⟨art453p2, .relatedProvision,
          "第 453 条第 2 款建立建设用地土壤污染风险管控和修复名录的制定、公开与更新制度；第 458 条针对名录中地块授予地方人民政府生态环境主管部门裁量性风险管控措施权限。"⟩]
     conclusion := "对建设用地土壤污染风险管控和修复名录中的地块，地方人民政府生态环境主管部门可以根据实际情况采取提出划定隔离区域建议并报本级人民政府批准后实施、进行土壤及地下水污染状况监测或者其他风险管控措施；已采取风险管控措施但不具备名录、主体或者实际情况依据的，超出本条授权；划定隔离区域未经本级人民政府批准即实施的，构成程序违反；“可以”不构成应当采取措施的义务，未采取措施本身不成立违反。"
     scopeNote := "仅核对第 458 条公权力裁量授权边界与第（一）项隔离区域实施的批准要件；“可以”不编码为强制义务，未采取任何措施不构成违反。不判断“实际情况”的具体判断标准、隔离区域范围、“其他风险管控措施”范围、监测技术规范或措施必要性审查。"
     assumptions := ["将“根据实际情况”作为裁量权行使的实际情况依据要件；未具备该依据而采取措施的，超出本条授权。", "以实际采取任一风险管控措施作为越权判断触发；未采取措施时不成立越权，也不成立不作为违法。"]
     externalFacts := ["地块是否列入建设用地土壤污染风险管控和修复名录、主体是否为地方人民政府生态环境主管部门、是否根据实际情况、是否采取风险管控措施、是否实施划定隔离区域、是否报本级人民政府批准。"] },
   fun c => ⟨art458DiscretionaryScope c, art458UnauthorizedMeasure c,
     art458QuarantineImplementationBreach c⟩⟩

theorem art458_discretionary_scope_iff (c : Art458DiscretionaryCase) :
    (art458Model.expected c).discretionaryScope = .established ↔
      c.parcelInList = .established ∧
        c.localEcologyDept = .established ∧
        c.actualSituationBasis = .established := by
  change art458DiscretionaryScope c = .established ↔ _
  unfold art458DiscretionaryScope
  rw [fs_and3_established_iff]

theorem art458_quarantine_condition_iff (c : Art458DiscretionaryCase) :
    art458QuarantineCondition c = .established ↔
      c.parcelInList = .established ∧
        c.localEcologyDept = .established ∧
        c.actualSituationBasis = .established ∧
        c.approvedBySameLevelGovernment = .established := by
  unfold art458QuarantineCondition art458DiscretionaryScope
  rw [fs_and4_established_iff]

theorem art458_unauthorized_measure_iff (c : Art458DiscretionaryCase) :
    (art458Model.expected c).unauthorizedMeasureTaken = .established ↔
      c.anyMeasureTaken = .established ∧
        art458DiscretionaryScope c = .negated := by
  change art458UnauthorizedMeasure c = .established ↔ _
  unfold art458UnauthorizedMeasure
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

theorem art458_quarantine_implementation_breach_iff
    (c : Art458DiscretionaryCase) :
    (art458Model.expected c).quarantineImplementationBreach = .established ↔
      c.quarantineZoneImplemented = .established ∧
        art458QuarantineCondition c = .negated := by
  change art458QuarantineImplementationBreach c = .established ↔ _
  unfold art458QuarantineImplementationBreach
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff]

/-- “可以”并非强制义务：未采取任何风险管控措施时不成立越权或程序违反。 -/
theorem art458_no_measure_no_breach (c : Art458DiscretionaryCase)
    (hmeasure : c.anyMeasureTaken = .negated)
    (hquarantine : c.quarantineZoneImplemented = .negated) :
    (art458Model.expected c).unauthorizedMeasureTaken = .negated ∧
      (art458Model.expected c).quarantineImplementationBreach = .negated := by
  change art458UnauthorizedMeasure c = .negated ∧
    art458QuarantineImplementationBreach c = .negated
  simp only [art458UnauthorizedMeasure, art458QuarantineImplementationBreach,
    hmeasure, hquarantine, fs_and_negated_left]
  decide

/-- 是否根据实际情况未核定时，越权采取风险管控措施的状态保持未定。 -/
theorem art458_unknown_situation (c : Art458DiscretionaryCase)
    (hlist : c.parcelInList = .established)
    (heco : c.localEcologyDept = .established)
    (hsituation : c.actualSituationBasis = .undetermined)
    (hmeasure : c.anyMeasureTaken = .established) :
    (art458Model.expected c).unauthorizedMeasureTaken = .undetermined := by
  change art458UnauthorizedMeasure c = .undetermined
  simp only [art458UnauthorizedMeasure, art458DiscretionaryScope,
    hlist, heco, hsituation, hmeasure]
  decide

/-! ## 第 459 条：名录内需要修复地块的修复方案编制、备案与实施 -/

@[legal_source] def art459 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 459, "1"⟩
  quotation := "对建设用地土壤污染风险管控和修复名录中需要实施修复的地块，土壤污染责任人应当结合国土空间规划编制修复方案，报地方人民政府生态环境主管部门备案并实施。修复方案应当包括地下水污染防治的内容。"

@[legal_model] structure Art459RemediationPlanCase where
  parcelInList : FactStatus
  needsRemediation : FactStatus
  responsiblePerson : FactStatus
  planFormulated : FactStatus
  territorialSpatialPlanningConsidered : FactStatus
  planFiledWithLocalEcologyDept : FactStatus
  planImplemented : FactStatus
  groundwaterPreventionIncluded : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art459Scope (c : Art459RemediationPlanCase) : FactStatus :=
  ((c.parcelInList.and c.needsRemediation).and c.responsiblePerson)

@[legal_model] def art459PlanFormulationBreach
    (c : Art459RemediationPlanCase) : FactStatus :=
  (art459Scope c).and
    (c.planFormulated.and c.territorialSpatialPlanningConsidered).not

@[legal_model] def art459PlanFilingBreach (c : Art459RemediationPlanCase) : FactStatus :=
  ((art459Scope c).and c.planFormulated).and c.planFiledWithLocalEcologyDept.not

@[legal_model] def art459PlanImplementationBreach
    (c : Art459RemediationPlanCase) : FactStatus :=
  ((art459Scope c).and c.planFormulated).and c.planImplemented.not

@[legal_model] def art459GroundwaterContentBreach
    (c : Art459RemediationPlanCase) : FactStatus :=
  ((art459Scope c).and c.planFormulated).and c.groundwaterPreventionIncluded.not

@[legal_model] structure Art459RemediationPlanOutcome where
  planFormulationBreach : FactStatus
  planFilingBreach : FactStatus
  planImplementationBreach : FactStatus
  groundwaterContentBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art459Model :
    LegalModel (Art459RemediationPlanCase → Art459RemediationPlanOutcome) :=
  ⟨{ source := art459
     methods := [.literal, .systematic]
     conclusion := "对建设用地土壤污染风险管控和修复名录中需要实施修复的地块，土壤污染责任人应结合国土空间规划编制修复方案，报地方人民政府生态环境主管部门备案并实施，修复方案应包括地下水污染防治内容；未结合国土空间规划编制、未备案、未实施或者方案未包括地下水污染防治内容的，分别构成相应违反。"
     scopeNote := "仅判断名录内需要修复地块责任人的修复方案编制（含结合国土空间规划）、备案、实施与方案地下水污染防治内容义务；不判断国土空间规划的具体要求、备案程序、修复技术标准或修复效果评估（后者由第 460 条及第 452 条第 3 款分别处理）。"
     assumptions := ["备案、实施与地下水污染防治内容义务以修复方案已编制为前提；方案未编制的，以编制违反归责，不重复以未备案、未实施或内容缺失归责。", "“结合国土空间规划”作为方案编制义务的组成部分，与“编制”合并判断。"]
     externalFacts := ["地块是否列入建设用地土壤污染风险管控和修复名录、是否需要实施修复、是否为土壤污染责任人、是否编制修复方案、编制时是否结合国土空间规划、是否报地方人民政府生态环境主管部门备案、是否实施修复方案、方案是否包括地下水污染防治内容。"] },
   fun c => ⟨art459PlanFormulationBreach c, art459PlanFilingBreach c,
     art459PlanImplementationBreach c, art459GroundwaterContentBreach c⟩⟩

theorem art459_plan_formulation_breach_iff (c : Art459RemediationPlanCase) :
    (art459Model.expected c).planFormulationBreach = .established ↔
      (c.parcelInList = .established ∧
        c.needsRemediation = .established ∧
        c.responsiblePerson = .established) ∧
        (c.planFormulated = .negated ∨
          c.territorialSpatialPlanningConsidered = .negated) := by
  change art459PlanFormulationBreach c = .established ↔ _
  unfold art459PlanFormulationBreach art459Scope
  rw [FactStatus.and_eq_established_iff, fs_not_eq_established_iff,
      fs_and3_established_iff, fs_and_eq_negated_iff]

theorem art459_plan_filing_breach_iff (c : Art459RemediationPlanCase) :
    (art459Model.expected c).planFilingBreach = .established ↔
      c.parcelInList = .established ∧
        c.needsRemediation = .established ∧
        c.responsiblePerson = .established ∧
        c.planFormulated = .established ∧
        c.planFiledWithLocalEcologyDept = .negated := by
  change art459PlanFilingBreach c = .established ↔ _
  unfold art459PlanFilingBreach art459Scope
  rw [fs_and5_established_iff, fs_not_eq_established_iff]

theorem art459_plan_implementation_breach_iff (c : Art459RemediationPlanCase) :
    (art459Model.expected c).planImplementationBreach = .established ↔
      c.parcelInList = .established ∧
        c.needsRemediation = .established ∧
        c.responsiblePerson = .established ∧
        c.planFormulated = .established ∧
        c.planImplemented = .negated := by
  change art459PlanImplementationBreach c = .established ↔ _
  unfold art459PlanImplementationBreach art459Scope
  rw [fs_and5_established_iff, fs_not_eq_established_iff]

theorem art459_groundwater_content_breach_iff (c : Art459RemediationPlanCase) :
    (art459Model.expected c).groundwaterContentBreach = .established ↔
      c.parcelInList = .established ∧
        c.needsRemediation = .established ∧
        c.responsiblePerson = .established ∧
        c.planFormulated = .established ∧
        c.groundwaterPreventionIncluded = .negated := by
  change art459GroundwaterContentBreach c = .established ↔ _
  unfold art459GroundwaterContentBreach art459Scope
  rw [fs_and5_established_iff, fs_not_eq_established_iff]

/-- 是否结合国土空间规划未核定时，方案编制违反保持未定。 -/
theorem art459_unknown_spatial_planning (c : Art459RemediationPlanCase)
    (hlist : c.parcelInList = .established)
    (hneeds : c.needsRemediation = .established)
    (hresponsible : c.responsiblePerson = .established)
    (hplan : c.planFormulated = .established)
    (hspatial : c.territorialSpatialPlanningConsidered = .undetermined) :
    (art459Model.expected c).planFormulationBreach = .undetermined := by
  change art459PlanFormulationBreach c = .undetermined
  simp only [art459PlanFormulationBreach, art459Scope,
    hlist, hneeds, hresponsible, hplan, hspatial]
  decide

/-- 地块未列入名录时，本款方案编制、备案、实施与内容义务均不成立违反。 -/
theorem art459_not_in_list_no_duty (c : Art459RemediationPlanCase)
    (hlist : c.parcelInList = .negated) :
    (art459Model.expected c).planFormulationBreach = .negated ∧
      (art459Model.expected c).planFilingBreach = .negated ∧
      (art459Model.expected c).planImplementationBreach = .negated ∧
      (art459Model.expected c).groundwaterContentBreach = .negated := by
  change art459PlanFormulationBreach c = .negated ∧
    art459PlanFilingBreach c = .negated ∧
    art459PlanImplementationBreach c = .negated ∧
    art459GroundwaterContentBreach c = .negated
  simp only [art459PlanFormulationBreach, art459PlanFilingBreach,
    art459PlanImplementationBreach, art459GroundwaterContentBreach,
    art459Scope, hlist, fs_and_negated_left]
  decide

/-! ## 第 460 条：风险管控、修复活动完成后的效果评估与报告备案 -/

@[legal_source] def art460 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 460, "1"⟩
  quotation := "风险管控、修复活动完成后，土壤污染责任人应当另行委托有关单位对风险管控效果、修复效果进行评估，并将效果评估报告报地方人民政府生态环境主管部门备案。"

@[legal_model] structure Art460EvaluationCase where
  riskControlOrRemediationCompleted : FactStatus
  responsiblePerson : FactStatus
  separatelyEntrustedUnit : FactStatus
  evaluationCompleted : FactStatus
  evaluationReportFiled : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art460Scope (c : Art460EvaluationCase) : FactStatus :=
  c.riskControlOrRemediationCompleted.and c.responsiblePerson

@[legal_model] def art460EvaluationCompliant (c : Art460EvaluationCase) : FactStatus :=
  c.separatelyEntrustedUnit.and c.evaluationCompleted

@[legal_model] def art460EvaluationBreach (c : Art460EvaluationCase) : FactStatus :=
  (art460Scope c).and (art460EvaluationCompliant c).not

@[legal_model] def art460FilingBreach (c : Art460EvaluationCase) : FactStatus :=
  ((art460Scope c).and (art460EvaluationCompliant c)).and
    c.evaluationReportFiled.not

@[legal_model] structure Art460EvaluationOutcome where
  evaluationBreach : FactStatus
  filingBreach : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art460Model :
    LegalModel (Art460EvaluationCase → Art460EvaluationOutcome) :=
  ⟨{ source := art460
     methods := [.literal, .systematic]
     conclusion := "风险管控、修复活动完成后，土壤污染责任人应另行委托有关单位对风险管控效果、修复效果进行评估，并将效果评估报告报地方人民政府生态环境主管部门备案；未另行委托评估、未完成评估或者未将效果评估报告备案的，分别构成相应违反。"
     scopeNote := "仅判断第 460 条风险管控、修复活动完成后的另行委托效果评估义务与向地方人民政府生态环境主管部门备案义务；不判断委托单位的资质、评估技术规范、评估结论内容或备案受理程序。农用地情形另由既有 SoilPollution 专题第 452 条第 3 款覆盖，本模型不重复；本条文本未另设名录或农用地限定，模型不额外附加该等前提。"
     assumptions := ["“另行委托有关单位”以是否另行委托独立单位且完成评估的合成事实表示；未另行委托或者未完成评估均视为评估义务违反。", "备案义务以评估已完成为前提；未评估的，以评估违反归责，不重复以未备案归责。"]
     externalFacts := ["风险管控、修复活动是否完成、是否为土壤污染责任人、是否另行委托有关单位、是否完成风险管控效果与修复效果评估、是否将效果评估报告报地方人民政府生态环境主管部门备案。"] },
   fun c => ⟨art460EvaluationBreach c, art460FilingBreach c⟩⟩

theorem art460_evaluation_breach_iff (c : Art460EvaluationCase) :
    (art460Model.expected c).evaluationBreach = .established ↔
      (c.riskControlOrRemediationCompleted = .established ∧
        c.responsiblePerson = .established) ∧
        (c.separatelyEntrustedUnit = .negated ∨
          c.evaluationCompleted = .negated) := by
  change art460EvaluationBreach c = .established ↔ _
  unfold art460EvaluationBreach art460EvaluationCompliant art460Scope
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff, fs_and_eq_negated_iff]

theorem art460_filing_breach_iff (c : Art460EvaluationCase) :
    (art460Model.expected c).filingBreach = .established ↔
      ((c.riskControlOrRemediationCompleted = .established ∧
        c.responsiblePerson = .established) ∧
        (c.separatelyEntrustedUnit = .established ∧
          c.evaluationCompleted = .established)) ∧
        c.evaluationReportFiled = .negated := by
  change art460FilingBreach c = .established ↔ _
  unfold art460FilingBreach art460EvaluationCompliant art460Scope
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      fs_not_eq_established_iff]

/-- 是否完成效果评估未核定时，评估与备案违反均保持未定。 -/
theorem art460_unknown_evaluation (c : Art460EvaluationCase)
    (hcompleted : c.riskControlOrRemediationCompleted = .established)
    (hresponsible : c.responsiblePerson = .established)
    (hentrusted : c.separatelyEntrustedUnit = .established)
    (hevaluation : c.evaluationCompleted = .undetermined)
    (hfiled : c.evaluationReportFiled = .negated) :
    (art460Model.expected c).evaluationBreach = .undetermined ∧
      (art460Model.expected c).filingBreach = .undetermined := by
  change art460EvaluationBreach c = .undetermined ∧
    art460FilingBreach c = .undetermined
  simp only [art460EvaluationBreach, art460FilingBreach, art460EvaluationCompliant,
    art460Scope, hcompleted, hresponsible, hentrusted, hevaluation, hfiled]
  decide

/-- 风险管控、修复活动尚未完成时，评估与备案义务不成立违反。 -/
theorem art460_not_completed_no_duty (c : Art460EvaluationCase)
    (hcompleted : c.riskControlOrRemediationCompleted = .negated) :
    (art460Model.expected c).evaluationBreach = .negated ∧
      (art460Model.expected c).filingBreach = .negated := by
  change art460EvaluationBreach c = .negated ∧ art460FilingBreach c = .negated
  simp only [art460EvaluationBreach, art460FilingBreach, art460Scope,
    hcompleted, fs_and_negated_left]
  decide
