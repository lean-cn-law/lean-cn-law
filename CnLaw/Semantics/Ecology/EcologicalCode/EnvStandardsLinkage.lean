import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation

/-!
# 《中华人民共和国生态环境法典》生态环境质量与排放标准衔接（总则、污染防治编选条）

全国骨架现行文本（`cn_07_001`，2026-08-15 施行）。
逐条原文锚点：`lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
`法律/生态环境法典/第0049条.md`、`第0153条.md` 至 `第0156条.md`、`第0158条.md`。

本模块从总则第 40–60 条中选取具有私人硬义务与明确禁止的第 49 条，并从第 148–159 条
质量、排放标准与总量控制部分选取第 153–156、158 条；已由环境污染防治通则模块覆盖的
第 150–152、157、162–164 条不在此重复，第 102、106、107 条亦不涉及。

条款结构：
- 第 49 条：淘汰严重污染环境、破坏生态的技术、工艺、设备、材料、产品；生产者、进口者、
  销售者、使用者及技术、工艺采用者在规定期限内停止相关活动，被淘汰设备、材料、产品
  不得转让给他人使用。第 1、2 款为制度与目录安排，作为第 3、4 款的背景法源。
- 第 153 条：国务院生态环境主管部门制定国家污染物排放标准；省级人民政府对国家标准
  未作规定项目或已作规定项目制定地方标准（后者须严于国家标准），地方标准应当备案。
- 第 154 条：制定污染物排放标准应当以生态环境质量标准和经济、技术条件为根据，
  反映污染物排放特征、可接受生态环境风险，科学合理确定控制要求。
- 第 155 条：重点污染物排放总量控制指标的国家确定、征求与批准下达程序；省级人民政府
  分解落实并控制或者削减本行政区域总量；具体办法由国务院生态环境主管部门会同有关部门制定。
- 第 156 条：省级人民政府可以对国家确定重点污染物之外的其他重点污染物实行总量控制。
- 第 158 条：对超过重点污染物总量控制指标或者未完成生态环境质量目标的地区，省级以上
  人民政府生态环境主管部门应当暂停审批该地区新增重点污染物排放总量的建设项目环评文件。

建模口径：事实使用 `FactStatus` 三值（证实、否定、未核定），未核定不推定为成立或违法；
“可以”不编码为义务；公权力条款建模为公权力行使边界或程序义务，不转换为私人义务。
法律术语与标准数值、目录范围、经济技术条件、环评文件类别等均由外部核定，本模块不自行
设定数值阈值。第 154 条对“以……为根据”存在两种可接受竞争读法，以并列候选解释呈现，
不以单一读法冒充唯一法定结论。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.EnvStandardsLinkage
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑辅助 -/

@[legal_auxiliary "三值析取成立的通用充要条件"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定成立对应原状态否定的通用充要条件"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值合取否定成立的通用充要条件"]
private theorem and_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取右项否定时结果必为否定"]
private theorem and_negated_right (a : FactStatus) :
    a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值合取左项否定时结果必为否定"]
private theorem and_negated_left (a : FactStatus) :
    FactStatus.negated.and a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值析取右项否定时结果与原项相同"]
private theorem or_negated_right (a : FactStatus) :
    a.or .negated = a := by
  cases a <;> rfl

@[legal_auxiliary "列表三值合取为否定当且仅当存在否定项"]
private theorem all_negated_iff_exists : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by
      constructor
      · intro h; simp [FactStatus.all] at h
      · rintro ⟨_, hx, _⟩; simp at hx
  | x :: xs => by
      simp only [FactStatus.all]
      rw [and_negated_iff]
      constructor
      · rintro (hx | hxs)
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨y, hy, hyneg⟩ := (all_negated_iff_exists xs).mp hxs
          exact ⟨y, by simp [hy], hyneg⟩
      · rintro ⟨y, hy, hyneg⟩
        rcases List.mem_cons.mp hy with rfl | hyxs
        · exact Or.inl hyneg
        · exact Or.inr ((all_negated_iff_exists xs).mpr ⟨y, hyxs, hyneg⟩)

/-! ## 第 49 条：严重污染环境技术、工艺、设备、材料、产品淘汰 -/

@[legal_source] def art49P1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 49, "1"⟩
  quotation := "国家对严重污染环境、破坏生态等的技术、工艺、设备、材料、产品实行淘汰制度。"

@[legal_source] def art49P2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 49, "2"⟩
  quotation := "国务院发展改革部门会同有关部门确定严重污染环境、破坏生态等的技术、工艺、设备、材料、产品淘汰期限，并纳入国家综合性产业政策目录。"

@[legal_source] def art49P3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 49, "3"⟩
  quotation := "生产者、进口者、销售者、使用者应当在规定期限内停止生产、进口、销售、使用列入前款规定目录的设备、材料、产品。技术、工艺的采用者应当在规定期限内停止采用列入前款规定目录的技术、工艺。"

@[legal_source] def art49P4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 49, "4"⟩
  quotation := "被淘汰的设备、材料、产品，不得转让给他人使用。"

/-- 第 49 条第 3 款六类法定停止义务的适用前提与按期停止事实分别核定：
生产、进口、销售、使用列入目录的设备、材料、产品四类，以及采用列入目录的技术、
工艺两类。适用前提包括主体角色、对象属于目录所列且落在相应设备材料产品或技术工艺，
“规定期限”与“列入目录”均由外部核定。 -/
@[legal_model] structure EliminationStopFacts where
  producerDutyApplies : FactStatus
  producerStoppedWithinDeadline : FactStatus
  importerDutyApplies : FactStatus
  importerStoppedWithinDeadline : FactStatus
  sellerDutyApplies : FactStatus
  sellerStoppedWithinDeadline : FactStatus
  userDutyApplies : FactStatus
  userStoppedWithinDeadline : FactStatus
  technologyAdopterDutyApplies : FactStatus
  technologyAdopterStoppedWithinDeadline : FactStatus
  processAdopterDutyApplies : FactStatus
  processAdopterStoppedWithinDeadline : FactStatus

/-- 任一法定停止义务适用而未在规定期限内停止，即成立该款违反。 -/
@[legal_model] def eliminationStopBreach (f : EliminationStopFacts) : FactStatus :=
  (f.producerDutyApplies.and f.producerStoppedWithinDeadline.not).or
    ((f.importerDutyApplies.and f.importerStoppedWithinDeadline.not).or
      ((f.sellerDutyApplies.and f.sellerStoppedWithinDeadline.not).or
        ((f.userDutyApplies.and f.userStoppedWithinDeadline.not).or
          ((f.technologyAdopterDutyApplies.and
              f.technologyAdopterStoppedWithinDeadline.not).or
            (f.processAdopterDutyApplies.and
              f.processAdopterStoppedWithinDeadline.not)))))

@[legal_model] def eliminationStopDuty : LegalModel (EliminationStopFacts → FactStatus) :=
  ⟨{ source := art49P3
     methods := [.literal, .systematic]
     supporting := [
       ⟨art49P1, .relatedProvision, "第 1 款确立对严重污染环境、破坏生态等的技术、工艺、设备、材料、产品实行淘汰制度。"⟩,
       ⟨art49P2, .relatedProvision, "第 2 款规定淘汰期限与目录由国务院发展改革部门会同有关部门确定并纳入国家综合性产业政策目录。"⟩]
     conclusion := "生产者、进口者、销售者、使用者对列入目录的设备、材料、产品，以及技术、工艺的采用者对列入目录的技术、工艺，须在规定期限内停止相应活动；任一法定停止义务适用而未按期停止即构成违反。"
     scopeNote := "仅判断第 3 款停止义务的违反，不判断目录确定程序、处罚或刑事责任；主体角色、对象是否列入目录、是否属于设备材料产品或技术工艺、规定期限及是否按期停止均由外部核定。六类义务按原文字面分别核对，不作相互替代。"
     assumptions := ["六类停止义务适用前提为外部核定事实；目录范围不以本模型自行扩充。"]
     externalFacts := ["生产者、进口者、销售者、使用者身份及其设备、材料、产品是否列入淘汰目录；技术、工艺采用者身份及其技术、工艺是否列入淘汰目录；规定期限及是否在期限内停止。"] },
   eliminationStopBreach⟩

theorem elimination_stop_breach_iff (f : EliminationStopFacts) :
    eliminationStopDuty.expected f = .established ↔
      (f.producerDutyApplies = .established ∧
        f.producerStoppedWithinDeadline = .negated) ∨
      (f.importerDutyApplies = .established ∧
        f.importerStoppedWithinDeadline = .negated) ∨
      (f.sellerDutyApplies = .established ∧
        f.sellerStoppedWithinDeadline = .negated) ∨
      (f.userDutyApplies = .established ∧
        f.userStoppedWithinDeadline = .negated) ∨
      (f.technologyAdopterDutyApplies = .established ∧
        f.technologyAdopterStoppedWithinDeadline = .negated) ∨
      (f.processAdopterDutyApplies = .established ∧
        f.processAdopterStoppedWithinDeadline = .negated) := by
  change eliminationStopBreach f = .established ↔ _
  unfold eliminationStopBreach
  simp only [or_established_iff, FactStatus.and_eq_established_iff, not_established_iff]

theorem elimination_stop_producer_enforced (f : EliminationStopFacts)
    (happly : f.producerDutyApplies = .established)
    (hstop : f.producerStoppedWithinDeadline = .negated) :
    eliminationStopDuty.expected f = .established := by
  rw [elimination_stop_breach_iff]
  exact Or.inl ⟨happly, hstop⟩

theorem elimination_stop_all_stopped_compliant (f : EliminationStopFacts)
    (hp : f.producerStoppedWithinDeadline = .established)
    (hi : f.importerStoppedWithinDeadline = .established)
    (hs : f.sellerStoppedWithinDeadline = .established)
    (hu : f.userStoppedWithinDeadline = .established)
    (ht : f.technologyAdopterStoppedWithinDeadline = .established)
    (hpr : f.processAdopterStoppedWithinDeadline = .established) :
    eliminationStopDuty.expected f = .negated := by
  have hp' : f.producerStoppedWithinDeadline.not = .negated := by rw [hp]; rfl
  have hi' : f.importerStoppedWithinDeadline.not = .negated := by rw [hi]; rfl
  have hs' : f.sellerStoppedWithinDeadline.not = .negated := by rw [hs]; rfl
  have hu' : f.userStoppedWithinDeadline.not = .negated := by rw [hu]; rfl
  have ht' : f.technologyAdopterStoppedWithinDeadline.not = .negated := by rw [ht]; rfl
  have hpr' : f.processAdopterStoppedWithinDeadline.not = .negated := by
    rw [hpr]; rfl
  have h1 : f.producerDutyApplies.and f.producerStoppedWithinDeadline.not =
      .negated := by rw [hp']; exact and_negated_right _
  have h2 : f.importerDutyApplies.and f.importerStoppedWithinDeadline.not =
      .negated := by rw [hi']; exact and_negated_right _
  have h3 : f.sellerDutyApplies.and f.sellerStoppedWithinDeadline.not =
      .negated := by rw [hs']; exact and_negated_right _
  have h4 : f.userDutyApplies.and f.userStoppedWithinDeadline.not =
      .negated := by rw [hu']; exact and_negated_right _
  have h5 : f.technologyAdopterDutyApplies.and
      f.technologyAdopterStoppedWithinDeadline.not = .negated := by
    rw [ht']; exact and_negated_right _
  have h6 : f.processAdopterDutyApplies.and
      f.processAdopterStoppedWithinDeadline.not = .negated := by
    rw [hpr']; exact and_negated_right _
  change eliminationStopBreach f = .negated
  unfold eliminationStopBreach
  rw [h1, h2, h3, h4, h5, h6]
  rfl

theorem elimination_stop_all_inapplicable_compliant (f : EliminationStopFacts)
    (hp : f.producerDutyApplies = .negated)
    (hi : f.importerDutyApplies = .negated)
    (hs : f.sellerDutyApplies = .negated)
    (hu : f.userDutyApplies = .negated)
    (ht : f.technologyAdopterDutyApplies = .negated)
    (hpr : f.processAdopterDutyApplies = .negated) :
    eliminationStopDuty.expected f = .negated := by
  have h1 : f.producerDutyApplies.and f.producerStoppedWithinDeadline.not =
      .negated := by rw [hp]; rfl
  have h2 : f.importerDutyApplies.and f.importerStoppedWithinDeadline.not =
      .negated := by rw [hi]; rfl
  have h3 : f.sellerDutyApplies.and f.sellerStoppedWithinDeadline.not =
      .negated := by rw [hs]; rfl
  have h4 : f.userDutyApplies.and f.userStoppedWithinDeadline.not =
      .negated := by rw [hu]; rfl
  have h5 : f.technologyAdopterDutyApplies.and
      f.technologyAdopterStoppedWithinDeadline.not = .negated := by
    rw [ht]; rfl
  have h6 : f.processAdopterDutyApplies.and
      f.processAdopterStoppedWithinDeadline.not = .negated := by
    rw [hpr]; rfl
  change eliminationStopBreach f = .negated
  unfold eliminationStopBreach
  rw [h1, h2, h3, h4, h5, h6]
  rfl

theorem elimination_stop_producer_unknown (f : EliminationStopFacts)
    (happly : f.producerDutyApplies = .established)
    (hstop : f.producerStoppedWithinDeadline = .undetermined)
    (hi : f.importerDutyApplies = .negated)
    (hs : f.sellerDutyApplies = .negated)
    (hu : f.userDutyApplies = .negated)
    (ht : f.technologyAdopterDutyApplies = .negated)
    (hpr : f.processAdopterDutyApplies = .negated) :
    eliminationStopDuty.expected f = .undetermined := by
  have hstop' : f.producerStoppedWithinDeadline.not = .undetermined := by
    rw [hstop]; rfl
  have h1 : f.producerDutyApplies.and f.producerStoppedWithinDeadline.not =
      .undetermined := by rw [happly, hstop']; rfl
  have h2 : f.importerDutyApplies.and f.importerStoppedWithinDeadline.not =
      .negated := by rw [hi]; rfl
  have h3 : f.sellerDutyApplies.and f.sellerStoppedWithinDeadline.not =
      .negated := by rw [hs]; rfl
  have h4 : f.userDutyApplies.and f.userStoppedWithinDeadline.not =
      .negated := by rw [hu]; rfl
  have h5 : f.technologyAdopterDutyApplies.and
      f.technologyAdopterStoppedWithinDeadline.not = .negated := by
    rw [ht]; rfl
  have h6 : f.processAdopterDutyApplies.and
      f.processAdopterStoppedWithinDeadline.not = .negated := by
    rw [hpr]; rfl
  change eliminationStopBreach f = .undetermined
  unfold eliminationStopBreach
  rw [h1, h2, h3, h4, h5, h6]
  rfl

/-- 第 49 条第 4 款禁止转让被淘汰设备、材料、产品给他人使用：
对象、转让行为、受让主体与他人使用目的四个要件须同时成立。 -/
@[legal_model] structure EliminationTransferFacts where
  eliminatedEquipmentMaterialProduct : FactStatus
  transferred : FactStatus
  toAnotherPerson : FactStatus
  forOtherUse : FactStatus

@[legal_model] def eliminationTransferBreach (f : EliminationTransferFacts) : FactStatus :=
  f.eliminatedEquipmentMaterialProduct.and
    (f.transferred.and (f.toAnotherPerson.and f.forOtherUse))

@[legal_model] def eliminationTransferProhibition :
    LegalModel (EliminationTransferFacts → FactStatus) :=
  ⟨{ source := art49P4
     methods := [.literal, .systematic]
     supporting := [⟨art49P3, .relatedProvision, "第 3 款界定被淘汰设备、材料、产品的停止生产、进口、销售、使用义务；第 4 款禁止其转让给他人使用。"⟩]
     conclusion := "被淘汰的设备、材料、产品，不得转让给他人使用；对象属于被淘汰设备、材料、产品，存在转让行为，受让方为他人且用于他人使用，四个要件同时成立即构成该禁止的违反。"
     scopeNote := "仅判断第 4 款转让禁止，不判断淘汰认定、目录内容或转让合同效力；四个要件同为外部核定事实，任一未核定时保留未定。技术、工艺不在本款明列对象之内，不扩张适用。"
     externalFacts := ["标的物是否属于被淘汰的设备、材料、产品；是否发生转让；受让方是否为他人；转让是否供他人使用。"] },
   eliminationTransferBreach⟩

theorem elimination_transfer_iff (f : EliminationTransferFacts) :
    eliminationTransferProhibition.expected f = .established ↔
      f.eliminatedEquipmentMaterialProduct = .established ∧
        f.transferred = .established ∧ f.toAnotherPerson = .established ∧
          f.forOtherUse = .established := by
  change eliminationTransferBreach f = .established ↔ _
  unfold eliminationTransferBreach
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem elimination_transfer_not_transferred_compliant (f : EliminationTransferFacts)
    (h : f.transferred = .negated) :
    eliminationTransferProhibition.expected f = .negated := by
  change eliminationTransferBreach f = .negated
  unfold eliminationTransferBreach
  have hinner : f.transferred.and (f.toAnotherPerson.and f.forOtherUse) = .negated := by
    simp [h, FactStatus.and]
  rw [hinner]
  exact and_negated_right _

theorem elimination_transfer_not_eliminated_compliant (f : EliminationTransferFacts)
    (h : f.eliminatedEquipmentMaterialProduct = .negated) :
    eliminationTransferProhibition.expected f = .negated := by
  change eliminationTransferBreach f = .negated
  unfold eliminationTransferBreach
  rw [h]
  rfl

theorem elimination_transfer_unknown (f : EliminationTransferFacts)
    (hobj : f.eliminatedEquipmentMaterialProduct = .established)
    (htr : f.transferred = .established)
    (hother : f.toAnotherPerson = .established)
    (huse : f.forOtherUse = .undetermined) :
    eliminationTransferProhibition.expected f = .undetermined := by
  change eliminationTransferBreach f = .undetermined
  unfold eliminationTransferBreach
  rw [hobj, htr, hother, huse]
  rfl

/-! ## 第 153 条：国家与地方污染物排放标准制定及地方标准备案 -/

@[legal_source] def art153P1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 153, "1"⟩
  quotation := "国务院生态环境主管部门制定国家污染物排放标准。"

@[legal_source] def art153P2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 153, "2"⟩
  quotation := "省、自治区、直辖市人民政府对国家污染物排放标准中未作规定的项目，可以制定地方污染物排放标准；对国家污染物排放标准中已作规定的项目，可以制定严于国家污染物排放标准的地方污染物排放标准。地方污染物排放标准应当报国务院生态环境主管部门备案。"

@[legal_model] structure NationalStandardFacts where
  actorIsStateCouncilEcologyDept : FactStatus
  standardIsNational : FactStatus
  standardMade : FactStatus

/-- 非国务院生态环境主管部门制定国家污染物排放标准，越出本条第 1 款的公权力配置。 -/
@[legal_model] def nationalStandardUltraVires (f : NationalStandardFacts) : FactStatus :=
  f.standardMade.and
    (f.standardIsNational.and f.actorIsStateCouncilEcologyDept.not)

@[legal_model] def nationalStandardSetting :
    LegalModel (NationalStandardFacts → FactStatus) :=
  ⟨{ source := art153P1
     methods := [.literal, .systematic]
     conclusion := "国家污染物排放标准由国务院生态环境主管部门制定；非该部门制定国家污染物排放标准，构成本条公权力配置的越权违反。"
     scopeNote := "仅核对第 1 款国家污染物排放标准的制定主体；不将制定职责改写为私人义务，不判断具体标准内容、标准制定程序或标准效力；地方标准另由第 2 款模型处理。"
     assumptions := ["仅在国家污染物排放标准已实际制定的前提下判断制定主体是否越权，不为尚无制定行为者创设时限义务。"]
     externalFacts := ["实际制定主体是否国务院生态环境主管部门；所制定文件是否国家污染物排放标准；是否已实际制定。"] },
   nationalStandardUltraVires⟩

theorem national_standard_ultra_vires_iff (f : NationalStandardFacts) :
    nationalStandardSetting.expected f = .established ↔
      f.standardMade = .established ∧ f.standardIsNational = .established ∧
        f.actorIsStateCouncilEcologyDept = .negated := by
  change nationalStandardUltraVires f = .established ↔ _
  unfold nationalStandardUltraVires
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    not_established_iff]

theorem national_standard_by_ecology_dept_compliant (f : NationalStandardFacts)
    (hactor : f.actorIsStateCouncilEcologyDept = .established) :
    nationalStandardSetting.expected f = .negated := by
  have hnot : f.actorIsStateCouncilEcologyDept.not = .negated := by rw [hactor]; rfl
  have hinner : f.standardIsNational.and f.actorIsStateCouncilEcologyDept.not =
      .negated := by rw [hnot]; exact and_negated_right _
  change nationalStandardUltraVires f = .negated
  unfold nationalStandardUltraVires
  rw [hinner]
  exact and_negated_right _

@[legal_model] structure LocalStandardFacts where
  /-- 制定主体是否为省、自治区、直辖市人民政府。 -/
  isProvincialGovernment : FactStatus
  /-- 国家污染物排放标准对该项目是否已作规定：证实为已规定，否定为未规定。 -/
  nationalStandardPrescribes : FactStatus
  /-- 地方标准是否严于国家污染物排放标准；仅在国家标准已作规定时作为独立要件。 -/
  stricterThanNational : FactStatus
  localStandardMade : FactStatus
  filedWithStateCouncilDept : FactStatus

/-- 地方标准制定权限：主体须为省级人民政府，且项目属国家标准未规定，
或虽已规定但地方标准严于国家标准。 -/
@[legal_model] def localStandardScopeAuthorized (f : LocalStandardFacts) : FactStatus :=
  f.isProvincialGovernment.and
    (f.nationalStandardPrescribes.not.or
      (f.nationalStandardPrescribes.and f.stricterThanNational))

/-- 地方标准制定越权或不符从严要件，以实际制定地方标准为触发。 -/
@[legal_model] def unlawfulLocalStandard (f : LocalStandardFacts) : FactStatus :=
  f.localStandardMade.and (localStandardScopeAuthorized f).not

/-- 地方污染物排放标准应当报国务院生态环境主管部门备案；以实际制定为触发。 -/
@[legal_model] def localStandardFilingBreach (f : LocalStandardFacts) : FactStatus :=
  f.localStandardMade.and f.filedWithStateCouncilDept.not

@[legal_model] def localStandardLawfulness :
    LegalModel (LocalStandardFacts → FactStatus × FactStatus) :=
  ⟨{ source := art153P2
     methods := [.literal, .systematic]
     supporting := [⟨art153P1, .relatedProvision, "第 1 款确定国家污染物排放标准的制定主体，第 2 款以国家标准是否已作规定划分地方标准权限。"⟩]
     conclusion := "省级人民政府仅可在国家标准未规定项目，或国家标准已规定但地方标准严于国家标准时制定地方污染物排放标准；违者成立越权。地方污染物排放标准一经制定，即应向国务院生态环境主管部门备案，未备案成立备案义务违反。"
     scopeNote := "仅核对第 2 款地方标准制定权限与备案义务，不判断标准实体内容、备案受理程序、备案期限或不备案后果；“可以”仅表示有权制定而非应当制定，未制定地方标准不成立违法。项目逐项判断，严于国家标准的比较及标准是否已规定由外部核定。"
     assumptions := ["对已作规定项目，仅将“严于”作为地方标准权限的独立要件；不把相同或更宽的地方标准视为本款授权对象。"]
     externalFacts := ["制定主体是否省、自治区、直辖市人民政府；争议项目是否属于国家污染物排放标准已作规定项目；地方标准是否严于国家标准；是否实际制定地方标准；是否已向国务院生态环境主管部门备案。"] },
   fun f => (unlawfulLocalStandard f, localStandardFilingBreach f)⟩

theorem local_unlawful_iff (f : LocalStandardFacts) :
    (localStandardLawfulness.expected f).1 = .established ↔
      f.localStandardMade = .established ∧
        localStandardScopeAuthorized f = .negated := by
  change unlawfulLocalStandard f = .established ↔ _
  unfold unlawfulLocalStandard
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem local_scope_authorized_iff (f : LocalStandardFacts) :
    localStandardScopeAuthorized f = .established ↔
      f.isProvincialGovernment = .established ∧
        (f.nationalStandardPrescribes = .negated ∨
          (f.nationalStandardPrescribes = .established ∧
            f.stricterThanNational = .established)) := by
  unfold localStandardScopeAuthorized
  rw [FactStatus.and_eq_established_iff, or_established_iff, not_established_iff,
    FactStatus.and_eq_established_iff]

theorem local_unprescribed_provincial_authorized (f : LocalStandardFacts)
    (hprov : f.isProvincialGovernment = .established)
    (hpresc : f.nationalStandardPrescribes = .negated) :
    (localStandardLawfulness.expected f).1 = .negated := by
  have hscope : localStandardScopeAuthorized f = .established := by
    rw [local_scope_authorized_iff]
    exact ⟨hprov, Or.inl hpresc⟩
  have hnot : (localStandardScopeAuthorized f).not = .negated := by
    rw [hscope]; rfl
  change unlawfulLocalStandard f = .negated
  unfold unlawfulLocalStandard
  rw [hnot]
  exact and_negated_right _

theorem local_prescribed_not_stricter_unlawful (f : LocalStandardFacts)
    (hmade : f.localStandardMade = .established)
    (hprov : f.isProvincialGovernment = .established)
    (hpresc : f.nationalStandardPrescribes = .established)
    (hstrict : f.stricterThanNational = .negated) :
    (localStandardLawfulness.expected f).1 = .established := by
  have hscope : localStandardScopeAuthorized f = .negated := by
    have hnotPresc : f.nationalStandardPrescribes.not = .negated := by
      rw [hpresc]; rfl
    have hand : f.nationalStandardPrescribes.and f.stricterThanNational = .negated := by
      rw [hpresc, hstrict]; rfl
    have hor : f.nationalStandardPrescribes.not.or
        (f.nationalStandardPrescribes.and f.stricterThanNational) = .negated := by
      rw [hnotPresc, hand]; rfl
    unfold localStandardScopeAuthorized
    rw [hprov, hor]
    rfl
  rw [local_unlawful_iff]
  exact ⟨hmade, hscope⟩

theorem local_non_provincial_unlawful (f : LocalStandardFacts)
    (hmade : f.localStandardMade = .established)
    (hprov : f.isProvincialGovernment = .negated) :
    (localStandardLawfulness.expected f).1 = .established := by
  have hscope : localStandardScopeAuthorized f = .negated := by
    unfold localStandardScopeAuthorized
    rw [hprov]
    rfl
  rw [local_unlawful_iff]
  exact ⟨hmade, hscope⟩

theorem local_not_made_no_breach (f : LocalStandardFacts)
    (hmade : f.localStandardMade = .negated) :
    (localStandardLawfulness.expected f).1 = .negated ∧
      (localStandardLawfulness.expected f).2 = .negated := by
  constructor
  · change unlawfulLocalStandard f = .negated
    unfold unlawfulLocalStandard
    rw [hmade]
    rfl
  · change localStandardFilingBreach f = .negated
    unfold localStandardFilingBreach
    rw [hmade]
    rfl

theorem local_filing_breach_iff (f : LocalStandardFacts) :
    (localStandardLawfulness.expected f).2 = .established ↔
      f.localStandardMade = .established ∧
        f.filedWithStateCouncilDept = .negated := by
  change localStandardFilingBreach f = .established ↔ _
  unfold localStandardFilingBreach
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem local_filing_breach_even_if_unauthorized (f : LocalStandardFacts)
    (hmade : f.localStandardMade = .established)
    (hnotfiled : f.filedWithStateCouncilDept = .negated) :
    (localStandardLawfulness.expected f).2 = .established := by
  rw [local_filing_breach_iff]
  exact ⟨hmade, hnotfiled⟩

theorem local_filing_compliant (f : LocalStandardFacts)
    (hfiled : f.filedWithStateCouncilDept = .established) :
    (localStandardLawfulness.expected f).2 = .negated := by
  have hnot : f.filedWithStateCouncilDept.not = .negated := by rw [hfiled]; rfl
  change localStandardFilingBreach f = .negated
  unfold localStandardFilingBreach
  rw [hnot]
  exact and_negated_right _

theorem local_made_unknown_filing (f : LocalStandardFacts)
    (hmade : f.localStandardMade = .established)
    (hfiled : f.filedWithStateCouncilDept = .undetermined) :
    (localStandardLawfulness.expected f).2 = .undetermined := by
  change localStandardFilingBreach f = .undetermined
  unfold localStandardFilingBreach
  rw [hmade, hfiled]
  decide

/-! ## 第 154 条：制定污染物排放标准的根据与并列读法 -/

@[legal_source] def art154 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 154, "1"⟩
  quotation := "制定污染物排放标准，应当以生态环境质量标准和经济、技术条件为根据，反映污染物排放特征、可接受生态环境风险，科学合理确定污染物排放控制要求。"

@[legal_model] structure StandardBasisFacts where
  /-- 是否实际处于制定或已完成制定污染物排放标准的情形。 -/
  standardFormulated : FactStatus
  basedOnEcologicalQualityStandard : FactStatus
  basedOnEconomicConditions : FactStatus
  basedOnTechnicalConditions : FactStatus
  consideredEconomicConditions : FactStatus
  consideredTechnicalConditions : FactStatus
  reflectsEmissionCharacteristics : FactStatus
  reflectsAcceptableEcologicalRisk : FactStatus
  scientificallyReasonable : FactStatus

/-- 读法一（并列根据说）：质量标准、经济条件、技术条件、排放特征、可接受风险与科学合理
六项均为独立法定要求，任一项经核定不成立即构成违反。 -/
@[legal_model] def standardBasisCumulativeBreach (f : StandardBasisFacts) : FactStatus :=
  f.standardFormulated.and
    (FactStatus.all [
      f.basedOnEcologicalQualityStandard,
      f.basedOnEconomicConditions,
      f.basedOnTechnicalConditions,
      f.reflectsEmissionCharacteristics,
      f.reflectsAcceptableEcologicalRisk,
      f.scientificallyReasonable]).not

/-- 读法二（质量目标主导与经济技术条件权衡说）：质量标准、排放特征、可接受风险与科学
合理仍为独立要求，但经济、技术条件作为制定根据须经权衡考虑而非独立否决要件。 -/
@[legal_model] def standardBasisBalancingBreach (f : StandardBasisFacts) : FactStatus :=
  f.standardFormulated.and
    (FactStatus.all [
      f.basedOnEcologicalQualityStandard,
      f.consideredEconomicConditions,
      f.consideredTechnicalConditions,
      f.reflectsEmissionCharacteristics,
      f.reflectsAcceptableEcologicalRisk,
      f.scientificallyReasonable]).not

@[legal_model] def standardBasisCumulative :
    LegalModel (StandardBasisFacts → FactStatus) :=
  ⟨{ source := art154
     methods := [.literal, .systematic]
     conclusion := "制定污染物排放标准须同时以生态环境质量标准和经济、技术条件为根据，并反映排放特征与可接受生态环境风险、科学合理确定控制要求；任一法定根据或要求确定不成立，即构成该条义务的违反。"
     scopeNote := "本模型采“以……为根据”为并列独立要件的读法，仅用于呈现该候选读法；是否应与另一种权衡读法并列、以及两种读法的适用关系，尚待法学复核。各根据与要求本身由外部核定，不自行设定标准数值或可行性阈值。"
     assumptions := ["将“和”按并列合取处理，六项均作为独立要求。"]
     externalFacts := ["是否制定污染物排放标准；是否以生态环境质量标准、经济条件、技术条件为根据；是否反映排放特征和可接受生态环境风险；是否科学合理确定控制要求。"] },
   standardBasisCumulativeBreach⟩

@[legal_model] def standardBasisBalancing :
    LegalModel (StandardBasisFacts → FactStatus) :=
  ⟨{ source := art154
     methods := [.literal, .purposive]
     conclusion := "制定污染物排放标准须以生态环境质量标准为根据、反映排放特征和可接受生态环境风险并科学合理确定控制要求，同时须将经济、技术条件纳入根据权衡；经济、技术条件未单独成立不当然构成违反。"
     scopeNote := "本模型采“质量目标主导、经济技术条件权衡”的候选读法，仅用于与并列根据说并列呈现；不代表有待权解释确认，也不免除对经济技术条件的考虑义务。各条件由外部核定。"
     assumptions := ["将“以经济、技术条件为根据”理解为须予权衡考虑，而非独立否决要件。"]
     externalFacts := ["是否制定污染物排放标准；是否以生态环境质量标准为根据；是否已考虑经济、技术条件；是否反映排放特征和可接受生态环境风险；是否科学合理确定控制要求。"] },
   standardBasisBalancingBreach⟩

theorem standard_basis_cumulative_iff (f : StandardBasisFacts) :
    standardBasisCumulative.expected f = .established ↔
      f.standardFormulated = .established ∧
        FactStatus.all [
          f.basedOnEcologicalQualityStandard,
          f.basedOnEconomicConditions,
          f.basedOnTechnicalConditions,
          f.reflectsEmissionCharacteristics,
          f.reflectsAcceptableEcologicalRisk,
          f.scientificallyReasonable] = .negated := by
  change standardBasisCumulativeBreach f = .established ↔ _
  unfold standardBasisCumulativeBreach
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem standard_basis_cumulative_missing_technical (f : StandardBasisFacts)
    (hform : f.standardFormulated = .established)
    (_hquality : f.basedOnEcologicalQualityStandard = .established)
    (_hecon : f.basedOnEconomicConditions = .established)
    (htech : f.basedOnTechnicalConditions = .negated)
    (_hchar : f.reflectsEmissionCharacteristics = .established)
    (_hrisk : f.reflectsAcceptableEcologicalRisk = .established)
    (_hreason : f.scientificallyReasonable = .established) :
    standardBasisCumulative.expected f = .established := by
  rw [standard_basis_cumulative_iff]
  refine ⟨hform, ?_⟩
  have hex : ∃ x ∈ [f.basedOnEcologicalQualityStandard, f.basedOnEconomicConditions,
      f.basedOnTechnicalConditions, f.reflectsEmissionCharacteristics,
      f.reflectsAcceptableEcologicalRisk, f.scientificallyReasonable],
      x = .negated := by
    exact ⟨f.basedOnTechnicalConditions, by simp, htech⟩
  exact (all_negated_iff_exists _).mpr hex

theorem standard_basis_cumulative_compliant (f : StandardBasisFacts)
    (hquality : f.basedOnEcologicalQualityStandard = .established)
    (hecon : f.basedOnEconomicConditions = .established)
    (htech : f.basedOnTechnicalConditions = .established)
    (hchar : f.reflectsEmissionCharacteristics = .established)
    (hrisk : f.reflectsAcceptableEcologicalRisk = .established)
    (hreason : f.scientificallyReasonable = .established) :
    standardBasisCumulative.expected f = .negated := by
  have hall : FactStatus.all [
      f.basedOnEcologicalQualityStandard, f.basedOnEconomicConditions,
      f.basedOnTechnicalConditions, f.reflectsEmissionCharacteristics,
      f.reflectsAcceptableEcologicalRisk, f.scientificallyReasonable] =
      .established := by
    rw [FactStatus.all_eq_established_iff]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hquality
    · exact hecon
    · exact htech
    · exact hchar
    · exact hrisk
    · exact hreason
  have hnot : (FactStatus.all [
      f.basedOnEcologicalQualityStandard, f.basedOnEconomicConditions,
      f.basedOnTechnicalConditions, f.reflectsEmissionCharacteristics,
      f.reflectsAcceptableEcologicalRisk, f.scientificallyReasonable]).not =
      .negated := by rw [hall]; rfl
  change standardBasisCumulativeBreach f = .negated
  unfold standardBasisCumulativeBreach
  rw [hnot]
  exact and_negated_right _

theorem standard_basis_balancing_iff (f : StandardBasisFacts) :
    standardBasisBalancing.expected f = .established ↔
      f.standardFormulated = .established ∧
        FactStatus.all [
          f.basedOnEcologicalQualityStandard,
          f.consideredEconomicConditions,
          f.consideredTechnicalConditions,
          f.reflectsEmissionCharacteristics,
          f.reflectsAcceptableEcologicalRisk,
          f.scientificallyReasonable] = .negated := by
  change standardBasisBalancingBreach f = .established ↔ _
  unfold standardBasisBalancingBreach
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem standard_basis_balancing_quality_missing (f : StandardBasisFacts)
    (hform : f.standardFormulated = .established)
    (hquality : f.basedOnEcologicalQualityStandard = .negated) :
    standardBasisBalancing.expected f = .established := by
  rw [standard_basis_balancing_iff]
  refine ⟨hform, ?_⟩
  have hex : ∃ x ∈ [f.basedOnEcologicalQualityStandard, f.consideredEconomicConditions,
      f.consideredTechnicalConditions, f.reflectsEmissionCharacteristics,
      f.reflectsAcceptableEcologicalRisk, f.scientificallyReasonable],
      x = .negated := by
    exact ⟨f.basedOnEcologicalQualityStandard, by simp, hquality⟩
  exact (all_negated_iff_exists _).mpr hex

theorem standard_basis_balancing_reasoned_technical_gap (f : StandardBasisFacts)
    (hquality : f.basedOnEcologicalQualityStandard = .established)
    (hconecon : f.consideredEconomicConditions = .established)
    (hcontech : f.consideredTechnicalConditions = .established)
    (hchar : f.reflectsEmissionCharacteristics = .established)
    (hrisk : f.reflectsAcceptableEcologicalRisk = .established)
    (hreason : f.scientificallyReasonable = .established) :
    standardBasisBalancing.expected f = .negated := by
  have hall : FactStatus.all [
      f.basedOnEcologicalQualityStandard, f.consideredEconomicConditions,
      f.consideredTechnicalConditions, f.reflectsEmissionCharacteristics,
      f.reflectsAcceptableEcologicalRisk, f.scientificallyReasonable] =
      .established := by
    rw [FactStatus.all_eq_established_iff]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hquality
    · exact hconecon
    · exact hcontech
    · exact hchar
    · exact hrisk
    · exact hreason
  have hnot : (FactStatus.all [
      f.basedOnEcologicalQualityStandard, f.consideredEconomicConditions,
      f.consideredTechnicalConditions, f.reflectsEmissionCharacteristics,
      f.reflectsAcceptableEcologicalRisk, f.scientificallyReasonable]).not =
      .negated := by rw [hall]; rfl
  change standardBasisBalancingBreach f = .negated
  unfold standardBasisBalancingBreach
  rw [hnot]
  exact and_negated_right _

/-- 现行可接受的两种候选解释：并列根据说与质量目标主导／经济技术条件权衡说。 -/
@[legal_auxiliary "第154条“以……为根据”的并列根据候选解释，admissibleOpen 尚待法学复核"]
def standardBasisCumulativeCandidate : Interpretation.Candidate StandardBasisFacts where
  id := "ecology-code-art154-cumulative-basis"
  provisionId := "cn_07_001#154"
  methods := [.literal, .systematic]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国生态环境法典》第154条（2026-08-15施行）"
             scopeNote := "以“和”及“应当以……为根据”的文义，将质量、经济、技术等列为并列要件；不代表有权解释已确认。" }
  status := .admissibleOpen
  applies := fun f => f.standardFormulated = .established
  holds := fun f => standardBasisCumulative.expected f = .established

@[legal_auxiliary "第154条“以……为根据”的质量目标主导与经济技术权衡候选解释，admissibleOpen 尚待法学复核"]
def standardBasisBalancingCandidate : Interpretation.Candidate StandardBasisFacts where
  id := "ecology-code-art154-quality-lead-balancing"
  provisionId := "cn_07_001#154"
  methods := [.literal, .purposive]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国生态环境法典》第154条（2026-08-15施行）"
             scopeNote := "以生态环境质量目标与科学合理确定为落点，将经济技术条件理解为权衡根据；标准制定中的适用顺序尚待法学复核。" }
  status := .admissibleOpen
  applies := fun f => f.standardFormulated = .established
  holds := fun f => standardBasisBalancing.expected f = .established

/-- 两种可接受读法在“经济技术条件未单独成立但已纳入权衡、其他要求均成立”的同一事实上
结论相反，冲突未决，不得由本模块单方择一。 -/
theorem standard_basis_candidates_disagree :
    standardBasisCumulativeCandidate.isCurrent = true ∧
      standardBasisBalancingCandidate.isCurrent = true ∧
      Interpretation.DisagreeOn
        (fun f : StandardBasisFacts => f.standardFormulated = .established)
        standardBasisCumulativeCandidate.holds
        standardBasisBalancingCandidate.holds := by
  let f : StandardBasisFacts :=
    { standardFormulated := .established
      basedOnEcologicalQualityStandard := .established
      basedOnEconomicConditions := .established
      basedOnTechnicalConditions := .negated
      consideredEconomicConditions := .established
      consideredTechnicalConditions := .established
      reflectsEmissionCharacteristics := .established
      reflectsAcceptableEcologicalRisk := .established
      scientificallyReasonable := .established }
  have hcum : standardBasisCumulativeCandidate.holds f := by
    change standardBasisCumulative.expected f = .established
    exact standard_basis_cumulative_missing_technical f (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbal : ¬ standardBasisBalancingCandidate.holds f := by
    change ¬ standardBasisBalancing.expected f = .established
    rw [standard_basis_balancing_reasoned_technical_gap f (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)]
    decide
  refine ⟨by decide, by decide, ⟨f, by decide, Or.inl ⟨hcum, hbal⟩⟩⟩

/-! ## 第 155 条：重点污染物排放总量控制指标确定、分解与具体办法 -/

@[legal_source] def art155P2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 155, "2"⟩
  quotation := "重点污染物排放总量控制指标，由国务院生态环境主管部门在征求有关部门和各省、自治区、直辖市人民政府意见后，会同国务院发展改革部门报国务院批准并下达实施。省、自治区、直辖市人民政府应当分解落实国务院下达的总量控制指标，控制或者削减本行政区域的重点污染物排放总量。"

@[legal_source] def art155P3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 155, "3"⟩
  quotation := "确定和分解总量控制指标的具体办法，由国务院生态环境主管部门会同有关部门制定。"

@[legal_model] structure NationalIndicatorProcessFacts where
  actorIsEcologyDept : FactStatus
  consultedRelevantDepartments : FactStatus
  consultedAllProvincialGovernments : FactStatus
  jointlyWithNdrC : FactStatus
  reportedToStateCouncil : FactStatus
  approvedByStateCouncil : FactStatus
  indicatorIssued : FactStatus

/-- 国家总量控制指标下达前须完成的征求意见、会同报批与国务院批准程序。 -/
@[legal_model] def indicatorPrerequisites (f : NationalIndicatorProcessFacts) : FactStatus :=
  FactStatus.all [
    f.actorIsEcologyDept,
    f.consultedRelevantDepartments,
    f.consultedAllProvincialGovernments,
    f.jointlyWithNdrC,
    f.reportedToStateCouncil,
    f.approvedByStateCouncil]

/-- 已下达指标而未完成法定征求、会同报批或批准程序的，构成本条第 2 款前句程序义务违反。 -/
@[legal_model] def unlawfulIndicatorIssuance (f : NationalIndicatorProcessFacts) : FactStatus :=
  f.indicatorIssued.and (indicatorPrerequisites f).not

@[legal_model] def nationalIndicatorProcedure :
    LegalModel (NationalIndicatorProcessFacts → FactStatus) :=
  ⟨{ source := art155P2
     methods := [.literal, .systematic]
     conclusion := "重点污染物排放总量控制指标由国务院生态环境主管部门在征求有关部门和各省、自治区、直辖市人民政府意见后，会同国务院发展改革部门报国务院批准并下达实施；指标已下达而上述主体、征求、会同报批或批准程序未完成的，构成本款程序义务违反。"
     scopeNote := "仅核对第 2 款前句指标确定与下达的公法程序，不转换为私人义务；不判断指标实体水平、分解结果、批准形式或下达公告。程序完成与否由外部核定；“批准并下达实施”按报国务院批准后下达理解，不将批准权归入部门。"
     assumptions := ["仅以指标已实际下达为前提审查程序瑕疵，不因尚未下达而推定违反。"]
     externalFacts := ["实际下达机关是否国务院生态环境主管部门；是否征求有关部门和各省、自治区、直辖市人民政府意见；是否会同国务院发展改革部门；是否报国务院批准；是否已下达指标。"] },
   unlawfulIndicatorIssuance⟩

theorem indicator_prerequisites_negated_iff (f : NationalIndicatorProcessFacts) :
    indicatorPrerequisites f = .negated ↔
      f.actorIsEcologyDept = .negated ∨
      f.consultedRelevantDepartments = .negated ∨
      f.consultedAllProvincialGovernments = .negated ∨
      f.jointlyWithNdrC = .negated ∨
      f.reportedToStateCouncil = .negated ∨
      f.approvedByStateCouncil = .negated := by
  unfold indicatorPrerequisites
  rw [all_negated_iff_exists]
  constructor
  · rintro ⟨x, hx, hneg⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hneg
    · exact Or.inr (Or.inl hneg)
    · exact Or.inr (Or.inr (Or.inl hneg))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hneg)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hneg))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hneg))))
  · rintro (h | h | h | h | h | h)
    · exact ⟨f.actorIsEcologyDept, by simp, h⟩
    · exact ⟨f.consultedRelevantDepartments, by simp, h⟩
    · exact ⟨f.consultedAllProvincialGovernments, by simp, h⟩
    · exact ⟨f.jointlyWithNdrC, by simp, h⟩
    · exact ⟨f.reportedToStateCouncil, by simp, h⟩
    · exact ⟨f.approvedByStateCouncil, by simp, h⟩

theorem indicator_issuance_breach_iff (f : NationalIndicatorProcessFacts) :
    nationalIndicatorProcedure.expected f = .established ↔
      f.indicatorIssued = .established ∧ indicatorPrerequisites f = .negated := by
  change unlawfulIndicatorIssuance f = .established ↔ _
  unfold unlawfulIndicatorIssuance
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem indicator_missing_consultation_breach (f : NationalIndicatorProcessFacts)
    (hissued : f.indicatorIssued = .established)
    (hconsult : f.consultedAllProvincialGovernments = .negated) :
    nationalIndicatorProcedure.expected f = .established := by
  rw [indicator_issuance_breach_iff]
  refine ⟨hissued, ?_⟩
  rw [indicator_prerequisites_negated_iff]
  exact Or.inr (Or.inr (Or.inl hconsult))

theorem indicator_not_issued_no_breach (f : NationalIndicatorProcessFacts)
    (hissued : f.indicatorIssued = .negated) :
    nationalIndicatorProcedure.expected f = .negated := by
  change unlawfulIndicatorIssuance f = .negated
  unfold unlawfulIndicatorIssuance
  rw [hissued]
  rfl

theorem indicator_approved_compliant (f : NationalIndicatorProcessFacts)
    (hactor : f.actorIsEcologyDept = .established)
    (hdept : f.consultedRelevantDepartments = .established)
    (hprov : f.consultedAllProvincialGovernments = .established)
    (hndrc : f.jointlyWithNdrC = .established)
    (hreport : f.reportedToStateCouncil = .established)
    (happroved : f.approvedByStateCouncil = .established) :
    nationalIndicatorProcedure.expected f = .negated := by
  have hall : indicatorPrerequisites f = .established := by
    unfold indicatorPrerequisites
    rw [FactStatus.all_eq_established_iff]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hactor
    · exact hdept
    · exact hprov
    · exact hndrc
    · exact hreport
    · exact happroved
  have hnot : (indicatorPrerequisites f).not = .negated := by rw [hall]; rfl
  change unlawfulIndicatorIssuance f = .negated
  unfold unlawfulIndicatorIssuance
  rw [hnot]
  exact and_negated_right _

theorem indicator_unknown_procedure (f : NationalIndicatorProcessFacts)
    (hissued : f.indicatorIssued = .established)
    (hactor : f.actorIsEcologyDept = .established)
    (hdept : f.consultedRelevantDepartments = .established)
    (hprov : f.consultedAllProvincialGovernments = .undetermined)
    (hndrc : f.jointlyWithNdrC = .established)
    (hreport : f.reportedToStateCouncil = .established)
    (happroved : f.approvedByStateCouncil = .established) :
    nationalIndicatorProcedure.expected f = .undetermined := by
  change unlawfulIndicatorIssuance f = .undetermined
  unfold unlawfulIndicatorIssuance indicatorPrerequisites
  rw [hissued, hactor, hdept, hprov, hndrc, hreport, happroved]
  decide

@[legal_model] structure ProvincialTotalControlFacts where
  isProvincialGovernment : FactStatus
  stateCouncilIssuedIndicators : FactStatus
  decomposedIndicators : FactStatus
  controlledRegionalTotal : FactStatus
  reducedRegionalTotal : FactStatus

/-- “控制或者削减”为析取要求，控制或削减任一成立即满足该分支。 -/
@[legal_model] def provincialTotalReduced (f : ProvincialTotalControlFacts) : FactStatus :=
  f.controlledRegionalTotal.or f.reducedRegionalTotal

/-- 省级政府须分解落实国务院下达指标，并控制或者削减本行政区域重点污染物排放总量；
触发以国务院已下达指标为前提，两项要求任一确定未落实即构成违反。 -/
@[legal_model] def provincialTotalControlBreach (f : ProvincialTotalControlFacts) : FactStatus :=
  f.isProvincialGovernment.and
    (f.stateCouncilIssuedIndicators.and
      (f.decomposedIndicators.not.or (provincialTotalReduced f).not))

@[legal_model] def provincialTotalControlDuty :
    LegalModel (ProvincialTotalControlFacts → FactStatus) :=
  ⟨{ source := art155P2
     methods := [.literal, .systematic]
     supporting := [⟨art155P3, .relatedProvision, "第 3 款规定确定和分解总量控制指标的具体办法由国务院生态环境主管部门会同有关部门制定；本条模型不替具体办法设定内容。"⟩]
     conclusion := "省、自治区、直辖市人民政府对国务院下达的重点污染物排放总量控制指标，应当分解落实，并控制或者削减本行政区域的重点污染物排放总量；已下达指标而分解落实或控制、削减任一未落实，构成本款义务违反。"
     scopeNote := "仅核对第 2 款后句省级政府公法义务，不直接替代企业事业单位依分解指标承担的义务；控制与削减为择一要求，实际达标与削减量比较由外部核定，不自行设定期间或监测口径。指标未下达时不触发本款省级分解与总量义务。"
     assumptions := ["“控制或者削减”按析取要求处理；“分解落实”与“控制或者削减”为并列要求。"]
     externalFacts := ["是否省、自治区、直辖市人民政府；国务院是否已下达总量控制指标；是否分解落实；是否控制或削减本行政区域重点污染物排放总量。"] },
   provincialTotalControlBreach⟩

theorem provincial_total_reduced_iff (f : ProvincialTotalControlFacts) :
    provincialTotalReduced f = .established ↔
      f.controlledRegionalTotal = .established ∨
        f.reducedRegionalTotal = .established := by
  unfold provincialTotalReduced
  rw [or_established_iff]

theorem provincial_decomposition_missing (f : ProvincialTotalControlFacts)
    (hprov : f.isProvincialGovernment = .established)
    (hissued : f.stateCouncilIssuedIndicators = .established)
    (hdecomp : f.decomposedIndicators = .negated) :
    provincialTotalControlDuty.expected f = .established := by
  have hdecompNot : f.decomposedIndicators.not = .established := by
    rw [hdecomp]; rfl
  have hinner : f.decomposedIndicators.not.or (provincialTotalReduced f).not =
      .established := by rw [hdecompNot]; rfl
  have hstep : f.stateCouncilIssuedIndicators.and
      (f.decomposedIndicators.not.or (provincialTotalReduced f).not) =
      .established := by rw [hissued, hinner]; rfl
  change provincialTotalControlBreach f = .established
  unfold provincialTotalControlBreach
  rw [hprov, hstep]
  rfl

theorem provincial_reduction_missing (f : ProvincialTotalControlFacts)
    (hprov : f.isProvincialGovernment = .established)
    (hissued : f.stateCouncilIssuedIndicators = .established)
    (hdecomp : f.decomposedIndicators = .established)
    (hctrl : f.controlledRegionalTotal = .negated)
    (hred : f.reducedRegionalTotal = .negated) :
    provincialTotalControlDuty.expected f = .established := by
  have hredNeg : provincialTotalReduced f = .negated := by
    unfold provincialTotalReduced
    rw [hctrl, hred]
    rfl
  have hredNot : (provincialTotalReduced f).not = .established := by
    rw [hredNeg]; rfl
  have hdecompNot : f.decomposedIndicators.not = .negated := by
    rw [hdecomp]; rfl
  have hinner : f.decomposedIndicators.not.or (provincialTotalReduced f).not =
      .established := by rw [hdecompNot, hredNot]; rfl
  have hstep : f.stateCouncilIssuedIndicators.and
      (f.decomposedIndicators.not.or (provincialTotalReduced f).not) =
      .established := by rw [hissued, hinner]; rfl
  change provincialTotalControlBreach f = .established
  unfold provincialTotalControlBreach
  rw [hprov, hstep]
  rfl

theorem provincial_control_satisfies_reduction_branch (f : ProvincialTotalControlFacts)
    (hprov : f.isProvincialGovernment = .established)
    (hissued : f.stateCouncilIssuedIndicators = .established)
    (hdecomp : f.decomposedIndicators = .established)
    (hctrl : f.controlledRegionalTotal = .established) :
    provincialTotalControlDuty.expected f = .negated := by
  have hred : provincialTotalReduced f = .established := by
    rw [provincial_total_reduced_iff]
    exact Or.inl hctrl
  have hredNot : (provincialTotalReduced f).not = .negated := by
    rw [hred]; rfl
  have hdecompNot : f.decomposedIndicators.not = .negated := by
    rw [hdecomp]; rfl
  have hok : (f.decomposedIndicators.not.or (provincialTotalReduced f).not) = .negated := by
    rw [hdecompNot, hredNot]; rfl
  have hstep : f.stateCouncilIssuedIndicators.and
      (f.decomposedIndicators.not.or (provincialTotalReduced f).not) =
      .negated := by rw [hissued, hok]; rfl
  change provincialTotalControlBreach f = .negated
  unfold provincialTotalControlBreach
  rw [hprov, hstep]
  rfl

theorem provincial_no_issued_indicators_no_breach (f : ProvincialTotalControlFacts)
    (hissued : f.stateCouncilIssuedIndicators = .negated) :
    provincialTotalControlDuty.expected f = .negated := by
  have hinner : f.stateCouncilIssuedIndicators.and
      (f.decomposedIndicators.not.or (provincialTotalReduced f).not) =
      .negated := by rw [hissued]; rfl
  change provincialTotalControlBreach f = .negated
  unfold provincialTotalControlBreach
  rw [hinner]
  exact and_negated_right _

theorem provincial_unknown_decomposition (f : ProvincialTotalControlFacts)
    (hprov : f.isProvincialGovernment = .established)
    (hissued : f.stateCouncilIssuedIndicators = .established)
    (hdecomp : f.decomposedIndicators = .undetermined)
    (hctrl : f.controlledRegionalTotal = .established) :
    provincialTotalControlDuty.expected f = .undetermined := by
  have hred : provincialTotalReduced f = .established := by
    rw [provincial_total_reduced_iff]
    exact Or.inl hctrl
  change provincialTotalControlBreach f = .undetermined
  unfold provincialTotalControlBreach
  rw [hprov, hissued, hdecomp, hred]
  decide

@[legal_model] structure TotalControlMeasuresFacts where
  measuresAdopted : FactStatus
  adoptedByEcologyDept : FactStatus
  jointlyWithRelevantDepartments : FactStatus

/-- 具体办法由国务院生态环境主管部门会同有关部门制定；非该部门或未会同有关部门
制定具体办法，越出本条第 3 款公权力配置。 -/
@[legal_model] def totalControlMeasuresUltraVires (f : TotalControlMeasuresFacts) : FactStatus :=
  f.measuresAdopted.and
    (f.adoptedByEcologyDept.and f.jointlyWithRelevantDepartments).not

@[legal_model] def totalControlMeasuresAuthority :
    LegalModel (TotalControlMeasuresFacts → FactStatus) :=
  ⟨{ source := art155P3
     methods := [.literal]
     conclusion := "确定和分解总量控制指标的具体办法由国务院生态环境主管部门会同有关部门制定；具体办法已制定而非由该部门会同有关部门制定的，构成第 3 款权限配置违反。"
     scopeNote := "仅核对第 3 款具体办法制定主体与会同要件，不将制定职责改写为私人义务，不判断具体办法内容、形式或效力；“有关部门”由外部核定。尚未制定具体办法的，不因本款直接推定违法。"
     externalFacts := ["是否已制定具体办法；是否由国务院生态环境主管部门制定；是否会同有关部门制定。"] },
   totalControlMeasuresUltraVires⟩

theorem total_control_measures_breach_iff (f : TotalControlMeasuresFacts) :
    totalControlMeasuresAuthority.expected f = .established ↔
      f.measuresAdopted = .established ∧
        (f.adoptedByEcologyDept.and f.jointlyWithRelevantDepartments) = .negated := by
  change totalControlMeasuresUltraVires f = .established ↔ _
  unfold totalControlMeasuresUltraVires
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem total_control_measures_not_adopted_no_breach (f : TotalControlMeasuresFacts)
    (h : f.measuresAdopted = .negated) :
    totalControlMeasuresAuthority.expected f = .negated := by
  change totalControlMeasuresUltraVires f = .negated
  unfold totalControlMeasuresUltraVires
  rw [h]
  rfl

theorem total_control_measures_correct_actor_compliant (f : TotalControlMeasuresFacts)
    (hactor : f.adoptedByEcologyDept = .established)
    (hjoint : f.jointlyWithRelevantDepartments = .established) :
    totalControlMeasuresAuthority.expected f = .negated := by
  have hprereq : (f.adoptedByEcologyDept.and f.jointlyWithRelevantDepartments) =
      .established := by
    rw [hactor, hjoint]; rfl
  have hnot : (f.adoptedByEcologyDept.and f.jointlyWithRelevantDepartments).not =
      .negated := by rw [hprereq]; rfl
  change totalControlMeasuresUltraVires f = .negated
  unfold totalControlMeasuresUltraVires
  rw [hnot]
  exact and_negated_right _

/-! ## 第 156 条：省级政府对其他国家重点污染物总量控制的裁量权 -/

@[legal_source] def art156 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 156, "1"⟩
  quotation := "省、自治区、直辖市人民政府可以根据本行政区域的生态环境质量状况和污染防治工作的需要，对国家确定的重点污染物之外的其他重点污染物排放实行总量控制。"

@[legal_model] structure OtherPollutantTotalControlFacts where
  isProvincialGovernment : FactStatus
  /-- 污染因子属于国家确定的重点污染物之外的其他重点污染物；否定表示不属于该范围。 -/
  outsideNationalKeyPollutants : FactStatus
  /-- 是否以本行政区域生态环境质量状况为根据。 -/
  basedOnQualityStatus : FactStatus
  /-- 是否以本行政区域污染防治工作需要为根据。 -/
  basedOnPreventionNeeds : FactStatus
  implementedTotalControl : FactStatus

/-- 第 156 条裁量权行使的公法权限前提：省级政府、属于国家确定重点污染物之外的
其他重点污染物、基于质量状况与防治需要。 -/
@[legal_model] def otherPollutantTotalControlAuthorized
    (f : OtherPollutantTotalControlFacts) : FactStatus :=
  f.isProvincialGovernment.and
    (f.outsideNationalKeyPollutants.and
      (f.basedOnQualityStatus.and f.basedOnPreventionNeeds))

/-- 已实施总量控制但欠缺任一法定权限前提的，构成本条公权力越权；未实施的，
因“可以”并非义务，不构成违反。 -/
@[legal_model] def otherPollutantTotalControlBreach
    (f : OtherPollutantTotalControlFacts) : FactStatus :=
  f.implementedTotalControl.and (otherPollutantTotalControlAuthorized f).not

@[legal_model] def otherPollutantTotalControl :
    LegalModel (OtherPollutantTotalControlFacts → FactStatus) :=
  ⟨{ source := art156
     methods := [.literal, .systematic]
     supporting := [⟨art155P2, .relatedProvision, "第 155 条建立国务院下达的重点污染物总量控制制度；第 156 条允许省级政府对国家确定重点污染物之外的其他重点污染物另行实行总量控制。"⟩]
     conclusion := "省、自治区、直辖市人民政府可以根据本行政区域生态环境质量状况和污染防治工作需要，对国家确定的重点污染物之外的其他重点污染物排放实行总量控制；已实施而主体、污染因子范围或根据要件不成立的，越出本条授权。"
     scopeNote := "仅核对第 156 条裁量性总量控制的授权边界，“可以”不编码为应当实施义务，未实施不构成违法；不判断国家确定重点污染物目录、其他重点污染物列入范围和地方总量控制具体措施；对全国重点污染物不得依本条另行实施。"
     assumptions := ["生态环境质量状况与污染防治工作需要按两项并列根据处理；若地方主张其一即可，属外部解释问题，未在本模型自行放宽。"]
     externalFacts := ["主体是否省、自治区、直辖市人民政府；污染因子是否属于国家确定重点污染物之外的其他重点污染物；是否根据本行政区域生态环境质量状况和污染防治工作需要；是否实际实施总量控制。"] },
   otherPollutantTotalControlBreach⟩

theorem other_pollutant_control_authorized_iff (f : OtherPollutantTotalControlFacts) :
    otherPollutantTotalControlAuthorized f = .established ↔
      f.isProvincialGovernment = .established ∧
        f.outsideNationalKeyPollutants = .established ∧
          f.basedOnQualityStatus = .established ∧
            f.basedOnPreventionNeeds = .established := by
  unfold otherPollutantTotalControlAuthorized
  rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem other_pollutant_control_exercise_iff (f : OtherPollutantTotalControlFacts) :
    otherPollutantTotalControl.expected f = .established ↔
      f.implementedTotalControl = .established ∧
        otherPollutantTotalControlAuthorized f = .negated := by
  change otherPollutantTotalControlBreach f = .established ↔ _
  unfold otherPollutantTotalControlBreach
  rw [FactStatus.and_eq_established_iff, not_established_iff]

theorem other_pollutant_control_not_exercised (f : OtherPollutantTotalControlFacts)
    (h : f.implementedTotalControl = .negated) :
    otherPollutantTotalControl.expected f = .negated := by
  change otherPollutantTotalControlBreach f = .negated
  unfold otherPollutantTotalControlBreach
  rw [h]
  rfl

theorem other_pollutant_control_national_key_excluded
    (f : OtherPollutantTotalControlFacts)
    (houtside : f.outsideNationalKeyPollutants = .negated)
    (himpl : f.implementedTotalControl = .established) :
    otherPollutantTotalControl.expected f = .established := by
  have hnot : otherPollutantTotalControlAuthorized f = .negated := by
    unfold otherPollutantTotalControlAuthorized
    rw [houtside]
    rw [and_negated_left]
    exact and_negated_right _
  exact (other_pollutant_control_exercise_iff f).mpr ⟨himpl, hnot⟩

theorem other_pollutant_control_basis_missing (f : OtherPollutantTotalControlFacts)
    (hprov : f.isProvincialGovernment = .established)
    (houtside : f.outsideNationalKeyPollutants = .established)
    (hquality : f.basedOnQualityStatus = .established)
    (hneeds : f.basedOnPreventionNeeds = .negated)
    (himpl : f.implementedTotalControl = .established) :
    otherPollutantTotalControl.expected f = .established := by
  have hnot : otherPollutantTotalControlAuthorized f = .negated := by
    have hq : f.basedOnQualityStatus.and f.basedOnPreventionNeeds = .negated := by
      rw [hquality, hneeds]; rfl
    have ho : f.outsideNationalKeyPollutants.and
        (f.basedOnQualityStatus.and f.basedOnPreventionNeeds) = .negated := by
      rw [houtside, hq]; rfl
    unfold otherPollutantTotalControlAuthorized
    rw [hprov, ho]
    rfl
  exact (other_pollutant_control_exercise_iff f).mpr ⟨himpl, hnot⟩

theorem other_pollutant_control_condition_met
    (f : OtherPollutantTotalControlFacts)
    (hprov : f.isProvincialGovernment = .established)
    (houtside : f.outsideNationalKeyPollutants = .established)
    (hquality : f.basedOnQualityStatus = .established)
    (hneeds : f.basedOnPreventionNeeds = .established)
    (_himpl : f.implementedTotalControl = .established) :
    otherPollutantTotalControl.expected f = .negated := by
  have hok : otherPollutantTotalControlAuthorized f = .established :=
    (other_pollutant_control_authorized_iff f).mpr ⟨hprov, houtside, hquality, hneeds⟩
  have hnot : (otherPollutantTotalControlAuthorized f).not = .negated := by
    rw [hok]; rfl
  change otherPollutantTotalControlBreach f = .negated
  unfold otherPollutantTotalControlBreach
  rw [hnot]
  exact and_negated_right _

theorem other_pollutant_control_unknown (f : OtherPollutantTotalControlFacts)
    (hprov : f.isProvincialGovernment = .established)
    (houtside : f.outsideNationalKeyPollutants = .established)
    (hquality : f.basedOnQualityStatus = .undetermined)
    (hneeds : f.basedOnPreventionNeeds = .established)
    (himpl : f.implementedTotalControl = .established) :
    otherPollutantTotalControl.expected f = .undetermined := by
  change otherPollutantTotalControlBreach f = .undetermined
  unfold otherPollutantTotalControlBreach otherPollutantTotalControlAuthorized
  rw [hprov, houtside, hquality, hneeds, himpl]
  decide

/-! ## 第 158 条：超总量控制指标或未完成质量目标地区的环评暂停审批 -/

@[legal_source] def art158 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 158, "1"⟩
  quotation := "对超过重点污染物排放总量控制指标或者未完成生态环境质量目标的地区，省级以上人民政府生态环境主管部门应当暂停审批该地区新增重点污染物排放总量的建设项目的生态环境影响报告书、生态环境影响报告表。"

@[legal_model] structure SuspensionApprovalFacts where
  authorityIsProvincialOrAboveEcologyDept : FactStatus
  regionExceededTotalControl : FactStatus
  regionFailedQualityTarget : FactStatus
  projectInRegion : FactStatus
  projectAddsKeyPollutantTotal : FactStatus
  approvedEiaReport : FactStatus
  approvedEiaForm : FactStatus

/-- 地区超过重点污染物排放总量控制指标或者未完成生态环境质量目标，二者择一即成。 -/
@[legal_model] def suspensionRegionTrigger (f : SuspensionApprovalFacts) : FactStatus :=
  f.regionExceededTotalControl.or f.regionFailedQualityTarget

/-- 生态环境影响报告书、报告表任一获得审批，即属已审批。 -/
@[legal_model] def suspensionApprovedEia (f : SuspensionApprovalFacts) : FactStatus :=
  f.approvedEiaReport.or f.approvedEiaForm

/-- 对触发地区新增重点污染物排放总量的建设项目，省级以上生态环境主管部门
应予暂停审批报告书、报告表；已审批任一环评文件即构成本条义务违反。 -/
@[legal_model] def suspensionApprovalBreach (f : SuspensionApprovalFacts) : FactStatus :=
  f.authorityIsProvincialOrAboveEcologyDept.and
    ((suspensionRegionTrigger f).and
      (f.projectInRegion.and
        (f.projectAddsKeyPollutantTotal.and (suspensionApprovedEia f))))

@[legal_model] def suspensionApprovalDuty :
    LegalModel (SuspensionApprovalFacts → FactStatus) :=
  ⟨{ source := art158
     methods := [.literal, .systematic]
     supporting := [
       ⟨art155P2, .relatedProvision, "第 155 条建立重点污染物排放总量控制指标制度，第 158 条以超过该指标作为暂停审批的触发情形之一。"⟩,
       ⟨art154, .relatedProvision, "第 154 条以生态环境质量标准为排放标准制定根据；第 158 条另以未完成生态环境质量目标作为暂停审批触发情形，质量目标具体内容由外部核定。"⟩]
     conclusion := "对超过重点污染物排放总量控制指标或者未完成生态环境质量目标的地区，省级以上人民政府生态环境主管部门应当暂停审批该地区新增重点污染物排放总量的建设项目的生态环境影响报告书、报告表；主体、地区触发情形、项目在地区内、新增总量及已审批环评文件同时成立，即构成义务违反。"
     scopeNote := "仅核对第 158 条暂停审批义务，不将审批权限改写为私人义务，不判断项目是否属于该地区、新增总量的核算口径、质量目标达成情况或审批行为效力；条款未规定例外，本模型不自行增设例外，也不以其他法律可能另有规定作豁免。"
     assumptions := ["“或者”按择一触发处理；“生态环境影响报告书、报告表”任一获批即视为已审批。"]
     externalFacts := ["是否省级以上人民政府生态环境主管部门；地区是否超过重点污染物排放总量控制指标或未完成生态环境质量目标；建设项目是否在该地区；项目是否新增重点污染物排放总量；是否审批了生态环境影响报告书或报告表。"] },
   suspensionApprovalBreach⟩

theorem suspension_region_trigger_iff (f : SuspensionApprovalFacts) :
    suspensionRegionTrigger f = .established ↔
      f.regionExceededTotalControl = .established ∨
        f.regionFailedQualityTarget = .established := by
  unfold suspensionRegionTrigger
  rw [or_established_iff]

theorem suspension_approved_eia_iff (f : SuspensionApprovalFacts) :
    suspensionApprovedEia f = .established ↔
      f.approvedEiaReport = .established ∨
        f.approvedEiaForm = .established := by
  unfold suspensionApprovedEia
  rw [or_established_iff]

theorem suspension_approval_breach_iff (f : SuspensionApprovalFacts) :
    suspensionApprovalDuty.expected f = .established ↔
      f.authorityIsProvincialOrAboveEcologyDept = .established ∧
        suspensionRegionTrigger f = .established ∧
          f.projectInRegion = .established ∧
            f.projectAddsKeyPollutantTotal = .established ∧
              suspensionApprovedEia f = .established := by
  change suspensionApprovalBreach f = .established ↔ _
  unfold suspensionApprovalBreach
  simp only [FactStatus.and_eq_established_iff]

theorem suspension_total_control_trigger (f : SuspensionApprovalFacts)
    (h : f.regionExceededTotalControl = .established) :
    suspensionRegionTrigger f = .established :=
  (suspension_region_trigger_iff f).mpr (Or.inl h)

theorem suspension_quality_trigger (f : SuspensionApprovalFacts)
    (h : f.regionFailedQualityTarget = .established) :
    suspensionRegionTrigger f = .established :=
  (suspension_region_trigger_iff f).mpr (Or.inr h)

theorem suspension_approval_breach_from_total_control
    (f : SuspensionApprovalFacts)
    (hauth : f.authorityIsProvincialOrAboveEcologyDept = .established)
    (hexceed : f.regionExceededTotalControl = .established)
    (hin : f.projectInRegion = .established)
    (hadds : f.projectAddsKeyPollutantTotal = .established)
    (hreport : f.approvedEiaReport = .established) :
    suspensionApprovalDuty.expected f = .established := by
  rw [suspension_approval_breach_iff]
  exact ⟨hauth, suspension_total_control_trigger f hexceed, hin, hadds,
    (suspension_approved_eia_iff f).mpr (Or.inl hreport)⟩

theorem suspension_approval_breach_from_form
    (f : SuspensionApprovalFacts)
    (hauth : f.authorityIsProvincialOrAboveEcologyDept = .established)
    (hfailed : f.regionFailedQualityTarget = .established)
    (hin : f.projectInRegion = .established)
    (hadds : f.projectAddsKeyPollutantTotal = .established)
    (hform : f.approvedEiaForm = .established) :
    suspensionApprovalDuty.expected f = .established := by
  rw [suspension_approval_breach_iff]
  exact ⟨hauth, suspension_quality_trigger f hfailed, hin, hadds,
    (suspension_approved_eia_iff f).mpr (Or.inr hform)⟩

theorem suspension_wrong_authority_compliant (f : SuspensionApprovalFacts)
    (h : f.authorityIsProvincialOrAboveEcologyDept = .negated) :
    suspensionApprovalDuty.expected f = .negated := by
  change suspensionApprovalBreach f = .negated
  unfold suspensionApprovalBreach
  rw [h]
  rfl

theorem suspension_no_trigger_compliant (f : SuspensionApprovalFacts)
    (hexceed : f.regionExceededTotalControl = .negated)
    (hfailed : f.regionFailedQualityTarget = .negated) :
    suspensionApprovalDuty.expected f = .negated := by
  have htrigger : suspensionRegionTrigger f = .negated := by
    unfold suspensionRegionTrigger
    rw [hexceed, hfailed]
    rfl
  change suspensionApprovalBreach f = .negated
  unfold suspensionApprovalBreach
  rw [htrigger]
  rw [and_negated_left]
  exact and_negated_right _

theorem suspension_outside_region_compliant (f : SuspensionApprovalFacts)
    (h : f.projectInRegion = .negated) :
    suspensionApprovalDuty.expected f = .negated := by
  change suspensionApprovalBreach f = .negated
  unfold suspensionApprovalBreach
  rw [h]
  simp only [and_negated_left, and_negated_right]

theorem suspension_no_added_total_compliant (f : SuspensionApprovalFacts)
    (h : f.projectAddsKeyPollutantTotal = .negated) :
    suspensionApprovalDuty.expected f = .negated := by
  change suspensionApprovalBreach f = .negated
  unfold suspensionApprovalBreach
  rw [h]
  simp only [and_negated_left, and_negated_right]

theorem suspension_not_approved_compliant (f : SuspensionApprovalFacts)
    (hreport : f.approvedEiaReport = .negated)
    (hform : f.approvedEiaForm = .negated) :
    suspensionApprovalDuty.expected f = .negated := by
  have hap : suspensionApprovedEia f = .negated := by
    unfold suspensionApprovedEia
    rw [hreport, hform]
    rfl
  change suspensionApprovalBreach f = .negated
  unfold suspensionApprovalBreach
  rw [hap]
  simp only [and_negated_right]

theorem suspension_unknown (f : SuspensionApprovalFacts)
    (hauth : f.authorityIsProvincialOrAboveEcologyDept = .established)
    (hexceed : f.regionExceededTotalControl = .established)
    (hfailed : f.regionFailedQualityTarget = .negated)
    (hin : f.projectInRegion = .established)
    (hadds : f.projectAddsKeyPollutantTotal = .established)
    (hreport : f.approvedEiaReport = .undetermined)
    (hform : f.approvedEiaForm = .negated) :
    suspensionApprovalDuty.expected f = .undetermined := by
  change suspensionApprovalBreach f = .undetermined
  unfold suspensionApprovalBreach suspensionRegionTrigger suspensionApprovedEia
  rw [hauth, hexceed, hfailed, hin, hadds, hreport, hform]
  decide

/-- 固定本模块全部法源条号，防止 SourceText 条文定位在自动改写或迁移中漂移。 -/
@[legal_auxiliary "锁定模块内全部 SourceText 的条号，作为法源锚点回归控制且不含新增法律判断"]
private theorem source_article_numbers_pinned :
    art49P1.provision.article = ArticleId.ordinary 49 ∧
    art49P2.provision.article = ArticleId.ordinary 49 ∧
    art49P3.provision.article = ArticleId.ordinary 49 ∧
    art49P4.provision.article = ArticleId.ordinary 49 ∧
    art153P1.provision.article = ArticleId.ordinary 153 ∧
    art153P2.provision.article = ArticleId.ordinary 153 ∧
    art154.provision.article = ArticleId.ordinary 154 ∧
    art155P2.provision.article = ArticleId.ordinary 155 ∧
    art155P3.provision.article = ArticleId.ordinary 155 ∧
    art156.provision.article = ArticleId.ordinary 156 ∧
    art158.provision.article = ArticleId.ordinary 158 := by
  decide
