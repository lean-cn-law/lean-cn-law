import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 预防未成年人犯罪法第20、21条 学生欺凌防控与驻校社会工作
2020-12-26 修订，2021-06-01 施行。2026-12-30 核对河南省高级人民法院转载全文及主席令第六十四号。
https://www.hncourt.gov.cn/public/detail.php?id=183544
https://www.12371.cn/2020/12/27/ARTI1609033751952263.shtml

按同一学校和所查期间核实。防控措施缺口、隐患消除缺口和鼓励支持的措施范围分别判断，不据此定责。
-/

namespace CnLaw.Semantics.Social.JuvenileEducation.BullyingPreventionAndSocialWork
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive PreventionRule where
  | system
  | school
  | support
  deriving Repr, DecidableEq

@[legal_model] def systemClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_013", "2020-12-26"⟩ (ArticleId.ordinary 20) "1"
       "教育行政部门应当会同有关部门建立学生欺凌防控制度。"
     methods := [.literal]
     conclusion := "教育行政部门须会同有关部门建立学生欺凌防控制度。"
     scopeNote := "既查制度是否建立，也查是否会同有关部门。" },
    [.system]⟩

@[legal_model] def systemMapping : LegalModel.EnumerationMapping systemClause :=
  systemClause.mapSingleExplicit
    "教育行政部门应当会同有关部门建立学生欺凌防控制度" [.system]

@[norm_projection] def systemProjection :
    LegalModel.EnumerationProjection systemClause :=
  systemMapping.statement .duty "教育行政部门"
    (decode := systemMapping.decodeExact
      "会同有关部门建立学生欺凌防控制度"
      "教育行政部门应当会同有关部门建立学生欺凌防控制度")
    (wrongActors := ["学校"])

@[legal_model] def schoolClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_013", "2020-12-26"⟩ (ArticleId.ordinary 20) "1"
       "学校应当加强日常安全管理，完善学生欺凌发现和处置的工作流程，严格排查并及时消除可能导致学生欺凌行为的各种隐患。"
     methods := [.literal]
     conclusion := "学校须加强日常安全管理，完善发现和处置流程，严格排查并及时消除可能导致学生欺凌行为的各种隐患。"
     scopeNote := "按学校职责分别核实预防措施和隐患消除，不以已经发生学生欺凌为前提。" },
    [.school]⟩

@[legal_model] def schoolMapping : LegalModel.EnumerationMapping schoolClause :=
  schoolClause.mapSingleExplicit
    "学校应当加强日常安全管理，完善学生欺凌发现和处置的工作流程，严格排查并及时消除可能导致学生欺凌行为的各种隐患" [.school]

@[norm_projection] def schoolProjection :
    LegalModel.EnumerationProjection schoolClause :=
  schoolMapping.statement .duty "学校"
    (decode := schoolMapping.decodeExact
      "加强日常安全管理，完善学生欺凌发现和处置的工作流程，严格排查并及时消除可能导致学生欺凌行为的各种隐患"
      "学校应当加强日常安全管理，完善学生欺凌发现和处置的工作流程，严格排查并及时消除可能导致学生欺凌行为的各种隐患")
    (wrongActors := ["教育行政部门"])

@[legal_model] def supportClause : LegalModel (List PreventionRule) :=
  ⟨{ source := .inEdition ⟨"cn_06_013", "2020-12-26"⟩ (ArticleId.ordinary 21) "1"
       "教育行政部门鼓励和支持学校聘请社会工作者长期或者定期进驻学校，协助开展道德教育、法治教育、生命教育和心理健康教育，参与预防和处理学生欺凌等行为。"
     methods := [.literal]
     conclusion := "教育行政部门鼓励和支持学校聘请社工长期或定期进驻，协助四类教育并参与预防和处理学生欺凌等行为。"
     scopeNote := "检验教育行政部门的鼓励支持及所指安排，不推导学校必须聘请社会工作者。" },
    [.support]⟩

@[legal_model] def supportMapping : LegalModel.EnumerationMapping supportClause :=
  supportClause.mapSingleExplicit
    "教育行政部门鼓励和支持学校聘请社会工作者长期或者定期进驻学校，协助开展道德教育、法治教育、生命教育和心理健康教育，参与预防和处理学生欺凌等行为" [.support]

@[norm_projection] def supportProjection :
    LegalModel.EnumerationProjection supportClause :=
  supportMapping.statement .purpose "教育行政部门"
    (decode := supportMapping.decodeExact
      "鼓励和支持学校聘请社会工作者长期或者定期进驻学校，协助开展道德教育、法治教育、生命教育和心理健康教育，参与预防和处理学生欺凌等行为"
      "教育行政部门鼓励和支持学校聘请社会工作者长期或者定期进驻学校，协助开展道德教育、法治教育、生命教育和心理健康教育，参与预防和处理学生欺凌等行为")
    (wrongActors := ["学生个人"])

example :
    [systemClause.expected, schoolClause.expected, supportClause.expected].flatten =
     [.system, .school, .support] := rfl

/-! ## 第20条 教育行政部门建制与学校防控 -/

@[legal_model] def systemGap : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := systemClause.reading.source
     methods := [.literal]
     conclusion := "教育行政部门未会同有关部门，或者未建立学生欺凌防控制度，均有本项建制缺口。"
     scopeNote := "针对同一防控制度。不从某一学校有校规推定教育行政部门会同建制。"
     externalFacts := ["是否为教育行政部门、是否会同有关部门、是否建立学生欺凌防控制度。"] },
    fun authority jointly establishedSystem => authority.and (jointly.and establishedSystem).not⟩

theorem system_gap_iff (a j s : FactStatus) :
    (systemGap.expected a j s = .established ↔
      a = .established ∧ (j = .negated ∨ s = .negated)) ∧
    (systemGap.expected a j s = .negated ↔
      a = .negated ∨ (j = .established ∧ s = .established)) := by
  simp only [systemGap, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff, iff_self, and_self]

theorem joint_action_matters :
    systemGap.expected .established .negated .established = .established ∧
    systemGap.expected .established .established .negated = .established ∧
    systemGap.expected .established .undetermined .established = .undetermined := by decide

@[legal_model] structure Prevention where
  dailySafety : FactStatus
  discoveryProcess : FactStatus
  responseProcess : FactStatus
  strictScreening : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def preventionGap : LegalModel (FactStatus → Prevention → FactStatus) :=
  ⟨{ source := schoolClause.reading.source
     methods := [.literal]
     conclusion := "学校日常安全管理、发现和处置流程、严格排查有一项缺失即有相应预防缺口。"
     scopeNote := "不要求已经发生学生欺凌或已经发现隐患。隐患消除另行核实。"
     externalFacts := ["是否为学校、是否加强日常安全管理，学生欺凌发现、处置流程是否分别完善。",
       "是否严格排查可能导致学生欺凌行为的各种隐患。"] },
    fun school p => school.and ((p.dailySafety.and p.discoveryProcess).and
      (p.responseProcess.and p.strictScreening)).not⟩

theorem prevention_gap_iff (s : FactStatus) (p : Prevention) :
    preventionGap.expected s p = .established ↔ s = .established ∧
      ((p.dailySafety = .negated ∨ p.discoveryProcess = .negated) ∨
       p.responseProcess = .negated ∨ p.strictScreening = .negated) := by
  simp only [preventionGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem prevention_gap_excluded (s : FactStatus) (p : Prevention) :
    preventionGap.expected s p = .negated ↔ s = .negated ∨
      ((p.dailySafety = .established ∧ p.discoveryProcess = .established) ∧
       p.responseProcess = .established ∧ p.strictScreening = .established) := by
  simp only [preventionGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] structure Hazard where
  mayLeadToBullying : FactStatus
  eliminated : FactStatus
  timely : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def eliminationGap : LegalModel (FactStatus → Hazard → FactStatus) :=
  ⟨{ source := schoolClause.reading.source
     methods := [.literal]
     conclusion := "对可能导致学生欺凌行为的隐患，学校应及时消除。应消除而未消除或消除迟延均有缺口。"
     scopeNote := "逐项核实。未排查不能推成不存在隐患。及时性依具体情形判断，不设统一日数。"
     externalFacts := ["是否为学校、所查事项是否为可能导致学生欺凌行为的隐患。",
       "是否已按要求消除、是否及时。尚不能判断应否已经完成时，未完成记录本身不足以认定逾期未消除。"] },
    fun school h => (school.and h.mayLeadToBullying).and (h.eliminated.and h.timely).not⟩

theorem elimination_gap_iff (s : FactStatus) (h : Hazard) :
    eliminationGap.expected s h = .established ↔
      (s = .established ∧ h.mayLeadToBullying = .established) ∧
      (h.eliminated = .negated ∨ h.timely = .negated) := by
  simp only [eliminationGap, FactStatus.and_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff]

theorem elimination_gap_excluded (s : FactStatus) (h : Hazard) :
    eliminationGap.expected s h = .negated ↔
      (s = .negated ∨ h.mayLeadToBullying = .negated) ∨
      (h.eliminated = .established ∧ h.timely = .established) := by
  simp only [eliminationGap, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff]

theorem screening_without_known_hazard :
    systemGap.expected .established .established .established = .negated ∧
    preventionGap.expected .established
      ⟨.established, .established, .established, .negated⟩ = .established ∧
    eliminationGap.expected .established ⟨.negated, .negated, .negated⟩ = .negated ∧
    eliminationGap.expected .established ⟨.undetermined, .negated, .negated⟩ =
      .undetermined := by decide

theorem screening_without_timely_removal :
    preventionGap.expected .established
      ⟨.established, .established, .established, .established⟩ = .negated ∧
    eliminationGap.expected .established ⟨.established, .established, .negated⟩ =
      .established ∧
    eliminationGap.expected .established ⟨.established, .established, .undetermined⟩ =
      .undetermined := by decide

/-! ## 第21条 教育行政部门鼓励和支持的驻校安排 -/

@[legal_model] structure Placement where
  schoolEngagesSocialWorker : FactStatus
  longTerm : FactStatus
  regular : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def placementScope : LegalModel (Placement → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     methods := [.literal]
     conclusion := "学校聘请社会工作者长期或者定期进驻，均符合所列驻校安排。"
     scopeNote := "核实鼓励和支持所指的安排，不据此要求学校必须实际聘请。"
     externalFacts := ["所指安排是否由学校聘请社会工作者，是否长期进驻、是否定期进驻。"] },
    fun p => p.schoolEngagesSocialWorker.and (p.longTerm.or p.regular)⟩

theorem placement_scope_iff (p : Placement) :
    (placementScope.expected p = .established ↔ p.schoolEngagesSocialWorker = .established ∧
      (p.longTerm = .established ∨ p.regular = .established)) ∧
    (placementScope.expected p = .negated ↔ p.schoolEngagesSocialWorker = .negated ∨
      (p.longTerm = .negated ∧ p.regular = .negated)) := by
  simp only [placementScope, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, iff_self, and_self]

theorem regular_visits :
    placementScope.expected ⟨.established, .negated, .established⟩ = .established ∧
    placementScope.expected ⟨.established, .established, .negated⟩ = .established ∧
    placementScope.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    placementScope.expected ⟨.established, .negated, .undetermined⟩ = .undetermined := by decide

@[legal_model] structure WorkPlan where
  moralEducation : FactStatus
  ruleOfLaw : FactStatus
  lifeEducation : FactStatus
  mentalHealth : FactStatus
  prevention : FactStatus
  response : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def namedTasks : LegalModel (WorkPlan → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     methods := [.literal]
     conclusion := "所列工作包括协助四类教育以及参与预防和处理学生欺凌等行为。"
     scopeNote := "只查安排是否覆盖明列的任务，不排斥其他工作，不要求每名社工每次到校都完成全部任务。"
     externalFacts := ["是否安排协助开展道德教育、法治教育、生命教育、心理健康教育。",
       "是否安排参与预防、处理学生欺凌等行为，分别核实。"] },
    fun w => ((w.moralEducation.and w.ruleOfLaw).and
      (w.lifeEducation.and w.mentalHealth)).and (w.prevention.and w.response)⟩

theorem named_tasks_iff (w : WorkPlan) :
    namedTasks.expected w = .established ↔
      ((w.moralEducation = .established ∧ w.ruleOfLaw = .established) ∧
       w.lifeEducation = .established ∧ w.mentalHealth = .established) ∧
      w.prevention = .established ∧ w.response = .established := by
  simp only [namedTasks, FactStatus.and_eq_established_iff]

theorem named_tasks_excluded (w : WorkPlan) :
    namedTasks.expected w = .negated ↔
      ((w.moralEducation = .negated ∨ w.ruleOfLaw = .negated) ∨
       w.lifeEducation = .negated ∨ w.mentalHealth = .negated) ∨
      w.prevention = .negated ∨ w.response = .negated := by
  simp only [namedTasks, FactStatus.and_eq_negated_iff]

@[legal_model] structure Support where
  educationAuthority : FactStatus
  encouragement : FactStatus
  assistance : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def fullSupport : LegalModel (Support → Placement → WorkPlan → FactStatus) :=
  ⟨{ source := supportClause.reading.source
     methods := [.literal]
     conclusion := "核实教育行政部门对所列驻校形式和任务的鼓励与支持是否均有依据。"
     scopeNote := "积极措施与实际聘用结果分开。本项排除仅指不满足全部明列内容，不推导学校违法。"
     externalFacts := ["是否教育行政部门，是否鼓励、是否支持同一驻校安排。",
       "鼓励支持的安排是否属于学校聘请社会工作者长期或定期进驻并涵盖明列工作。"] },
    fun s p w => (s.educationAuthority.and (s.encouragement.and s.assistance)).and
      ((placementScope.expected p).and (namedTasks.expected w))⟩

theorem support_iff (s : Support) (p : Placement) (w : WorkPlan) :
    fullSupport.expected s p w = .established ↔
      (s.educationAuthority = .established ∧ s.encouragement = .established ∧
       s.assistance = .established) ∧
      placementScope.expected p = .established ∧ namedTasks.expected w = .established := by
  simp only [fullSupport, FactStatus.and_eq_established_iff]

theorem support_excluded (s : Support) (p : Placement) (w : WorkPlan) :
    fullSupport.expected s p w = .negated ↔
      (s.educationAuthority = .negated ∨ s.encouragement = .negated ∨
       s.assistance = .negated) ∨
      placementScope.expected p = .negated ∨ namedTasks.expected w = .negated := by
  simp only [fullSupport, FactStatus.and_eq_negated_iff]

theorem support_and_screening :
    let s : Support := ⟨.established, .established, .established⟩
    let p : Placement := ⟨.established, .negated, .established⟩
    let w : WorkPlan :=
      ⟨.established, .established, .established, .established, .established, .established⟩
    fullSupport.expected s p w = .established ∧
    fullSupport.expected { s with assistance := .undetermined } p w = .undetermined ∧
    fullSupport.expected s p { w with response := .negated } = .negated ∧
    preventionGap.expected .established
      ⟨.established, .established, .established, .negated⟩ = .established := by decide

theorem bullying_prevention_sources :
    let ref (n : Nat) : LawSource.Provision :=
      ⟨.registered "cn_06_013", "2020-12-26", ArticleId.ordinary n, "1"⟩
    [systemClause.reading, schoolClause.reading, supportClause.reading].map
      (·.source.provision) = [ref 20, ref 20, ref 21] := rfl

end CnLaw.Semantics.Social.JuvenileEducation.BullyingPreventionAndSocialWork
