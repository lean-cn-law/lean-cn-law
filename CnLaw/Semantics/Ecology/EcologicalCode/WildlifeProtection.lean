import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》· 野生动物保护核心规则（第817–828条节选）

法律：《中华人民共和国生态环境法典》（`cn_07_001`），2026-08-15 施行。
语料锚点：`lexifina/china-law@8cfb75cfc5`，`法律/生态环境法典/第0XXX条.md`。
本模块覆盖第817、818、819、821、822条第4款、825条第3款、828条；
第810–816、820、823、824、826、827条的目标、规划、监测、宣传、放生、
外国人野外考察、进出口许可和国际执法合作等规则不在本模块内。

共同口径：事实状态沿用 `CnLaw.Organization.FactStatus`，未查明或证据冲突保留
`undetermined`，不当作否定；合取、析取、否定采用强 Kleene 语义。名录、物种
类别、特殊目的、实质性参与、我国特有、检疫范围等开放概念或名录事项由外部核定。
所有模型仅用于语义核查与后续法学复核，不构成有权解释或法律审核结论。
-/
namespace CnLaw.Semantics.Ecology.EcologicalCode.WildlifeProtection
open CnLaw CnLaw.Organization

/-! ## 第817条：自然保护地、禁猎（渔）区、禁猎（渔）期与迁徙洄游通道 -/

@[legal_source] def art817p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 817, "1"⟩
  quotation := "在自然保护地和禁猎（渔）区、禁猎（渔）期内，禁止猎捕以及其他妨碍野生动物生息繁衍的活动，法律法规另有规定的除外。"

@[legal_source] def art817p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 817, "2"⟩
  quotation := "野生动物迁徙洄游期间，在前款规定区域外的迁徙洄游通道内，禁止猎捕并严格限制其他妨碍野生动物生息繁衍的活动。县级以上人民政府或者其野生动物保护主管部门应当规定并公布迁徙洄游通道的范围以及妨碍野生动物生息繁衍活动的内容。"

/-- 第817条的控制结果。第二款对其他妨碍活动只作“严格限制”，不是一律禁止；
`para2OtherRestriction` 表示严格限制的适用，不表示该活动已被绝对禁止。 -/
@[legal_model] structure HuntingControl where
  para1Ban : FactStatus
  para2HuntingBan : FactStatus
  para2OtherRestriction : FactStatus
  deriving DecidableEq, Repr

/-- 按保护地、禁猎（渔）区、禁猎（渔）期、迁徙期、通道和法律法规但书判断。
第二款要求位于前款区域之外，故禁猎期本身不排除第二款；第一款但书也不当然
延伸到第二款。 -/
@[legal_model] def huntingControl
    (protectedArea closedZone closedSeason migrating corridor exception : FactStatus) :
    HuntingControl :=
  let inArea := protectedArea.or closedZone
  let para1Trigger := inArea.or closedSeason
  let corridorTrigger := (inArea.not.and migrating).and corridor
  { para1Ban := para1Trigger.and exception.not
    para2HuntingBan := corridorTrigger
    para2OtherRestriction := corridorTrigger }

@[legal_model] def huntingControlModel :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        HuntingControl) :=
  ⟨{ source := art817p1
     supporting :=
       [⟨art817p2, .relatedProvision,
          "第二款在自然保护地和禁猎（渔）区之外另设迁徙洄游通道的猎捕禁令与严格限制。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第一款以自然保护地、禁猎（渔）区、禁猎（渔）期为择一触发，并以法律法规另有规定为但书；第二款在保护区、禁猎区之外，以迁徙洄游期间和通道为要件，独立禁止猎捕，并对其他妨碍活动仅作严格限制而非一律禁止。"
     scopeNote := "分别判断两款；第二款的严格限制不等于禁止。不判断具体活动是否属于妨碍生息繁衍，也不判断通道范围是否已经公告。"
     assumptions := ["将“前款规定区域”按自然保护地和禁猎（渔）区理解；禁猎（渔）期是期间而非区域，不排除第二款。"]
     externalFacts := ["是否位于自然保护地、禁猎（渔）区或禁猎（渔）期，是否处于迁徙洄游期间及通道内，法律法规有无另有规定。"] },
   huntingControl⟩

/-- 第817条第一款禁令的完整成立、否定条件，以及第二款在区域外通道内
猎捕禁令和严格限制的成立条件。 -/
theorem art817_control_iff (pa cz cs mig cor exc : FactStatus) :
    let r := huntingControl pa cz cs mig cor exc
    (r.para1Ban = .established ↔
      (pa = .established ∨ cz = .established ∨ cs = .established) ∧ exc = .negated) ∧
    (r.para2HuntingBan = .established ↔
      pa = .negated ∧ cz = .negated ∧ mig = .established ∧ cor = .established) ∧
    (r.para2OtherRestriction = .established ↔
      pa = .negated ∧ cz = .negated ∧ mig = .established ∧ cor = .established) ∧
    (r.para1Ban = .negated ↔
      (pa = .negated ∧ cz = .negated ∧ cs = .negated) ∨ exc = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have handNeg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnotEst : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have hnotNeg : ∀ a : FactStatus, a.not = .negated ↔ a = .established := by
    intro a; cases a <;> decide
  simp only [huntingControl]
  constructor
  · rw [FactStatus.and_eq_established_iff, hor, hor, hnotEst]
    grind
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      hnotEst, FactStatus.or_eq_negated_iff]
    grind
  constructor
  · rw [FactStatus.and_eq_established_iff, FactStatus.and_eq_established_iff,
      hnotEst, FactStatus.or_eq_negated_iff]
    grind
  · rw [handNeg, FactStatus.or_eq_negated_iff, FactStatus.or_eq_negated_iff, hnotNeg]
    grind

/-- 即使第一款但书成立、禁猎（渔）期也成立，只要位于前款区域之外且处于
迁徙洄游期间和通道内，第二款的猎捕禁令仍然独立成立。 -/
theorem art817_corridor_independent (pa cz cs exc : FactStatus) :
    (huntingControl pa cz cs .established .established exc).para2HuntingBan = .established ↔
      pa = .negated ∧ cz = .negated := by
  have hnotEst : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp only [huntingControl, FactStatus.and_eq_established_iff, hnotEst,
    FactStatus.or_eq_negated_iff]
  grind

/-! ## 第818条：国家重点保护野生动物的猎捕、杀害与特许猎捕证；一般保护对象的狩猎证与限额 -/

@[legal_source] def art818p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 818, "1"⟩
  quotation := "禁止猎捕、杀害国家重点保护野生动物，因科学研究、种群调控、疫源疫病监测或者其他特殊情况需要猎捕的，应当依法申请特许猎捕证。"

@[legal_source] def art818p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 818, "2"⟩
  quotation := "猎捕有重要生态、科学、社会价值的陆生野生动物和地方重点保护野生动物的，应当依法取得狩猎证，并服从猎捕量限额管理。"

@[legal_model] structure NationalKeyHuntFacts where
  nationalKey : FactStatus
  hunt : FactStatus
  kill : FactStatus
  specialPurpose : FactStatus
  needHunt : FactStatus
  permit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure NationalKeyHuntResult where
  applicationDuty : FactStatus
  huntingViolation : FactStatus
  killingViolation : FactStatus
  deriving DecidableEq, Repr

/-- `permit` 表示已依法取得且覆盖本次猎捕的特许猎捕证。文义上但书只针对
“需要猎捕的”，未把杀害纳入特许范围，故杀害部分不设许可例外；该读法留待
法学复核。 -/
@[legal_model] def nationalKeyHunt (f : NationalKeyHuntFacts) : NationalKeyHuntResult :=
  { applicationDuty :=
      ((f.nationalKey.and f.needHunt).and f.specialPurpose).and f.permit.not
    huntingViolation := (f.nationalKey.and f.hunt).and f.permit.not
    killingViolation := f.nationalKey.and f.kill }

@[legal_model] def nationalKeyHuntModel :
    LegalModel (NationalKeyHuntFacts → NationalKeyHuntResult) :=
  ⟨{ source := art818p1
     methods := [.literal]
     conclusion := "国家重点保护野生动物的猎捕、杀害受一般禁止；因科学研究、种群调控、疫源疫病监测或者其他特殊情况需要猎捕的，应当依法申请特许猎捕证。特许猎捕证作为猎捕的例外，文义未扩及杀害。"
     scopeNote := "仅核第818条第1款；不判断特许猎捕证的核发条件、机关权限或实际持证范围。杀害是否可经特许存在解释空间，本模型按文义不设杀害例外，待法学复核。"
     assumptions := ["permit 表示已依法取得且覆盖本次猎捕的特许猎捕证；specialPurpose 表示属于科学研究、种群调控、疫源疫病监测或者其他特殊情况之一，后者由外部核定。"]
     externalFacts := ["物种是否属于国家重点保护野生动物，是否实施猎捕或杀害，特殊目的与猎捕需要，特许猎捕证及其覆盖范围。"] },
   nationalKeyHunt⟩

@[legal_model] structure OrdinaryHuntFacts where
  valuedTerrestrial : FactStatus
  localKey : FactStatus
  permit : FactStatus
  taken : Nat
  limit : Nat
  deriving DecidableEq, Repr

@[legal_model] structure OrdinaryHuntResult where
  withinQuota : FactStatus
  violation : FactStatus
  deriving DecidableEq, Repr

/-- `taken ≤ limit` 表示服从猎捕量限额；超过限额即违反。两类对象任一命中
即适用本款，允许重合。 -/
@[legal_model] def ordinaryHunt (f : OrdinaryHuntFacts) : OrdinaryHuntResult :=
  { withinQuota := if f.taken ≤ f.limit then .established else .negated
    violation := (f.valuedTerrestrial.or f.localKey).and
      (f.permit.not.or (if f.taken ≤ f.limit then .negated else .established)) }

@[legal_model] def ordinaryHuntModel :
    LegalModel (OrdinaryHuntFacts → OrdinaryHuntResult) :=
  ⟨{ source := art818p2
     methods := [.literal]
     conclusion := "猎捕有重要生态、科学、社会价值的陆生野生动物或者地方重点保护野生动物，应当依法取得狩猎证，并服从猎捕量限额管理；两类对象任一命中即适用。"
     scopeNote := "仅核第818条第2款；不判断狩猎证核发、限额如何确定或实际捕获数量统计。taken 与 limit 为外部核定的本次捕获数与限额，含本数。"
     assumptions := ["以 taken ≤ limit 表示服从限额；超过限额即违反。两类名录允许重合。"]
     externalFacts := ["对象是否属于三有陆生或地方重点保护野生动物，是否取得狩猎证，本次捕获数与限额。"] },
   ordinaryHunt⟩

/-- 第818条两款的核心判断：国家重点保护对象的申请义务、猎捕违反、杀害违反；
一般保护对象的限额比较与违反条件。限额临界点为 `taken = limit` 与 `limit + 1`。 -/
theorem art818_hunt_iff (n : NationalKeyHuntFacts) (o : OrdinaryHuntFacts) :
    let r := nationalKeyHunt n
    let s := ordinaryHunt o
    (r.applicationDuty = .established ↔
      n.nationalKey = .established ∧ n.needHunt = .established ∧
      n.specialPurpose = .established ∧ n.permit = .negated) ∧
    (r.huntingViolation = .established ↔
      n.nationalKey = .established ∧ n.hunt = .established ∧ n.permit = .negated) ∧
    (r.killingViolation = .established ↔
      n.nationalKey = .established ∧ n.kill = .established) ∧
    (s.withinQuota = .established ↔ o.taken ≤ o.limit) ∧
    (s.violation = .established ↔
      (o.valuedTerrestrial = .established ∨ o.localKey = .established) ∧
      (o.permit = .negated ∨ o.limit < o.taken)) ∧
    (s.violation = .negated ↔
      (o.valuedTerrestrial = .negated ∧ o.localKey = .negated) ∨
      (o.permit = .established ∧ o.taken ≤ o.limit)) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have handNeg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnotEst : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have hnotNeg : ∀ a : FactStatus, a.not = .negated ↔ a = .established := by
    intro a; cases a <;> decide
  have handEst : ∀ a b : FactStatus,
      a.and b = .established ↔ a = .established ∧ b = .established :=
    FactStatus.and_eq_established_iff
  simp only [nationalKeyHunt, ordinaryHunt]
  constructor
  · simp only [handEst, hnotEst]
    grind
  constructor
  · simp only [handEst, hnotEst]
    grind
  constructor
  · simp only [handEst]
  constructor
  · by_cases h : o.taken ≤ o.limit
    · simp [h]
    · simp [h]
  constructor
  · by_cases h : o.taken ≤ o.limit
    · rw [ite_eq_left h]
      simp only [handEst, hor, hnotEst]
      grind
    · have hlt : o.limit < o.taken := by omega
      rw [ite_eq_right h]
      simp only [handEst, hor, hnotEst]
      grind
  · by_cases h : o.taken ≤ o.limit
    · rw [ite_eq_left h]
      simp only [handNeg, FactStatus.or_eq_negated_iff, hnotNeg]
      grind
    · have hlt : o.limit < o.taken := by omega
      rw [ite_eq_right h]
      simp only [handNeg, FactStatus.or_eq_negated_iff, hnotNeg]
      grind

/-! ## 第819条：禁止使用的猎捕工具、方法及其例外；地方规定并公布 -/

@[legal_source] def art819p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 819, "1"⟩
  quotation := "禁止使用毒药、爆炸物、电击或者电子诱捕装置以及猎套、猎夹、捕鸟网、地枪、排铳、地弓等工具进行猎捕，禁止使用夜间照明行猎、歼灭性围猎、捣毁巢穴、设置陷阱、火攻、烟熏、网捕等方法进行猎捕，但因物种保护、科学研究确需网捕、电子诱捕以及植保作业等除外。"

@[legal_source] def art819p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 819, "2"⟩
  quotation := "前款规定以外的禁止使用的猎捕工具和方法，由县级以上地方人民政府规定并公布。"

@[legal_model, legal_non_action] inductive HuntingTool where
  | poison | explosive | electricShock | electronicTrapDevice
  | snare | legTrap | birdNet | groundGun | rowGun | groundBow
  | otherOpen
  deriving DecidableEq, Repr

@[legal_model] def huntingTools : LegalModel (List HuntingTool) :=
  ⟨{ source := art819p1
     methods := [.literal]
     conclusion := "第819条第1款列举禁用猎捕工具，并以“等工具”保留同类开放项。"
     scopeNote := "仅核本款列举的工具类别；具体工具是否属于“等工具”同类范围由外部核定。"
     externalFacts := ["具体工具是否落入“等工具”同类范围。"] },
   [.poison, .explosive, .electricShock, .electronicTrapDevice, .snare, .legTrap,
    .birdNet, .groundGun, .rowGun, .groundBow, .otherOpen]⟩

@[legal_model] def huntingToolsTerms : LegalModel.EnumerationMapping huntingTools :=
  { entries := [
      ("毒药", [.poison]),
      ("爆炸物", [.explosive]),
      ("电击", [.electricShock]),
      ("电子诱捕装置", [.electronicTrapDevice]),
      ("猎套", [.snare]),
      ("猎夹", [.legTrap]),
      ("捕鸟网", [.birdNet]),
      ("地枪", [.groundGun]),
      ("排铳", [.rowGun]),
      ("地弓", [.groundBow]),
      ("等工具", [.otherOpen]) ] }

@[legal_model, legal_non_action] inductive HuntingMethod where
  | nightLighting | annihilatingEncirclement | destroyNest | setTrap
  | fireAttack | smoke | netCapture | otherOpen
  deriving DecidableEq, Repr

@[legal_model] def huntingMethods : LegalModel (List HuntingMethod) :=
  ⟨{ source := art819p1
     methods := [.literal]
     conclusion := "第819条第1款列举禁用猎捕方法，并以“等方法”保留同类开放项。"
     scopeNote := "仅核本款列举的方法类别；具体方法是否属于“等方法”同类范围由外部核定。"
     externalFacts := ["具体方法是否落入“等方法”同类范围。"] },
   [.nightLighting, .annihilatingEncirclement, .destroyNest, .setTrap,
    .fireAttack, .smoke, .netCapture, .otherOpen]⟩

@[legal_model] def huntingMethodsTerms : LegalModel.EnumerationMapping huntingMethods :=
  { entries := [
      ("夜间照明行猎", [.nightLighting]),
      ("歼灭性围猎", [.annihilatingEncirclement]),
      ("捣毁巢穴", [.destroyNest]),
      ("设置陷阱", [.setTrap]),
      ("火攻", [.fireAttack]),
      ("烟熏", [.smoke]),
      ("网捕", [.netCapture]),
      ("等方法", [.otherOpen]) ] }

@[legal_model] structure LocalHuntRuleFacts where
  countyOrAboveGovernment : FactStatus
  published : FactStatus
  designatedTool : FactStatus
  designatedMethod : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "第819条第1款明列工具与开放兜底项的判断辅助"]
def toolInStatutoryList (tool : HuntingTool) (openCategory : FactStatus) : FactStatus :=
  match tool with
  | .otherOpen => openCategory
  | _ => .established

@[legal_auxiliary "第819条第1款明列方法与开放兜底项的判断辅助"]
def methodInStatutoryList (method : HuntingMethod) (openCategory : FactStatus) : FactStatus :=
  match method with
  | .otherOpen => openCategory
  | _ => .established

/-- 物种保护、科学研究确需的例外只及于捕鸟网和电子诱捕装置；植保作业作为
活动例外独立适用。毒药、爆炸物、电击、猎套等其他工具不因科研需要而例外。 -/
@[legal_auxiliary "第819条第1款但书对工具例外的判断辅助"]
def toolException (tool : HuntingTool) (speciesResearch plantProtection : FactStatus) :
    FactStatus :=
  let specific :=
    match tool with
    | .birdNet | .electronicTrapDevice => speciesResearch
    | _ => .negated
  specific.or plantProtection

/-- 物种保护、科学研究确需的例外只及于网捕方法；植保作业作为活动例外独立适用。 -/
@[legal_auxiliary "第819条第1款但书对方法例外的判断辅助"]
def methodException (method : HuntingMethod) (speciesResearch plantProtection : FactStatus) :
    FactStatus :=
  let specific :=
    match method with
    | .netCapture => speciesResearch
    | _ => .negated
  specific.or plantProtection

@[legal_auxiliary "第819条第2款地方禁用工具和方法规定与公布的生效判断辅助"]
def localRuleEffective (f : LocalHuntRuleFacts) : FactStatus :=
  f.countyOrAboveGovernment.and f.published

@[legal_model] structure HuntToolMethodResult where
  statutoryToolBan : FactStatus
  statutoryMethodBan : FactStatus
  localToolBan : FactStatus
  localMethodBan : FactStatus
  deriving DecidableEq, Repr

/-- 分别判断第一款明列工具/方法禁令、但书例外和第二款地方规定。
地方禁用另以“规定并公布”为条件，不自动继承第一款但书。 -/
@[legal_model] def huntingToolMethodBan
    (tool : HuntingTool) (method : HuntingMethod)
    (openToolCategory openMethodCategory speciesResearch plantProtection : FactStatus)
    (rule : LocalHuntRuleFacts) : HuntToolMethodResult :=
  let toolBan := (toolInStatutoryList tool openToolCategory).and
    (toolException tool speciesResearch plantProtection).not
  let methodBan := (methodInStatutoryList method openMethodCategory).and
    (methodException method speciesResearch plantProtection).not
  let effective := localRuleEffective rule
  { statutoryToolBan := toolBan
    statutoryMethodBan := methodBan
    localToolBan := effective.and rule.designatedTool
    localMethodBan := effective.and rule.designatedMethod }

@[legal_model] def huntingToolMethodBanModel :
    LegalModel
      (HuntingTool → HuntingMethod → FactStatus → FactStatus → FactStatus → FactStatus →
        LocalHuntRuleFacts → HuntToolMethodResult) :=
  ⟨{ source := art819p1
     supporting :=
       [⟨art819p2, .relatedProvision,
          "第二款规定其他禁用工具和方法由县级以上地方人民政府规定并公布。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第一款明列禁用工具和方法，并以“等”保留同类开放项；但书仅对物种保护、科学研究确需的网捕、电子诱捕及植保作业设例外。第二款其他禁用工具和方法须由县级以上地方人民政府规定并公布。"
     scopeNote := "分别判断工具、方法及地方规定；植保作业作为活动例外，不表示可以借植保名义实施其他违法猎捕。地方禁用不自动继承第一款但书，其例外由地方规定另核。"
     assumptions := ["speciesResearch 表示因物种保护、科学研究确需；plantProtection 表示植保作业；openToolCategory/openMethodCategory 表示具体对象是否落入“等”同类范围，均由外部核定。"]
     externalFacts := ["具体工具或方法是否属于明列项或“等”同类范围，是否因物种保护、科学研究确需，是否属于植保作业，地方规定主体层级、公布状态及指定对象。"] },
   huntingToolMethodBan⟩

/-- 第819条的核心边界：明列工具/方法禁令与但书；地方禁用须“规定并公布”；
物种保护、科学研究确需仅例外网捕、电子诱捕，不例外毒药、夜间照明行猎；
电子诱捕装置与网捕在科研需要下例外成立。 -/
theorem art819_ban_iff (tool : HuntingTool) (method : HuntingMethod)
    (openTool openMethod speciesResearch plantProtection : FactStatus)
    (rule : LocalHuntRuleFacts) :
    let r := huntingToolMethodBan tool method openTool openMethod speciesResearch
      plantProtection rule
    (r.statutoryToolBan = .established ↔
      toolInStatutoryList tool openTool = .established ∧
      toolException tool speciesResearch plantProtection = .negated) ∧
    (r.statutoryMethodBan = .established ↔
      methodInStatutoryList method openMethod = .established ∧
      methodException method speciesResearch plantProtection = .negated) ∧
    (r.localToolBan = .established ↔
      rule.countyOrAboveGovernment = .established ∧ rule.published = .established ∧
      rule.designatedTool = .established) ∧
    (r.localMethodBan = .established ↔
      rule.countyOrAboveGovernment = .established ∧ rule.published = .established ∧
      rule.designatedMethod = .established) ∧
    (rule.published = .negated →
      r.localToolBan = .negated ∧ r.localMethodBan = .negated) ∧
    (tool = .poison → speciesResearch = .established → plantProtection = .negated →
      r.statutoryToolBan = .established) ∧
    (method = .nightLighting → speciesResearch = .established → plantProtection = .negated →
      r.statutoryMethodBan = .established) ∧
    (tool = .electronicTrapDevice → speciesResearch = .established → plantProtection = .negated →
      r.statutoryToolBan = .negated) ∧
    (method = .netCapture → speciesResearch = .established → plantProtection = .negated →
      r.statutoryMethodBan = .negated) := by
  have hnotEst : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have hnotNeg : ∀ a : FactStatus, a.not = .negated ↔ a = .established := by
    intro a; cases a <;> decide
  have handEst : ∀ a b : FactStatus,
      a.and b = .established ↔ a = .established ∧ b = .established :=
    FactStatus.and_eq_established_iff
  have handNeg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  simp only [huntingToolMethodBan]
  constructor
  · rw [handEst, hnotEst]
  constructor
  · rw [handEst, hnotEst]
  constructor
  · simp only [localRuleEffective, handEst]
    grind
  constructor
  · simp only [localRuleEffective, handEst]
    grind
  constructor
  · intro hPub
    have hEff : rule.countyOrAboveGovernment.and rule.published = .negated := by
      rw [handNeg]; exact Or.inr hPub
    rw [localRuleEffective, hEff]
    exact ⟨rfl, rfl⟩
  constructor
  · intro hTool hSpec hPlant
    rw [hTool, hSpec, hPlant]
    rfl
  constructor
  · intro hMethod hSpec hPlant
    rw [hMethod, hSpec, hPlant]
    rfl
  constructor
  · intro hTool hSpec hPlant
    rw [hTool, hSpec, hPlant]
    rfl
  · intro hMethod hSpec hPlant
    rw [hMethod, hSpec, hPlant]
    rfl

/-! ## 第821条：国家重点保护野生动物及其制品的交易例外、来源证明、检疫与展示展演 -/

@[legal_source] def art821p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 821, "1"⟩
  quotation := "禁止出售、购买、利用国家重点保护野生动物及其制品。"

@[legal_source] def art821p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 821, "2"⟩
  quotation := "因科学研究、人工繁育、公众展示展演、文物保护或者其他特殊情况，需要出售、购买、利用国家重点保护野生动物及其制品的，应当经依法批准，并按照规定取得和使用专用标识，保证可追溯。"

@[legal_source] def art821p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 821, "3"⟩
  quotation := "出售、利用有重要生态、科学、社会价值的陆生野生动物和地方重点保护野生动物及其制品的，应当提供狩猎、人工繁育、进出口等合法来源证明。"

@[legal_source] def art821p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 821, "4"⟩
  quotation := "出售本条第二款、第三款规定的野生动物的，还应当依法附有检疫证明。"

@[legal_source] def art821p5 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 821, "5"⟩
  quotation := "利用野生动物进行公众展示展演应当采取安全管理措施，并保障野生动物健康状态。"

@[legal_model] structure NationalKeyTransactionFacts where
  nationalKey : FactStatus
  sale : FactStatus
  purchase : FactStatus
  use : FactStatus
  specialPurpose : FactStatus
  approval : FactStatus
  markObtained : FactStatus
  markUsedAsPrescribed : FactStatus
  traceable : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure NationalKeyTransactionResult where
  authorized : FactStatus
  violation : FactStatus
  deriving DecidableEq, Repr

/-- 第二款例外路径由特殊目的、批准、取得专用标识、按规定使用专用标识、
可追溯五项共同构成；任一项被否定均不能进入该路径。 -/
@[legal_model] def nationalKeyTransaction (f : NationalKeyTransactionFacts) :
    NationalKeyTransactionResult :=
  let authorized :=
    (((f.specialPurpose.and f.approval).and f.markObtained).and
      f.markUsedAsPrescribed).and f.traceable
  { authorized := authorized
    violation :=
      (f.nationalKey.and ((f.sale.or f.purchase).or f.use)).and authorized.not }

@[legal_model] def nationalKeyTransactionModel :
    LegalModel (NationalKeyTransactionFacts → NationalKeyTransactionResult) :=
  ⟨{ source := art821p1
     supporting :=
       [⟨art821p2, .relatedProvision,
          "第二款为国家重点保护野生动物及其制品的出售、购买、利用设特殊目的、批准、专用标识与可追溯要求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家重点保护野生动物及其制品的出售、购买、利用受一般禁止；因法定特殊目的需要实施的，须经依法批准、按规定取得和使用专用标识并保证可追溯，五项共同构成例外路径。"
     scopeNote := "仅核第821条第1、2款；authorized 表示第二款例外条件齐备，不表示检疫、来源证明或其他手续当然齐备。购买、出售、利用三者分别判断，任一行为即触发。"
     assumptions := ["specialPurpose 表示属于科学研究、人工繁育、公众展示展演、文物保护或者其他特殊情况之一，后者由外部核定；专用标识的取得与按规定使用分别核定。"]
     externalFacts := ["是否属于国家重点保护野生动物及其制品，具体交易行为，特殊目的，批准，专用标识取得与使用，可追溯性。"] },
   nationalKeyTransaction⟩

@[legal_model] structure AncillaryTradeFacts where
  valuedTerrestrial : FactStatus
  localKey : FactStatus
  sale : FactStatus
  use : FactStatus
  purchase : FactStatus
  sourceProof : FactStatus
  coveredWildlife : FactStatus
  quarantine : FactStatus
  publicDisplay : FactStatus
  safetyMeasures : FactStatus
  healthGuaranteed : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure AncillaryTradeResult where
  sourceProofViolation : FactStatus
  quarantineViolation : FactStatus
  displayViolation : FactStatus
  deriving DecidableEq, Repr

/-- 第三款来源证明义务只列出售、利用，不列购买；第四款检疫义务以出售且
属于第二款、第三款规定的野生动物为要件；第五款公众展示展演义务同时要求
安全管理措施与健康状态。 -/
@[legal_model] def ancillaryTrade (f : AncillaryTradeFacts) : AncillaryTradeResult :=
  let sourceDuty := (f.valuedTerrestrial.or f.localKey).and (f.sale.or f.use)
  let quarantineDuty := f.sale.and f.coveredWildlife
  { sourceProofViolation := sourceDuty.and f.sourceProof.not
    quarantineViolation := quarantineDuty.and f.quarantine.not
    displayViolation := f.publicDisplay.and
      (f.safetyMeasures.not.or f.healthGuaranteed.not) }

@[legal_model] def ancillaryTradeModel :
    LegalModel (AncillaryTradeFacts → AncillaryTradeResult) :=
  ⟨{ source := art821p3
     supporting :=
       [⟨art821p4, .relatedProvision,
          "第四款规定出售第二款、第三款规定的野生动物还应附有检疫证明。"⟩,
        ⟨art821p5, .relatedProvision,
          "第五款规定公众展示展演应采安全管理措施并保障野生动物健康状态。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第三款对三有陆生或地方重点保护野生动物及其制品的出售、利用课以合法来源证明义务，不列购买；第四款对出售第二款、第三款规定的野生动物另课检疫证明；第五款对公众展示展演课以安全管理与健康保障义务。"
     scopeNote := "分别判断三项附随义务；coveredWildlife 表示所售野生动物属于第二款、第三款范围且属于本条第四款所称野生动物，具体范围由外部核定。"
     assumptions := ["sourceProof 表示已提供狩猎、人工繁育、进出口等合法来源证明；quarantine 表示已依法附有检疫证明；safetyMeasures 与 healthGuaranteed 分别表示采取安全管理措施和保障健康状态。"]
     externalFacts := ["对象是否属于三有陆生或地方重点保护野生动物及其制品，是否属于第二款、第三款范围，是否提供合法来源证明，是否附有检疫证明，是否公众展示展演，安全管理措施与健康状态。"] },
   ancillaryTrade⟩

/-- 第821条的核心判断：国家重点保护对象交易例外五项条件、一般保护对象来源
证明、出售检疫以及公众展示展演义务；购买不单独触第三款来源证明义务。 -/
theorem art821_trade_iff (n : NationalKeyTransactionFacts) (a : AncillaryTradeFacts) :
    let r := nationalKeyTransaction n
    let s := ancillaryTrade a
    (r.authorized = .established ↔
      n.specialPurpose = .established ∧ n.approval = .established ∧
      n.markObtained = .established ∧ n.markUsedAsPrescribed = .established ∧
      n.traceable = .established) ∧
    (r.violation = .established ↔
      n.nationalKey = .established ∧
      (n.sale = .established ∨ n.purchase = .established ∨ n.use = .established) ∧
      (n.specialPurpose = .negated ∨ n.approval = .negated ∨
       n.markObtained = .negated ∨ n.markUsedAsPrescribed = .negated ∨
       n.traceable = .negated)) ∧
    (s.sourceProofViolation = .established ↔
      (a.valuedTerrestrial = .established ∨ a.localKey = .established) ∧
      (a.sale = .established ∨ a.use = .established) ∧
      a.sourceProof = .negated) ∧
    (s.quarantineViolation = .established ↔
      a.sale = .established ∧ a.coveredWildlife = .established ∧
      a.quarantine = .negated) ∧
    (s.displayViolation = .established ↔
      a.publicDisplay = .established ∧
      (a.safetyMeasures = .negated ∨ a.healthGuaranteed = .negated)) ∧
    (a.purchase = .established → a.sale = .negated → a.use = .negated →
      s.sourceProofViolation = .negated) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have handNeg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnotEst : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have handEst : ∀ a b : FactStatus,
      a.and b = .established ↔ a = .established ∧ b = .established :=
    FactStatus.and_eq_established_iff
  simp only [nationalKeyTransaction, ancillaryTrade]
  constructor
  · simp only [handEst]
    grind
  constructor
  · simp only [handEst]
    rw [hnotEst, handNeg, handNeg, handNeg, handNeg, hor, hor]
    grind
  constructor
  · simp only [handEst]
    rw [hor, hor, hnotEst]
    grind
  constructor
  · simp only [handEst, hnotEst]
    grind
  constructor
  · simp only [handEst, hnotEst, hor]
  · intro hPurchase hSale hUse
    rw [hSale, hUse]
    have horNN : FactStatus.negated.or FactStatus.negated = FactStatus.negated := rfl
    have handRightNeg : ∀ x : FactStatus, x.and .negated = .negated := by
      intro x; cases x <;> rfl
    rw [horNN, handRightNeg]
    rfl

/-! ## 第822条第4款：禁止以收容救护为名买卖野生动物及其制品 -/

@[legal_source] def art822p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 822, "4"⟩
  quotation := "禁止以野生动物收容救护为名买卖野生动物及其制品。"

@[legal_model] structure RescueTradeFacts where
  sale : FactStatus
  purchase : FactStatus
  pretext : FactStatus
  deriving DecidableEq, Repr

/-- 买卖包括出售与购买；本条未设批准或其他例外，故不加入许可豁免参数。 -/
@[legal_model] def rescuePretextTrade (f : RescueTradeFacts) : FactStatus :=
  (f.sale.or f.purchase).and f.pretext

@[legal_model] def rescuePretextTradeModel :
    LegalModel (RescueTradeFacts → FactStatus) :=
  ⟨{ source := art822p4
     methods := [.literal]
     conclusion := "以野生动物收容救护为名买卖野生动物及其制品，不论是否属于国家重点保护或三有、地方重点保护野生动物，均受禁止；本条未设例外。"
     scopeNote := "仅核第822条第4款；不判断收容救护机构资格、实际救护行为或买卖双方主观目的。pretext 表示交易以收容救护为名，由外部核定。"
     assumptions := ["买卖包括出售与购买；本条未设批准或其他例外。"]
     externalFacts := ["是否存在出售或购买行为，交易是否以野生动物收容救护为名，对象是否野生动物及其制品。"] },
   rescuePretextTrade⟩

/-- 第822条第4款的禁止要件：出售或购买与“以收容救护为名”并存；真实救护
而无买卖，或买卖但不以收容救护为名，均不落入本款。 -/
theorem art822_rescue_pretext_iff (f : RescueTradeFacts) :
    (rescuePretextTrade f = .established ↔
      (f.sale = .established ∨ f.purchase = .established) ∧
      f.pretext = .established) ∧
    (f.pretext = .negated → rescuePretextTrade f = .negated) ∧
    (f.sale = .negated → f.purchase = .negated → rescuePretextTrade f = .negated) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have handRight : ∀ a : FactStatus, a.and .negated = .negated := by
    intro a; cases a <;> rfl
  constructor
  · simp only [rescuePretextTrade, FactStatus.and_eq_established_iff, hor]
  constructor
  · intro h
    rw [rescuePretextTrade, h, handRight]
  · intro hs hp
    rw [rescuePretextTrade, hs, hp]
    rfl

/-! ## 第825条第3款：野生动物遗传资源对外提供禁止与国际科研合作路径 -/

@[legal_source] def art825p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 825, "3"⟩
  quotation := "禁止向境外机构或者人员提供我国特有的野生动物遗传资源。开展国际科学研究合作的，应当依法取得批准，有我国科研机构、高等学校、企业及其研究人员实质性参与研究，按照规定提出国家共享惠益的方案，并遵守我国法律、行政法规的规定。"

@[legal_model] structure GeneticResourceFacts where
  foreignRecipient : FactStatus
  endemic : FactStatus
  provided : FactStatus
  internationalCooperation : FactStatus
  approval : FactStatus
  substantiveParticipation : FactStatus
  benefitSharingPlan : FactStatus
  lawCompliance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure GeneticResourceResult where
  cooperationRoute : FactStatus
  violation : FactStatus
  deriving DecidableEq, Repr

/-- 合作路径须同时具备国际合作、批准、我国主体实质性参与、国家共享惠益
方案和遵守我国法律行政法规五项；批准不能单独排除第一句的禁止。 -/
@[legal_model] def geneticResourceTransfer (f : GeneticResourceFacts) :
    GeneticResourceResult :=
  let route :=
    (((f.internationalCooperation.and f.approval).and f.substantiveParticipation).and
      f.benefitSharingPlan).and f.lawCompliance
  { cooperationRoute := route
    violation :=
      ((f.foreignRecipient.and f.endemic).and f.provided).and route.not }

@[legal_model] def geneticResourceTransferModel :
    LegalModel (GeneticResourceFacts → GeneticResourceResult) :=
  ⟨{ source := art825p3
     methods := [.literal]
     conclusion := "禁止向境外机构或者人员提供我国特有的野生动物遗传资源；开展国际科学研究合作的，须同时依法取得批准、有我国科研机构、高等学校、企业及其研究人员实质性参与研究、按规定提出国家共享惠益方案并遵守我国法律、行政法规，方进入合作路径。"
     scopeNote := "仅核第825条第3款；批准只是合作路径的必要条件之一，不能单独排除禁止。我国特有、实质性参与、国家共享惠益方案及遵守法律均由外部核定。"
     assumptions := ["substantiveParticipation 表示有我国科研机构、高等学校、企业及其研究人员实质性参与研究；benefitSharingPlan 表示按规定提出国家共享惠益方案；lawCompliance 表示遵守我国法律、行政法规。"]
     externalFacts := ["是否向境外机构或者人员提供，是否属于我国特有的野生动物遗传资源，是否开展国际科学研究合作，批准、实质性参与、惠益方案与守法情况。"] },
   geneticResourceTransfer⟩

/-- 第825条第3款的完整判断：合作路径五项条件；对外提供禁止的成立与
否定；批准单独存在但缺乏实质性参与仍构成违反；五项齐备则进入合作路径。 -/
theorem art825_genetic_resource_iff (f : GeneticResourceFacts) :
    let r := geneticResourceTransfer f
    (r.cooperationRoute = .established ↔
      f.internationalCooperation = .established ∧ f.approval = .established ∧
      f.substantiveParticipation = .established ∧ f.benefitSharingPlan = .established ∧
      f.lawCompliance = .established) ∧
    (r.violation = .established ↔
      f.foreignRecipient = .established ∧ f.endemic = .established ∧
      f.provided = .established ∧
      (f.internationalCooperation = .negated ∨ f.approval = .negated ∨
       f.substantiveParticipation = .negated ∨ f.benefitSharingPlan = .negated ∨
       f.lawCompliance = .negated)) ∧
    (f.foreignRecipient = .established → f.endemic = .established → f.provided = .established →
      f.internationalCooperation = .established → f.approval = .established →
      f.substantiveParticipation = .negated → r.violation = .established) ∧
    (f.foreignRecipient = .established → f.endemic = .established → f.provided = .established →
      f.internationalCooperation = .established → f.approval = .established →
      f.substantiveParticipation = .established → f.benefitSharingPlan = .established →
      f.lawCompliance = .established → r.violation = .negated) := by
  have handEst : ∀ a b : FactStatus,
      a.and b = .established ↔ a = .established ∧ b = .established :=
    FactStatus.and_eq_established_iff
  have handNeg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnotEst : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  simp only [geneticResourceTransfer]
  constructor
  · simp only [handEst]
    grind
  constructor
  · simp only [handEst]
    rw [hnotEst, handNeg, handNeg, handNeg, handNeg]
    grind
  constructor
  · intro hRec hEnd hPro hCoop hApp hPart
    rw [hRec, hEnd, hPro, hCoop, hApp, hPart]
    rfl
  · intro hRec hEnd hPro hCoop hApp hPart hPlan hLaw
    rw [hRec, hEnd, hPro, hCoop, hApp, hPart, hPlan, hLaw]
    rfl

/-! ## 第828条：野生动物致害综合防控、补偿与紧急避险不承担责任 -/

@[legal_source] def art828p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 828, "1"⟩
  quotation := "在野生动物致害严重区域，县级以上地方人民政府应当组织有关单位和个人积极开展野生动物致害综合防控，通过建设隔离防护设施、设置安全警示标志、强化监测预警、开展防护知识宣传等，科学预防野生动物可能造成的危害。"

@[legal_source] def art828p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 828, "2"⟩
  quotation := "因保护珍贵、濒危的陆生、水生野生动物和有重要生态、科学、社会价值的陆生野生动物，造成人员伤亡、农作物或者其他财产损失的，依法给予补偿。"

@[legal_source] def art828p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 828, "3"⟩
  quotation := "在野生动物危及人身安全的紧急情况下，采取措施造成野生动物损害的，依法不承担法律责任。"

@[legal_model] structure WildlifeDamageFacts where
  severeDamageArea : FactStatus
  preventionOrganized : FactStatus
  preciousEndangered : FactStatus
  valuedTerrestrial : FactStatus
  causedByProtection : FactStatus
  humanCasualty : FactStatus
  cropLoss : FactStatus
  otherPropertyLoss : FactStatus
  emergency : FactStatus
  measures : FactStatus
  wildlifeDamage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure WildlifeDamageResult where
  preventionDuty : FactStatus
  preventionBreach : FactStatus
  compensationDuty : FactStatus
  emergencyExemption : FactStatus
  deriving DecidableEq, Repr

/-- 三款分别判断：致害严重区域触发政府组织综合防控；因保护法定野生动物
造成人员伤亡、农作物或其他财产损失触发补偿；紧急情况下采取措施造成野生
动物损害触发不承担法律责任。补偿与紧急避险的方向不同，不互相替代。 -/
@[legal_model] def wildlifeDamageResponse (f : WildlifeDamageFacts) :
    WildlifeDamageResult :=
  let covered := f.preciousEndangered.or f.valuedTerrestrial
  let loss := (f.humanCasualty.or f.cropLoss).or f.otherPropertyLoss
  { preventionDuty := f.severeDamageArea
    preventionBreach := f.severeDamageArea.and f.preventionOrganized.not
    compensationDuty := (covered.and f.causedByProtection).and loss
    emergencyExemption := (f.emergency.and f.measures).and f.wildlifeDamage }

@[legal_model] def wildlifeDamageResponseModel :
    LegalModel (WildlifeDamageFacts → WildlifeDamageResult) :=
  ⟨{ source := art828p3
     supporting :=
       [⟨art828p1, .relatedProvision,
          "第一款规定野生动物致害严重区域县级以上地方人民政府组织综合防控。"⟩,
        ⟨art828p2, .relatedProvision,
          "第二款规定因保护法定野生动物造成人员伤亡、农作物或其他财产损失依法给予补偿。"⟩]
     methods := [.literal, .systematic]
     conclusion := "致害严重区域触发政府组织综合防控；因保护珍贵、濒危陆生水生野生动物或三有陆生野生动物造成法定损失触发补偿；野生动物危及人身安全的紧急情况下采取措施造成野生动物损害，依法不承担法律责任。"
     scopeNote := "分别判断三款；第二款补偿与第三款紧急避险不承担责任的对象和方向不同，不互相替代。预防措施的具体种类不在本模型内逐一强制。"
     assumptions := ["preventionOrganized 表示已组织有关单位和个人开展综合防控；causedByProtection 表示损失系因保护法定野生动物造成；emergency 表示野生动物危及人身安全的紧急情况；measures 表示采取措施；wildlifeDamage 表示造成野生动物损害。"]
     externalFacts := ["是否位于野生动物致害严重区域，是否已组织综合防控，野生动物类别，损失是否因保护造成及损失类型，是否存在危及人身安全的紧急情况、是否采取措施及是否造成野生动物损害。"] },
   wildlifeDamageResponse⟩

/-- 第828条三款的核心判断：预防义务与违反、补偿义务的成立与否定、紧急
避险不承担责任的成立与否定，以及补偿与紧急避险触发互不替代。 -/
theorem art828_damage_iff (f : WildlifeDamageFacts) :
    let r := wildlifeDamageResponse f
    (r.preventionDuty = .established ↔ f.severeDamageArea = .established) ∧
    (r.preventionBreach = .established ↔
      f.severeDamageArea = .established ∧ f.preventionOrganized = .negated) ∧
    (r.compensationDuty = .established ↔
      (f.preciousEndangered = .established ∨ f.valuedTerrestrial = .established) ∧
      f.causedByProtection = .established ∧
      (f.humanCasualty = .established ∨ f.cropLoss = .established ∨
       f.otherPropertyLoss = .established)) ∧
    (r.compensationDuty = .negated ↔
      (f.preciousEndangered = .negated ∧ f.valuedTerrestrial = .negated) ∨
      f.causedByProtection = .negated ∨
      (f.humanCasualty = .negated ∧ f.cropLoss = .negated ∧
       f.otherPropertyLoss = .negated)) ∧
    (r.emergencyExemption = .established ↔
      f.emergency = .established ∧ f.measures = .established ∧
      f.wildlifeDamage = .established) ∧
    (r.emergencyExemption = .negated ↔
      f.emergency = .negated ∨ f.measures = .negated ∨
      f.wildlifeDamage = .negated) ∧
    (f.preciousEndangered = .established → f.cropLoss = .established →
      f.causedByProtection = .established → f.emergency = .negated →
      r.compensationDuty = .established ∧ r.emergencyExemption = .negated) ∧
    (f.emergency = .established → f.measures = .established →
      f.wildlifeDamage = .established → f.preciousEndangered = .negated →
      f.valuedTerrestrial = .negated →
      r.emergencyExemption = .established ∧ r.compensationDuty = .negated) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  have handEst : ∀ a b : FactStatus,
      a.and b = .established ↔ a = .established ∧ b = .established :=
    FactStatus.and_eq_established_iff
  have handNeg : ∀ a b : FactStatus,
      a.and b = .negated ↔ a = .negated ∨ b = .negated := by
    intro a b; cases a <;> cases b <;> decide
  have hnotEst : ∀ a : FactStatus, a.not = .established ↔ a = .negated := by
    intro a; cases a <;> decide
  have horLeftEst : ∀ a : FactStatus, FactStatus.established.or a = FactStatus.established :=
    fun _ => rfl
  have horRightEst : ∀ a : FactStatus, a.or FactStatus.established = FactStatus.established := by
    intro a; cases a <;> rfl
  simp only [wildlifeDamageResponse]
  constructor
  · simp
  constructor
  · simp only [handEst, hnotEst]
  constructor
  · simp only [handEst]
    rw [hor, hor]
    grind
  constructor
  · simp only [handNeg, FactStatus.or_eq_negated_iff]
    grind
  constructor
  · simp only [handEst]
    grind
  constructor
  · simp only [handNeg]
    grind
  constructor
  · intro hPre hCrop hCause hEm
    rw [hPre, hCrop, hCause, hEm]
    simp only [horLeftEst, horRightEst]
    exact ⟨rfl, rfl⟩
  · intro hEm hMe hDmg hPre hVal
    rw [hEm, hMe, hDmg, hPre, hVal]
    exact ⟨rfl, rfl⟩

end CnLaw.Semantics.Ecology.EcologicalCode.WildlifeProtection
