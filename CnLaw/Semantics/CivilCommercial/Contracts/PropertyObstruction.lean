import Std
import CnLaw.Kernel.Interpretation

/-!
# PropertyObstruction

最高人民法院关于审理物业服务纠纷案件适用法律若干问题的解释
第1条（2020-12-23修正，2021-01-01施行）。

法源：
https://www.court.gov.cn/zixun/xiangqing/282621.html

主法：
《中华人民共和国民法典》第179、937、939、942条，
2020-05-28通过，2021-01-01施行。
https://www.court.gov.cn/zixun/xiangqing/233181.html

S1：规范违反与实际妨碍分别核验。
S2：停止侵害、排除妨碍、恢复原状分别核验。

证据未知不等于事实不存在。
不计算损失，不自动授权强制措施，不裁断解释第4条。
-/

namespace CnLaw.Semantics.PropertyObstruction

/-- 法律事实的三值证据状态。 -/
inductive Evidence where
  | no
  | unknown
  | yes
  deriving DecidableEq, Repr

private def evAnd : Evidence → Evidence → Evidence
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

private def evOr : Evidence → Evidence → Evidence
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

private theorem evAnd_yes (a b : Evidence) :
    evAnd a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

private theorem evOr_yes (a b : Evidence) :
    evOr a b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

private theorem evAnd_no_left (a : Evidence) :
    evAnd .no a = .no := rfl

private theorem evAnd_no_right (a : Evidence) :
    evAnd a .no = .no := by
  cases a <;> rfl

/--
同一具体行为的事实输入。

versionApplicable:
  已确认本次适用民法典及2020年修正版本。
  不以诉讼日期自动决定实体法时间效力。

provider:
  请求人具有与争议物业服务事项相对应的物业服务人资格。
  不要求物业服务人已全面履行全部合同义务。

contractBinding:
  被援引的合同义务依法对该业主具有约束力。

contractBreach:
  该行为违反所援引的合同义务。

ordinaryLegalBreach:
  违反法律、法规的行为，不限于942条第2款类型。

qualifying942Breach:
  属于942条第2款治安、环保、消防等法律法规违反行为。

covenantBreach:
  违反具有约束力的管理规约。

actualObstruction:
  同一行为实际妨碍相关物业服务与管理。
  不要求已经产生可量化的经济损失。

其余字段用于分别判断救济方式。
-/
structure Facts where
  versionApplicable : Evidence
  provider : Evidence
  owner : Evidence
  contractBinding : Evidence
  contractBreach : Evidence
  ordinaryLegalBreach : Evidence
  qualifying942Breach : Evidence
  covenantBreach : Evidence
  actualObstruction : Evidence
  inServiceArea : Evidence
  ongoingInfringement : Evidence
  concreteRecurrence : Evidence
  persistentObstacle : Evidence
  alteredCondition : Evidence
  restorationAppropriate : Evidence
  deriving DecidableEq, Repr

/-- 第1条中的合同违反与规范违反是选择关系。 -/
def violation (f : Facts) : Evidence :=
  evOr
    (evAnd f.contractBinding f.contractBreach)
    (evOr
      (evOr f.ordinaryLegalBreach f.qualifying942Breach)
      f.covenantBreach)

/--
解释第1条共同实体要件。
不含具体请求及救济对应性。
-/
def gate (f : Facts) : Evidence :=
  evAnd f.versionApplicable
    (evAnd f.provider
      (evAnd f.owner
        (evAnd (violation f) f.actualObstruction)))

/-- S1：共同要件成立的完整全称刻画。 -/
theorem art1_gate_iff (f : Facts) :
    gate f = .yes ↔
      f.versionApplicable = .yes ∧
      f.provider = .yes ∧
      f.owner = .yes ∧
      ((f.contractBinding = .yes ∧
        f.contractBreach = .yes) ∨
       ((f.ordinaryLegalBreach = .yes ∨
         f.qualifying942Breach = .yes) ∨
        f.covenantBreach = .yes)) ∧
      f.actualObstruction = .yes := by
  simp only [gate, violation, evAnd_yes, evOr_yes]

/-- 明确不存在实际妨碍时，违反规范不足以成立第1条共同要件。 -/
theorem art1_no_obstruction
    (f : Facts)
    (h : f.actualObstruction = .no) :
    gate f = .no := by
  simp only [gate, h, evAnd_no_right]

/-- 不存在任何适用的违反行为时，妨碍事实本身不足。 -/
theorem art1_no_violation
    (f : Facts)
    (h : violation f = .no) :
    gate f = .no := by
  simp only [gate, h, evAnd_no_left, evAnd_no_right]

/-- 其他共同要件均成立，但实际妨碍缺乏证据。 -/
theorem art1_obstruction_evidence_missing
    (f : Facts)
    (hv : f.versionApplicable = .yes)
    (hp : f.provider = .yes)
    (ho : f.owner = .yes)
    (hb : violation f = .yes)
    (hx : f.actualObstruction = .unknown) :
    gate f = .unknown := by
  simp [gate, hv, hp, ho, hb, hx, evAnd]

/-- 合同路径不成立不妨碍独立的法律法规违反路径。 -/
theorem art1_legal_route_independent
    (f : Facts)
    (h : f.ordinaryLegalBreach = .yes) :
    violation f = .yes := by
  apply (evOr_yes _ _).mpr
  right
  apply (evOr_yes _ _).mpr
  left
  exact (evOr_yes _ _).mpr (Or.inl h)

/-- 仅有不具约束力的合同条款且无其他违反依据，不成立违反要件。 -/
theorem art1_unbinding_contract_insufficient
    (f : Facts)
    (hb : f.contractBinding = .no)
    (hl : f.ordinaryLegalBreach = .no)
    (hq : f.qualifying942Breach = .no)
    (hc : f.covenantBreach = .no) :
    violation f = .no := by
  simp [violation, hb, hl, hq, hc, evAnd, evOr]

inductive Remedy where
  | stopInfringement
  | removeObstruction
  | restoreCondition
  deriving DecidableEq, Repr

/--
停止侵害的两种候选解释。
均须满足第1条实际妨碍等共同要件。
-/
inductive StopPolicy where
  | strict
  | preventive
  deriving DecidableEq, Repr

/--
一项具体请求。

requested：物业服务人是否提出该项请求。
correspondence：该具体请求的范围、内容与行为及后果
是否具有对应性，由外部事实和法律判断提供。
-/
structure Request where
  kind : Remedy
  requested : Evidence
  correspondence : Evidence
  deriving DecidableEq, Repr

/--
不同责任方式所对应的事实条件。

恢复原状须分别判断状态改变以及恢复的适当性。
restorationAppropriate不等于经济损失数额。
-/
def fit (policy : StopPolicy)
    (f : Facts) (kind : Remedy) : Evidence :=
  match kind with
  | .stopInfringement =>
      match policy with
      | .strict => f.ongoingInfringement
      | .preventive =>
          evOr f.ongoingInfringement f.concreteRecurrence
  | .removeObstruction =>
      f.persistentObstacle
  | .restoreCondition =>
      evAnd f.alteredCondition f.restorationAppropriate

/--
对单项责任请求的司法支持判断。

yes：本模型所列实体要件成立。
no：存在明确不成立的要件。
unknown：无已知否定要件，但仍缺少必要证据。

不表示完整诉讼裁判，不决定其他法律依据下的请求权。
-/
def support (policy : StopPolicy)
    (f : Facts) (r : Request) : Evidence :=
  evAnd (gate f)
    (evAnd r.requested
      (evAnd r.correspondence (fit policy f r.kind)))

/-- S2：具体请求的完整支持条件。 -/
theorem art1_support_iff
    (policy : StopPolicy) (f : Facts) (r : Request) :
    support policy f r = .yes ↔
      (f.versionApplicable = .yes ∧
       f.provider = .yes ∧
       f.owner = .yes ∧
       ((f.contractBinding = .yes ∧
         f.contractBreach = .yes) ∨
        ((f.ordinaryLegalBreach = .yes ∨
          f.qualifying942Breach = .yes) ∨
         f.covenantBreach = .yes)) ∧
       f.actualObstruction = .yes) ∧
      r.requested = .yes ∧
      r.correspondence = .yes ∧
      fit policy f r.kind = .yes := by
  simp only [support, evAnd_yes, art1_gate_iff]

/-- 严格停止侵害模型的全称条件。 -/
theorem art1_stop_strict_iff
    (f : Facts) (requested correspondence : Evidence) :
    support .strict f
        ⟨.stopInfringement, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧
      requested = .yes ∧
      correspondence = .yes ∧
      f.ongoingInfringement = .yes := by
  simp only [support, fit, evAnd_yes]

/-- 预防性候选模型仍保留第1条共同要件。 -/
theorem art1_stop_preventive_iff
    (f : Facts) (requested correspondence : Evidence) :
    support .preventive f
        ⟨.stopInfringement, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧
      requested = .yes ∧
      correspondence = .yes ∧
      (f.ongoingInfringement = .yes ∨
       f.concreteRecurrence = .yes) := by
  simp only [support, fit, evAnd_yes, evOr_yes]

/-- 排除妨碍与停止侵害分别核验。 -/
theorem art1_remove_iff
    (policy : StopPolicy) (f : Facts)
    (requested correspondence : Evidence) :
    support policy f
        ⟨.removeObstruction, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧
      requested = .yes ∧
      correspondence = .yes ∧
      f.persistentObstacle = .yes := by
  simp only [support, fit, evAnd_yes]

/-- 恢复原状具有独立的状态及适当性条件。 -/
theorem art1_restore_iff
    (policy : StopPolicy) (f : Facts)
    (requested correspondence : Evidence) :
    support policy f
        ⟨.restoreCondition, requested, correspondence⟩ = .yes ↔
      gate f = .yes ∧
      requested = .yes ∧
      correspondence = .yes ∧
      f.alteredCondition = .yes ∧
      f.restorationAppropriate = .yes := by
  simp only [support, fit, evAnd_yes]

/-- 实际妨碍不存在时，任一候选解释下均不能支持本条请求。 -/
theorem art1_support_no_obstruction
    (policy : StopPolicy) (f : Facts) (r : Request)
    (h : f.actualObstruction = .no) :
    support policy f r = .no := by
  rw [support, art1_no_obstruction f h]
  rfl

/-- 未提出该项请求，不产生该项请求的肯定支持输出。 -/
theorem art1_unrequested_remedy
    (policy : StopPolicy) (f : Facts) (r : Request)
    (h : r.requested = .no) :
    support policy f r = .no := by
  simp only [support, h, evAnd_no_left, evAnd_no_right]

/-- 已确定具体措施不具有对应性。 -/
theorem art1_noncorresponding_remedy
    (policy : StopPolicy) (f : Facts) (r : Request)
    (h : r.correspondence = .no) :
    support policy f r = .no := by
  simp only [support, h, evAnd_no_left, evAnd_no_right]

/-- 对应性证据不足，不得静默输出支持或实体否定。 -/
theorem art1_correspondence_evidence_missing
    (policy : StopPolicy) (f : Facts) (r : Request)
    (hg : gate f = .yes)
    (hr : r.requested = .yes)
    (hc : r.correspondence = .unknown)
    (hf : fit policy f r.kind = .yes) :
    support policy f r = .unknown := by
  simp [support, hg, hr, hc, hf, evAnd]

/-- 责任方式自身的事实证据不足。 -/
theorem art1_remedy_evidence_missing
    (policy : StopPolicy) (f : Facts) (r : Request)
    (hg : gate f = .yes)
    (hr : r.requested = .yes)
    (hc : r.correspondence = .yes)
    (hf : fit policy f r.kind = .unknown) :
    support policy f r = .unknown := by
  simp [support, hg, hr, hc, hf, evAnd]

/-- 改变停止侵害的解释口径，不改变排除妨碍请求的输出。 -/
theorem art1_remove_policy_invariant
    (f : Facts) (requested correspondence : Evidence) :
    support .strict f
        ⟨.removeObstruction, requested, correspondence⟩ =
    support .preventive f
        ⟨.removeObstruction, requested, correspondence⟩ := by
  rfl

/-- 改变停止侵害的解释口径，不改变恢复原状请求的输出。 -/
theorem art1_restore_policy_invariant
    (f : Facts) (requested correspondence : Evidence) :
    support .strict f
        ⟨.restoreCondition, requested, correspondence⟩ =
    support .preventive f
        ⟨.restoreCondition, requested, correspondence⟩ := by
  rfl

/-! ## 民法典第942条第2款衔接 -/

/--
942条第2款的义务触发范围。
不要求行为人必须是业主，也不要求已形成实际妨碍。
-/
def scope942 (f : Facts) : Evidence :=
  evAnd f.versionApplicable
    (evAnd f.provider
      (evAnd f.inServiceArea f.qualifying942Breach))

structure Action942 where
  timelyReasonableRestraint : Evidence
  reportedToAuthority : Evidence
  assistedHandling : Evidence
  deriving DecidableEq, Repr

/--
仅判断制止措施是否满足本款所模型化的范围及合理及时条件。
不是行政强制、私力拆除或其他具体权限的授权规则。
-/
def restraint942
    (f : Facts) (a : Action942) : Evidence :=
  evAnd (scope942 f) a.timelyReasonableRestraint

/-- 942条第2款三项义务的履行分别输入、共同核验。 -/
def performance942
    (f : Facts) (a : Action942) : Evidence :=
  evAnd (scope942 f)
    (evAnd a.timelyReasonableRestraint
      (evAnd a.reportedToAuthority a.assistedHandling))

theorem art942_scope_iff (f : Facts) :
    scope942 f = .yes ↔
      f.versionApplicable = .yes ∧
      f.provider = .yes ∧
      f.inServiceArea = .yes ∧
      f.qualifying942Breach = .yes := by
  simp only [scope942, evAnd_yes]

theorem art942_restraint_iff
    (f : Facts) (a : Action942) :
    restraint942 f a = .yes ↔
      scope942 f = .yes ∧
      a.timelyReasonableRestraint = .yes := by
  simp only [restraint942, evAnd_yes]

theorem art942_performance_iff
    (f : Facts) (a : Action942) :
    performance942 f a = .yes ↔
      scope942 f = .yes ∧
      a.timelyReasonableRestraint = .yes ∧
      a.reportedToAuthority = .yes ∧
      a.assistedHandling = .yes := by
  simp only [performance942, evAnd_yes]

/--
跨条一致性：
942条义务已经触发，但实际妨碍不存在，
不因此获得解释第1条的请求支持。
-/
theorem art942_without_art1_obstruction
    (policy : StopPolicy) (f : Facts) (r : Request)
    (hs : scope942 f = .yes)
    (ho : f.actualObstruction = .no) :
    scope942 f = .yes ∧ support policy f r = .no :=
  ⟨hs, art1_support_no_obstruction policy f r ho⟩

/-- 已及时合理制止，但报告证据缺失。 -/
theorem art942_report_evidence_missing
    (f : Facts) (a : Action942)
    (hs : scope942 f = .yes)
    (ht : a.timelyReasonableRestraint = .yes)
    (hr : a.reportedToAuthority = .unknown)
    (ha : a.assistedHandling = .yes) :
    performance942 f a = .unknown := by
  simp [performance942, hs, ht, hr, ha, evAnd]

/-! ## 合成场景：不是裁判事实 -/

def baseCase : Facts :=
  { versionApplicable := .yes
    provider := .yes
    owner := .yes
    contractBinding := .yes
    contractBreach := .yes
    ordinaryLegalBreach := .no
    qualifying942Breach := .no
    covenantBreach := .no
    actualObstruction := .yes
    inServiceArea := .yes
    ongoingInfringement := .yes
    concreteRecurrence := .no
    persistentObstacle := .yes
    alteredCondition := .yes
    restorationAppropriate := .yes }

def stopClaim : Request :=
  ⟨.stopInfringement, .yes, .yes⟩

def removeClaim : Request :=
  ⟨.removeObstruction, .yes, .yes⟩

def restoreClaim : Request :=
  ⟨.restoreCondition, .yes, .yes⟩

/-- 第1条成立不蕴含942条第2款必然触发。 -/
theorem art1_does_not_imply_art942 :
    ∃ f : Facts,
      support .strict f stopClaim = .yes ∧
      scope942 f = .no := by
  refine ⟨baseCase, ?_, ?_⟩ <;> decide

/-- 实际妨碍单变量反例。 -/
example :
    gate baseCase = .yes ∧
    gate { baseCase with actualObstruction := .no } = .no ∧
    gate { baseCase with actualObstruction := .unknown } =
      .unknown := by
  decide

/-- 合同绑定与合同违反不能混同。 -/
example :
    gate baseCase = .yes ∧
    gate { baseCase with contractBinding := .no } = .no := by
  decide

/-- 存在妨碍但无任何适用违反依据。 -/
example :
    gate { baseCase with contractBreach := .no } = .no := by
  decide

/-- 单独改变停止侵害事实，不影响其他两种责任。 -/
example :
    let f := { baseCase with ongoingInfringement := .no }
    support .strict baseCase stopClaim = .yes ∧
    support .strict f stopClaim = .no ∧
    support .strict f removeClaim = .yes ∧
    support .strict f restoreClaim = .yes := by
  decide

/-- 单独改变持续障碍事实。 -/
example :
    let f := { baseCase with persistentObstacle := .no }
    support .strict baseCase removeClaim = .yes ∧
    support .strict f removeClaim = .no ∧
    support .strict f stopClaim = .yes ∧
    support .strict f restoreClaim = .yes := by
  decide

/-- 单独改变恢复原状适当性。 -/
example :
    let f := { baseCase with restorationAppropriate := .no }
    support .strict baseCase restoreClaim = .yes ∧
    support .strict f restoreClaim = .no ∧
    support .strict f stopClaim = .yes ∧
    support .strict f removeClaim = .yes := by
  decide

/-- 单独改变具体请求的对应性证据。 -/
example :
    support .strict baseCase restoreClaim = .yes ∧
    support .strict baseCase
      { restoreClaim with correspondence := .unknown } =
      .unknown := by
  decide

/-- 942条范围内的违反行为，不自动证明实际妨碍。 -/
example :
    let f := { baseCase with qualifying942Breach := .yes }
    scope942 f = .yes ∧
    scope942 { f with actualObstruction := .no } = .yes ∧
    support .strict
      { f with actualObstruction := .no } stopClaim = .no := by
  decide

/-- 合理制止不自动证明报告、协助义务已经履行。 -/
example :
    let f := { baseCase with qualifying942Breach := .yes }
    let a : Action942 := ⟨.yes, .yes, .yes⟩
    restraint942 f a = .yes ∧
    performance942 f a = .yes ∧
    restraint942 f { a with reportedToAuthority := .no } =
      .yes ∧
    performance942 f { a with reportedToAuthority := .no } =
      .no := by
  decide

/-- 修正版本的适用性未知，不自动适用现行版本。 -/
example :
    gate { baseCase with versionApplicable := .unknown } =
      .unknown := by
  decide

/-! ## 多解释边界：停止后存在具体再次发生危险 -/

def pausedCase : Facts :=
  { baseCase with
    ongoingInfringement := .no
    concreteRecurrence := .yes }

/--
严格停止说候选。
unverified表示尚未完成专门法学复核，
不是对该口径权威效力的确认。
-/
def strictCandidate :
    CnLaw.Interpretation.Candidate Facts :=
  { id := "property-obstruction-stop-strict"
    provisionId := "property_service_interp#art1"
    methods := [.literal, .systematic]
    basis :=
      { kind := .judicialInterpretation
        sourceTitle := "物业服务纠纷司法解释第1条"
        documentNumber := "法释〔2020〕17号"
        effectiveDate := some 20210101
        scopeNote := "停止侵害的持续行为口径，待复核" }
    status := .unverified
    applies := fun f => gate f = .yes
    holds := fun f =>
      support .strict f stopClaim = .yes }

/--
预防性扩张候选。
结合民法典179、1167条讨论再次侵害风险，
并不据此直接认定1167条的独立侵权请求权成立。
-/
def preventiveCandidate :
    CnLaw.Interpretation.Candidate Facts :=
  { id := "property-obstruction-stop-preventive"
    provisionId := "property_service_interp#art1"
    methods := [.systematic, .purposive]
    basis :=
      { kind := .judicialInterpretation
        sourceTitle := "物业服务纠纷司法解释第1条"
        documentNumber := "法释〔2020〕17号"
        effectiveDate := some 20210101
        scopeNote := "结合民法典179、1167条讨论预防性救济，待复核" }
    status := .unverified
    applies := fun f => gate f = .yes
    holds := fun f =>
      support .preventive f stopClaim = .yes }

/-- 两种候选解释在共同适用域内存在具体分歧。 -/
theorem art1_stop_interpretation_disagreement :
    CnLaw.Interpretation.DisagreeOn
      (fun f : Facts => gate f = .yes)
      strictCandidate.holds
      preventiveCandidate.holds := by
  refine ⟨pausedCase, ?_, ?_⟩
  · decide
  · right
    change support .preventive pausedCase stopClaim = .yes ∧
      ¬ support .strict pausedCase stopClaim = .yes
    decide

/-- 单独改变再次发生危险，严格模型保持不变。 -/
example :
    support .strict pausedCase stopClaim = .no ∧
    support .strict
      { pausedCase with concreteRecurrence := .no }
      stopClaim = .no ∧
    support .preventive pausedCase stopClaim = .yes ∧
    support .preventive
      { pausedCase with concreteRecurrence := .no }
      stopClaim = .no := by
  decide

/-- 待复核候选不能冒充已确认的现行解释。 -/
theorem art1_candidates_not_current :
    strictCandidate.isCurrent = false ∧
    preventiveCandidate.isCurrent = false := by
  decide

end CnLaw.Semantics.PropertyObstruction
