import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-
# 中华人民共和国森林法：木材经营加工台账义务与法律责任衔接（第65、66、70、78条）

法源：中华人民共和国森林法（2019年12月28日修订，2020年7月1日起施行；全国骨架
law_id `cn_07_002`，`CnLawNational.S.Ecology.S002`）。公开官方来源：国家法律法规数据库
https://flk.npc.gov.cn/ ，核对日期 2026-12-15。

本模块依次核验：
- 第65条第一句：木材经营加工企业应当建立原料和产品出入库台账；
- 第65条第二句：任何单位和个人不得收购、加工、运输明知是盗伐、滥伐等非法来源的林木；
- 第66条：县级以上人民政府林业主管部门的监督检查与依法查处职责；
- 第70条第2款：应作出行政处罚决定而未作出时，上级主管部门的责令或直接处罚权限；
- 第78条：收购、加工、运输明知是非法来源林木的责令停止、没收与价款三倍以下罚款。

共用口径：台账是否建立、是否明知非法来源、是否实施收购加工运输、价款及拟罚款金额均以
`FactStatus`、`Option Nat` 与非负整数分表示；未知事实保留待定，不强行肯定或否定。价格口径
以“分”计，仅比较三倍以下上限，不将不处罚编码成罚款。

未建模边界：不判断台账具体项目、保存期限或会计口径，不判断盗伐/滥伐等非法来源的实体认定，
不枚举第70条至第81条全部处罚条款；第70条第2款在本模块仅以第78条作为已建模的具体处罚依据，
不覆盖未建模的其他处罚条款，也不判断其他法律、行政法规或地方性法规是否另设处罚。
待法学复核：第65条第一句台账义务违反在本法内缺少直接可罚后果的衔接线索（131b2ed7fa42）。
-/
namespace CnLaw.Semantics.Forestry
open CnLaw CnLaw.Organization

/-! ## 第65条：台账义务与非法来源林木禁止 -/

/-- 第65条第一句（该条仅有一款）。 -/
@[legal_source] def art65s1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_002", "2020-07-01", 65, "1"⟩
  quotation := "木材经营加工企业应当建立原料和产品出入库台账。"

/-- 第65条第二句（与第一句同属第1款，对照全国骨架仅登记段号 "1"）。 -/
@[legal_source] def art65s2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_002", "2020-07-01", 65, "1"⟩
  quotation := "任何单位和个人不得收购、加工、运输明知是盗伐、滥伐等非法来源的林木。"

@[legal_source] def art66 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_002", "2020-07-01", 66, "1"⟩
  quotation := "县级以上人民政府林业主管部门依照本法规定，对森林资源的保护、修复、利用、更新等进行监督检查，依法查处破坏森林资源等违法行为。"

@[legal_source] def art70p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_002", "2020-07-01", 70, "2"⟩
  quotation := "依照本法规定应当作出行政处罚决定而未作出的，上级主管部门有权责令下级主管部门作出行政处罚决定或者直接给予行政处罚。"

@[legal_source] def art78 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_002", "2020-07-01", 78, "1"⟩
  quotation := "违反本法规定，收购、加工、运输明知是盗伐、滥伐等非法来源的林木的，由县级以上人民政府林业主管部门责令停止违法行为，没收违法收购、加工、运输的林木或者变卖所得，可以处违法收购、加工、运输林木价款三倍以下的罚款。"

/-- 统一事实输入。`ledgerEstablished` 表示原料和产品出入库台账均已建立；
`knowinglyIllegalSource` 为“明知”要件的外部核定状态；`companionPenaltyExists` 表示
已建模的本法责任条款之外是否有配套规范对未建台账另设处罚，属未经核实的外部事实。 -/
@[legal_model] structure TimberCase where
  timberEnterprise : FactStatus
  ledgerEstablished : FactStatus
  knowinglyIllegalSource : FactStatus
  acquiredProcessedTransported : FactStatus
  competentAuthority : FactStatus
  superiorAuthority : FactStatus
  penaltyDecisionNotMade : FactStatus
  companionPenaltyExists : FactStatus
  priceFen : Option Nat
  proposedFineFen : Nat

/-- 第65条第一句输出：台账义务因企业身份触发，违反以未建立台账表示。 -/
@[legal_model] structure LedgerDutyOutcome where
  dutyActive : FactStatus
  breach : FactStatus

@[legal_model] def ledgerDuty (c : TimberCase) : LedgerDutyOutcome :=
  { dutyActive := c.timberEnterprise
    breach := FactStatus.and c.timberEnterprise (FactStatus.not c.ledgerEstablished) }

@[legal_model] def ledgerDutyBinding : LegalModel (TimberCase → LedgerDutyOutcome) :=
  ⟨{ source := art65s1, methods := [.literal]
     conclusion := "木材经营加工企业负有建立原料和产品出入库台账的作为义务；该义务不因企业规模或是否已受检查而免除。"
     scopeNote := "只判断第65条第一句义务是否存在及是否未建立台账，不直接规定法律后果，不判断台账内容格式。"
     externalFacts := ["企业是否属于木材经营加工企业、是否已建立原料和产品出入库台账。"] },
   ledgerDuty⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem ledgerDuty_iff (c : TimberCase) :
    ((ledgerDuty c).dutyActive = .established ↔ c.timberEnterprise = .established) ∧
    ((ledgerDuty c).breach = .established ↔
      c.timberEnterprise = .established ∧ c.ledgerEstablished = .negated) := by
  cases he : c.timberEnterprise <;> cases hl : c.ledgerEstablished <;>
    simp [ledgerDuty, he, hl, FactStatus.and, FactStatus.not]

/-- 第65条第二句禁止行为：须同时具备实施收购、加工或运输与“明知”非法来源两项要件。 -/
@[legal_model] def illegalSourceBreach (c : TimberCase) : FactStatus :=
  FactStatus.and c.acquiredProcessedTransported c.knowinglyIllegalSource

@[legal_model] def illegalSourceBreachBinding : LegalModel (TimberCase → FactStatus) :=
  ⟨{ source := art65s2, methods := [.literal]
     conclusion := "任何单位和个人不得收购、加工、运输明知是盗伐、滥伐等非法来源的林木；行为与明知要件并列。"
     scopeNote := "只判断禁止规范违反状态，不判断行政处罚后果，也不把“明知”推定为当然具备。"
     externalFacts := ["是否实施收购、加工、运输行为，以及是否明知林木为盗伐、滥伐等非法来源。"] },
   illegalSourceBreach⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem illegalSourceBreach_iff (c : TimberCase) :
    illegalSourceBreach c = .established ↔
      c.acquiredProcessedTransported = .established ∧
        c.knowinglyIllegalSource = .established := by
  rcases c with ⟨e, l, k, a, ca, sa, nd, cp, p, f⟩
  cases a <;> cases k <;> simp [illegalSourceBreach, FactStatus.and_eq_established_iff]

/-! ## 第66条：监督检查职责本身不等于处罚条款 -/

@[legal_model] structure SupervisionCase where
  forestryDept : FactStatus
  withinStatutoryScope : FactStatus

@[legal_model] def supervisionAuthority (c : SupervisionCase) : FactStatus :=
  FactStatus.and c.forestryDept c.withinStatutoryScope

@[legal_model] def supervisionBinding : LegalModel (SupervisionCase → FactStatus) :=
  ⟨{ source := art66, methods := [.literal]
     conclusion := "县级以上人民政府林业主管部门在法定职责范围内对森林资源保护、修复、利用、更新等实施监督检查并依法查处违法行为。"
     scopeNote := "仅确认监督检查与依法查处职责，不据此创设具体违法行为处罚种类或幅度；处罚须另有本法责任条款。"
     externalFacts := ["主体是否县级以上人民政府林业主管部门、是否属于法定监督检查事项范围。"] },
   supervisionAuthority⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem supervisionAuthority_iff (c : SupervisionCase) :
    supervisionAuthority c = .established ↔
      c.forestryDept = .established ∧ c.withinStatutoryScope = .established := by
  rcases c with ⟨d, s⟩
  cases d <;> cases s <;> decide

/-! ## 第78条：明知非法来源林木经营的行政后果与三倍以下罚则 -/

/-- 第78条输出：责令停止与没收为义务性后果；罚款为“可以处”且以价款三倍为上限。 -/
@[legal_model] structure Art78Outcome where
  stopOrderDue : FactStatus
  confiscationDue : FactStatus
  finePermitted : FactStatus

@[legal_model] def art78Remedy (c : TimberCase) : Art78Outcome :=
  let breach := illegalSourceBreach c
  let base := FactStatus.and breach c.competentAuthority
  let fineGround :=
    match c.priceFen with
    | none =>
        match breach with
        | .negated => .negated
        | _ => .undetermined
    | some price =>
        FactStatus.and breach
          (FactStatus.ofBool (decide (c.proposedFineFen ≤ 3 * price)))
  { stopOrderDue := base
    confiscationDue := base
    finePermitted := FactStatus.and c.competentAuthority fineGround }

@[legal_model] def art78Binding : LegalModel (TimberCase → Art78Outcome) :=
  ⟨{ source := art78, methods := [.literal, .systematic]
     supporting := [⟨art65s2, .relatedProvision, "第78条以违反第65条第二句禁止性规定为处罚前提。"⟩]
     conclusion := "违反第65条第二句时，林业主管部门责令停止违法行为、没收林木或变卖所得；可以按林木价款三倍以下罚款，三倍含本数。"
     scopeNote := "只判断第78条后果触发与罚款上限，价款未核定时罚款许可保留待定，不推断必须并处罚款。"
     assumptions := ["价款与拟罚款金额均以非负整数分计，零基数仅作边界验算。"]
     externalFacts := ["非法来源林木的收购/加工/运输事实、明知、主管部门身份、经核定价款及拟处罚金额。"] },
   art78Remedy⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art78Remedy_iff (c : TimberCase) :
    (art78Remedy c).stopOrderDue = .established ↔
      c.acquiredProcessedTransported = .established ∧
        c.knowinglyIllegalSource = .established ∧ c.competentAuthority = .established := by
  rcases c with ⟨e, l, k, a, ca, sa, nd, cp, p, f⟩
  cases a <;> cases k <;> cases ca <;>
    simp [art78Remedy, illegalSourceBreach, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem art78_fine_boundaries (p : Nat) :
    let base : TimberCase :=
      ⟨.established, .established, .established, .established, .established, .established,
        .negated, .established, some p, 3 * p⟩
    (art78Remedy base).finePermitted = .established ∧
    (art78Remedy { base with proposedFineFen := 3 * p + 1 }).finePermitted = .negated ∧
    (art78Remedy { base with priceFen := none }).finePermitted = .undetermined := by
  have hgt : ¬ (3 * p + 1 ≤ 3 * p) := by omega
  simp [art78Remedy, illegalSourceBreach, FactStatus.and, FactStatus.ofBool, hgt]

/-- 防误报；不作为缺陷入库；待法学复核。
价款未核定且违法行为成立时，不得把罚款许可当作已成立；违法行为被否定时罚款许可为否定。 -/
theorem art78_unverified_price (c : TimberCase) (hPrice : c.priceFen = none)
    (hIllegal : illegalSourceBreach c = .established)
    (hAuthority : c.competentAuthority = .established) :
    (art78Remedy c).finePermitted = .undetermined := by
  unfold art78Remedy
  simp [hPrice, hIllegal, hAuthority, FactStatus.and]

/-! ## 第70条第2款：上级责令或直接处罚须以具体处罚依据存在为前提 -/

@[legal_model] def superiorIntervention (c : TimberCase) : FactStatus :=
  FactStatus.and
    (FactStatus.and (illegalSourceBreach c) c.penaltyDecisionNotMade)
    c.superiorAuthority

@[legal_model] def superiorInterventionBinding : LegalModel (TimberCase → FactStatus) :=
  ⟨{ source := art70p2, methods := [.literal, .systematic]
     supporting := [⟨art78, .relatedProvision, "本模块以第78条作为已建模的“应当作出行政处罚决定”的具体依据。"⟩]
     conclusion := "上级主管部门的责令或直接处罚权限，以依照本法应当作出行政处罚决定而未作出为条件。"
     scopeNote := "仅以第78条为具体处罚依据示例，不覆盖未建模的其他处罚条款；监督检查职责本身不充实该前提。"
     externalFacts := ["是否存在具体应处罚依据、是否未作出处罚决定、上级主管部门身份。"] },
   superiorIntervention⟩

/-- 防误报；不作为缺陷入库；待法学复核。
仅有台账违反而第65条第二句非法来源要件不成立时，第70条第2款不以监督检查职责自动触发。 -/
theorem ledger_only_no_superior_sanction (c : TimberCase)
    (hIllegal : illegalSourceBreach c = .negated) :
    superiorIntervention c = .negated := by
  unfold superiorIntervention
  rw [hIllegal]
  rfl

/-! ## 综合衔接状态：台账违反与已建模具体处罚依据的衔接 -/

/-- 台账违反且已建模的具体处罚依据（第78条非法来源经营）不成立时，标记为衔接状态；
该标记不是缺陷定性，只表示在本模块已建模条款内无直接行政制裁触发。 -/
@[legal_model] def ledgerEnforcementGap (c : TimberCase) : FactStatus :=
  FactStatus.and (ledgerDuty c).breach (FactStatus.not (illegalSourceBreach c))

@[legal_model] def ledgerEnforcementGapBinding : LegalModel (TimberCase → FactStatus) :=
  ⟨{ source := art65s1, methods := [.literal, .systematic]
     supporting :=
       [⟨art65s2, .relatedProvision, "第65条第二句另设明知非法来源林木禁止，具有独立构成要件。"⟩,
        ⟨art66, .relatedProvision, "第66条仅规定监督检查与依法查处职责，本身未设台账违反的处罚种类幅度。"⟩,
        ⟨art70p2, .relatedProvision, "第70条第2款须有应作出处罚决定的具体依据。"⟩,
        ⟨art78, .relatedProvision, "第78条处罚以明知非法来源收购、加工、运输为要件。"⟩]
     conclusion := "第65条第一句设定台账作为义务；在本模块已建模的第66、70、78条中，未建台账本身不触发直接行政制裁，第78条仅针对第65条第二句非法来源经营。"
     scopeNote := "仅判断本模块已建模条款的衔接状态，不宣称本法全部责任条款或其他配套规范均无规定，不作立法缺陷、解释空白或有意留白定性。"
     externalFacts := ["台账建立情况、是否实施明知非法来源林木的收购加工运输、是否存在其他配套处罚规定。"] },
   ledgerEnforcementGap⟩

/-- 防误报；不作为缺陷入库；待法学复核。
仅未建台账、无非法来源经营事实时，衔接标记成立，且第78条行政处罚不触发。 -/
theorem ledger_only_gap (c : TimberCase)
    (hEnterprise : c.timberEnterprise = .established)
    (hNoLedger : c.ledgerEstablished = .negated)
    (hNoIllegal : illegalSourceBreach c = .negated) :
    ledgerEnforcementGap c = .established ∧
      (art78Remedy c).stopOrderDue = .negated ∧
      superiorIntervention c = .negated := by
  have hLedger : (ledgerDuty c).breach = .established := by
    unfold ledgerDuty
    simp [hEnterprise, hNoLedger, FactStatus.and, FactStatus.not]
  unfold ledgerEnforcementGap
  rw [hLedger, hNoIllegal]
  refine ⟨by rfl, ?_, ?_⟩
  · unfold art78Remedy
    rw [hNoIllegal]
    rfl
  · unfold superiorIntervention
    rw [hNoIllegal]
    rfl

/-- 防误报；不作为缺陷入库；待法学复核。
同一台账违反事实下，只要非法来源经营要件成立，第78条停止、没收与罚款路径即被触发。 -/
theorem illegal_source_triggers_art78
    (e l ca sa nd : FactStatus) (price : Option Nat) (amount : Nat) :
    let c : TimberCase := ⟨e, l, .established, .established, ca, sa, nd, .negated, price, amount⟩
    (art78Remedy c).stopOrderDue = ca ∧ (art78Remedy c).confiscationDue = ca := by
  dsimp only
  unfold art78Remedy
  cases ca <;> simp [illegalSourceBreach, FactStatus.and]

/-- 防误报；不作为缺陷入库；待法学复核。
合成回归：改变法人主体、台账、明知与主管机关，核对义务、禁止和后果的临界变化。 -/
theorem timberExamples :
    let base : TimberCase :=
      ⟨.established, .negated, .established, .established, .established, .established,
        .established, .negated, some 10, 30⟩
    (ledgerDuty base).breach = .established ∧
    (ledgerDuty { base with ledgerEstablished := .established }).breach = .negated ∧
    (ledgerDuty { base with timberEnterprise := .negated }).breach = .negated ∧
    (art78Remedy base).stopOrderDue = .established ∧
    (art78Remedy { base with knowinglyIllegalSource := .negated }).stopOrderDue = .negated ∧
    (art78Remedy { base with competentAuthority := .negated }).stopOrderDue = .negated ∧
    (art78Remedy { base with knowinglyIllegalSource := .undetermined }).stopOrderDue =
      .undetermined ∧
    (art78Remedy base).finePermitted = .established ∧
    (art78Remedy { base with proposedFineFen := 31 }).finePermitted = .negated := by
  decide

/-! ## 候选解释登记：全部 unverified，不进入现行规则集 -/

/-- 计入配套罚则事实后的衔接标记：台账违反、无已建模非法来源经营、且没有配套罚则时成立。
`companionPenaltyExists` 为未经核实的外部事实，故该函数仅用于候选解释对照。 -/
@[legal_auxiliary "候选解释对照的辅助函数，不是独立法定判断"]
def companionPenaltyGap (c : TimberCase) : FactStatus :=
  FactStatus.and (ledgerDuty c).breach
    (FactStatus.and (FactStatus.not (illegalSourceBreach c))
      (FactStatus.not c.companionPenaltyExists))

/-- 字面体系解释：仅就本模块已建模的本法责任条款判断，台账违反且无非法来源经营时存在衔接空白。 -/
@[legal_model] def literalLedgerGapCandidate : Interpretation.Candidate TimberCase :=
  { id := "forestry-ledger-literal-gap"
    provisionId := "cn_07_002:2020-07-01:65.1"
    methods := [.literal, .systematic]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国森林法第65、66、70、78条文义与体系"
               effectiveDate := some 20200701
               scopeNote := "仅检验本模块已建模责任条款的衔接，不排除其他配套规范。" }
    status := .unverified
    applies := fun c => (ledgerDuty c).breach = .established ∧
      illegalSourceBreach c = .negated
    holds := fun c => ledgerEnforcementGap c = .established }

/-- 配套规范补充解释：候选按未经核实的配套罚则事实判断“是否仍存在衔接空白”；
若本法之外另有规范对未建台账设定处罚，则该空白命题不成立。候选保持 unverified。 -/
@[legal_model] def companionPenaltyCandidate : Interpretation.Candidate TimberCase :=
  { id := "forestry-ledger-companion-penalty"
    provisionId := "cn_07_002:2020-07-01:65.1"
    methods := [.systematic]
    basis := { kind := .adminRegulation
               sourceTitle := "待检索核实的地方性法规、行政法规或规章"
               scopeNote := "尚未核实任何具体配套条文；不得据此宣称已有处罚依据。" }
    status := .unverified
    applies := fun c => (ledgerDuty c).breach = .established ∧
      illegalSourceBreach c = .negated
    holds := fun c => companionPenaltyGap c = .established }

@[legal_model] def timberInterpretationCandidates :
    List (Interpretation.Candidate TimberCase) :=
  [literalLedgerGapCandidate, companionPenaltyCandidate]

@[legal_model] def timberCandidateBinding :
    LegalModel (Unit → List (Interpretation.Candidate TimberCase)) :=
  ⟨{ source := art65s1, methods := [.literal, .systematic]
     supporting :=
       [⟨art66, .relatedProvision, "监督检查职责未自动包含具体制裁。"⟩,
        ⟨art70p2, .relatedProvision, "上级干预须有具体应处罚依据。"⟩,
        ⟨art78, .relatedProvision, "第78条仅以非法来源经营为处罚要件。"⟩]
     conclusion := "第65条第一句台账义务在本法责任章缺少直接对应罚则的线索，需并列考虑其他配套规范是否补充后果；不擅自定性。"
     scopeNote := "候选解释全部 unverified，不进入现行规则集，不作为缺陷入库。"
     externalFacts := ["其他法律、行政法规、地方性法规、规章及执法实践，均未在本模块内核定。"] },
   fun _ => timberInterpretationCandidates⟩

/-- 防误报；不作为缺陷入库；待法学复核。
两项候选解释均未进入现行规则集。 -/
theorem timberCandidates_unverified :
    timberInterpretationCandidates.all (fun cand => cand.isCurrent = false) = true := by
  decide

/-- 防误报；不作为缺陷入库；待法学复核。
在同一“仅未建台账、无非法来源经营且配套规范另有罚则”情形下，两项候选给出相反的衔接判断。 -/
theorem timberCandidates_disagree :
    Interpretation.DisagreeOn
      (fun c : TimberCase => (ledgerDuty c).breach = .established ∧
        illegalSourceBreach c = .negated ∧ c.companionPenaltyExists = .established)
      literalLedgerGapCandidate.holds companionPenaltyCandidate.holds := by
  refine ⟨⟨.established, .negated, .negated, .negated, .established, .established,
      .established, .established, none, 0⟩, ?_, ?_⟩
  · decide
  · left
    constructor
    · simp only [literalLedgerGapCandidate, ledgerEnforcementGap, ledgerDuty,
        illegalSourceBreach]
      decide
    · simp only [companionPenaltyCandidate, companionPenaltyGap, ledgerDuty,
        illegalSourceBreach]
      decide

end CnLaw.Semantics.Forestry
