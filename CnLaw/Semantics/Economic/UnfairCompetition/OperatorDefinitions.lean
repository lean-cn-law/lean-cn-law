import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反不正当竞争法》第2条：经营者定义、不正当竞争行为与跨法术语边界

2025年6月27日修订，2025年10月15日起施行（现行有效，`cn_05_016`）。
官方公开来源：国家法律法规数据库 https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
本模块依次核验第2条第1款、第2款、第3款，并对照《反垄断法》第15条第1款
（2022年8月1日施行，`cn_05_041`）的「经营者」定义，核查统一缺陷账本线索
`cfc9ef5d1563` 所列跨法术语作用域问题。此处只作防误报核验；
候选解释全部 unverified，不进入现行规则集，不作为缺陷入库，待法学复核。

## 共用口径与建模边界
- 文义条件以三值认识状态 `FactStatus` 表示，外部事实未核定保持 `.undetermined`；
- 第2条第3款的「商品生产、经营或者提供服务」是三项择一活动，
  「自然人、法人和非法人组织」是三种择一主体；不把「本法所称」直接外推为其他法律的当然定义；
- 跨法候选只检验「同文即当然跨法移植」与「定义仅限本法、跨法须另有转致」两种读法的分歧，
  不判断何者为有权解释，也不把二者列入现行规则集；
- 不建模第7条以下具体混淆、贿赂、虚假宣传等行为类型，也不重复既有知识产权模块。
-/

namespace CnLaw.Semantics.UnfairCompetition.OperatorDefinitions

open CnLaw CnLaw.Organization

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem or3_eq_established_iff (a b c : FactStatus) :
    (a.or (b.or c)) = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第2条第3款：经营者的法定定义 -/

@[legal_source] def art2p3Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_016", "2025-10-15", 2, "3"⟩
  quotation := "本法所称的经营者，是指从事商品生产、经营或者提供服务（以下所称商品包括服务）的自然人、法人和非法人组织。"

/-- 第2条第3款的六项外部事实：三项活动与三类主体分别记录。 -/
@[legal_model] structure OperatorFacts where
  /-- 从事商品生产。 -/
  production : FactStatus
  /-- 从事商品经营。 -/
  operation : FactStatus
  /-- 提供服务。 -/
  service : FactStatus
  /-- 主体为自然人。 -/
  naturalPerson : FactStatus
  /-- 主体为法人。 -/
  legalPerson : FactStatus
  /-- 主体为非法人组织。 -/
  unincorporatedOrg : FactStatus

/-- 经营者定义：三项活动择一，且主体属于三类之一。 -/
@[legal_model] def operatorStatus (f : OperatorFacts) : FactStatus :=
  FactStatus.all
    [f.production.or (f.operation.or f.service),
     f.naturalPerson.or (f.legalPerson.or f.unincorporatedOrg)]

@[legal_model] def operatorModel : LegalModel (OperatorFacts → FactStatus) :=
  ⟨{ source := art2p3Source
     methods := [.literal]
     conclusion := "经营者须同时满足活动要件（商品生产、经营或提供服务择一）与主体要件（自然人、法人和非法人组织择一）。"
     scopeNote := "「本法所称的经营者」限定于反不正当竞争法；不直接推出其他法律中的经营者认定。括号说明商品包括服务，不另增设第四项活动。"
     assumptions := ["三值认识状态表示各项外部事实；未核定保持未定。"]
     externalFacts := ["是否实际从事商品生产、经营或者提供服务。", "主体是否属于自然人、法人或者非法人组织。"] },
   operatorStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem operatorStatus_iff (f : OperatorFacts) :
    operatorStatus f = .established ↔
      (f.production = .established ∨ f.operation = .established ∨
        f.service = .established) ∧
      (f.naturalPerson = .established ∨ f.legalPerson = .established ∨
        f.unincorporatedOrg = .established) := by
  unfold operatorStatus
  rw [FactStatus.all_eq_established_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    or_eq_established_iff]

/-- 合成对照：分别改变活动、主体和缺证事实，覆盖正例、否定与留白分支。
防误报；不作为缺陷入库；待法学复核。 -/
theorem operatorExamples :
    operatorStatus ⟨.established, .negated, .negated, .established, .negated, .negated⟩ =
      .established ∧
    operatorStatus ⟨.negated, .negated, .negated, .established, .negated, .negated⟩ =
      .negated ∧
    operatorStatus ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ =
      .negated ∧
    operatorStatus ⟨.established, .negated, .negated, .undetermined, .negated, .negated⟩ =
      .undetermined ∧
    operatorStatus ⟨.negated, .negated, .negated, .undetermined, .negated, .negated⟩ =
      .negated := by decide

/-! ## 第2条第1款：经营活动的原则与守法义务 -/

@[legal_source] def art2p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_016", "2025-10-15", 2, "1"⟩
  quotation := "经营者在生产经营活动中，应当遵循自愿、平等、公平、诚信的原则，遵守法律和商业道德，公平参与市场竞争。"

@[legal_model] structure PrincipleFacts where
  inBusinessActivity : FactStatus
  voluntary : FactStatus
  equal : FactStatus
  fair : FactStatus
  goodFaith : FactStatus
  compliesLaw : FactStatus
  commercialEthics : FactStatus
  fairCompetition : FactStatus

@[legal_model] def principlesStatus (p : PrincipleFacts) : FactStatus :=
  FactStatus.all
    [p.inBusinessActivity, p.voluntary, p.equal, p.fair, p.goodFaith,
     p.compliesLaw, p.commercialEthics, p.fairCompetition]

@[legal_model] def principlesModel : LegalModel (PrincipleFacts → FactStatus) :=
  ⟨{ source := art2p1Source
     methods := [.literal]
     conclusion := "经营者在生产经营活动中须同时满足四项原则、守法与商业道德、公平参与市场竞争等列明要求。"
     scopeNote := "仅核对第2条第1款列举的原则性要求，不自行判断个案中的商业道德或竞争秩序。"
     externalFacts := ["是否处于生产经营活动中，以及各项原则、守法和商业道德要求的满足情况。"] },
   principlesStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem principlesStatus_iff (p : PrincipleFacts) :
    principlesStatus p = .established ↔
      p.inBusinessActivity = .established ∧ p.voluntary = .established ∧
      p.equal = .established ∧ p.fair = .established ∧ p.goodFaith = .established ∧
      p.compliesLaw = .established ∧ p.commercialEthics = .established ∧
      p.fairCompetition = .established := by
  unfold principlesStatus
  rw [FactStatus.all_eq_established_iff]
  simp [List.mem_cons, forall_eq_or_imp, forall_eq]

/-! ## 第2条第2款：不正当竞争行为的构成 -/

@[legal_source] def art2p2Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_016", "2025-10-15", 2, "2"⟩
  quotation := "本法所称的不正当竞争行为，是指经营者在生产经营活动中，违反本法规定，扰乱市场竞争秩序，损害其他经营者或者消费者的合法权益的行为。"

@[legal_model] structure ConductFacts where
  operator : OperatorFacts
  inBusinessActivity : FactStatus
  violatesThisLaw : FactStatus
  disturbsOrder : FactStatus
  harmsOthersOrConsumers : FactStatus

@[legal_model] def unfairConductStatus (c : ConductFacts) : FactStatus :=
  FactStatus.all
    [operatorStatus c.operator, c.inBusinessActivity, c.violatesThisLaw,
     c.disturbsOrder, c.harmsOthersOrConsumers]

@[legal_model] def conductModel : LegalModel (ConductFacts → FactStatus) :=
  ⟨{ source := art2p2Source
     methods := [.literal]
     supporting := [⟨art2p3Source, .relatedProvision, "第2条第2款的经营者须先按第3款定义判断。"⟩]
     conclusion := "不正当竞争行为须以经营者身份为前提，并在生产经营活动中违反本法、扰乱竞争秩序且损害其他经营者或消费者合法权益。"
     scopeNote := "不判断特定行为是否属于第7条以下的具体类型，也不判断损害后果的民事责任。"
     externalFacts := ["主体是否符合第2条第3款定义，以及违反本法、扰乱秩序和造成损害的事实。"] },
   unfairConductStatus⟩

@[legal_auxiliary "纯三值逻辑辅助，不构成独立法律判断"]
private theorem all5_eq_established_iff (a b c d e : FactStatus) :
    FactStatus.all [a, b, c, d, e] = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧
      d = .established ∧ e = .established := by
  simp [FactStatus.all, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem unfairConductStatus_iff (c : ConductFacts) :
    unfairConductStatus c = .established ↔
      operatorStatus c.operator = .established ∧ c.inBusinessActivity = .established ∧
      c.violatesThisLaw = .established ∧ c.disturbsOrder = .established ∧
      c.harmsOthersOrConsumers = .established := by
  unfold unfairConductStatus
  rw [all5_eq_established_iff]

/-- 主体不符合经营者定义时，不能因其余要件齐备而构成不正当竞争行为。
防误报；不作为缺陷入库；待法学复核。 -/
theorem nonOperator_blocks_conduct (c : ConductFacts)
    (notOperator : operatorStatus c.operator = .negated) :
    unfairConductStatus c = .negated := by
  unfold unfairConductStatus
  cases h1 : operatorStatus c.operator <;> simp_all [FactStatus.all, FactStatus.and]

/-- 合成对照：只改变经营者身份或秩序要件，观察否定、未定与成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem conductExamples :
    let op : OperatorFacts := ⟨.established, .negated, .negated, .established, .negated, .negated⟩
    let good : ConductFacts := ⟨op, .established, .established, .established, .established⟩
    unfairConductStatus good = .established ∧
    unfairConductStatus { good with operator := ⟨.negated, .negated, .negated, .negated, .negated, .negated⟩ } =
      .negated ∧
    unfairConductStatus { good with disturbsOrder := .undetermined } = .undetermined ∧
    unfairConductStatus { good with harmsOthersOrConsumers := .negated } = .negated := by
  decide

/-! ## 跨法术语相对性：与《反垄断法》第15条第1款对照 -/

@[legal_source] def antitrustArt15p1Source : LawSource.SourceText where
  provision := ⟨.registered "cn_05_041", "2022-08-01", 15, "1"⟩
  quotation := "本法所称经营者，是指从事商品生产、经营或者提供服务的自然人、法人和非法人组织。"

/-- 跨法适用个案：两项定义在文义上是否重合、实际适用的法律及两法各自认定状态。 -/
@[legal_model] structure CrossLawCase where
  unfairOperator : Bool
  antitrustOperator : Bool
  /-- 两法定义文字是否仅存在括号说明差异而实质要件相同。 -/
  definitionsCoincide : Bool
  /-- 当前个案适用的是《反垄断法》而不是《反不正当竞争法》。 -/
  underAntitrust : Bool

/-- 严格文义读法：各法「本法所称」仅在各自法域内有效，跨法仍以受理法律的独立认定为准。 -/
@[legal_model] def literalCrossLawOutcome (c : CrossLawCase) : Bool :=
  if c.underAntitrust then c.antitrustOperator else c.unfairOperator

/-- 体系/文义等同候选读法：两法定义实质要件相同，可据本法定义直接推定另一法上的经营者身份。 -/
@[legal_model] def transposedCrossLawOutcome (c : CrossLawCase) : Bool :=
  if c.underAntitrust then
    (c.antitrustOperator || (c.definitionsCoincide && c.unfairOperator))
  else c.unfairOperator

@[legal_model] def crossLawModel : LegalModel ((CrossLawCase → Bool) × (CrossLawCase → Bool)) :=
  ⟨{ source := art2p3Source
     methods := [.literal, .systematic]
     supporting := [⟨antitrustArt15p1Source, .relatedProvision,
       "第15条第1款为《反垄断法》自设定义；其版本为2022年8月1日施行文本。"⟩]
     conclusion := "《反不正当竞争法》第2条第3款与《反垄断法》第15条第1款的经营者定义均各自以「本法所称」限定；是否可在两法间直接转致属于候选解释争点。"
     scopeNote := "仅检验两法定义在共同事实下的适用边界，不判断其他法律、行政法规对经营者的定义，也不把任一候选读法当作现行规则。"
     assumptions := ["两法定义是否实质同文由外部核对；模型不把括号说明差异当作外延差异。"]
     externalFacts := ["个案适用的法律、两法各自的经营者认定状态及定义文字比对结论。"] },
   (literalCrossLawOutcome, transposedCrossLawOutcome)⟩

/-- 候选解释均属审计线索，未完成法学复核，不进入现行规则集。 -/
@[legal_auxiliary "跨法术语相对性的候选解释记录，非现行法律判断"]
def literalScopeCandidate : Interpretation.Candidate CrossLawCase where
  id := "unfair-operator.literal-scope"
  provisionId := "cn_05_016#art2p3"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第2条第3款「本法所称的经营者」文义作用域假设"
             effectiveDate := some 20251015
             scopeNote := "仅检验定义是否限于反不正当竞争法，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => literalCrossLawOutcome c = true

@[legal_auxiliary "跨法术语相对性的候选解释记录，非现行法律判断"]
def transpositionCandidate : Interpretation.Candidate CrossLawCase where
  id := "unfair-operator.transposition"
  provisionId := "cn_05_016#art2p3"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "两法经营者定义实质同文时的跨法参照假设"
             effectiveDate := some 20251015
             scopeNote := "仅检验定义同文能否直接跨法移植，待法学复核" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => transposedCrossLawOutcome c = true

/-- 两项候选均不进入现行规则集，且仅在两法定义同文、个案适用反垄断法、
反不正当竞争法认定成立而反垄断法未独立认定时产生分歧。
防误报；不作为缺陷入库；待法学复核。 -/
theorem crossLaw_disagreement_iff :
    literalScopeCandidate.isCurrent = false ∧
    transpositionCandidate.isCurrent = false ∧
    (Interpretation.DisagreeOn (fun c => c.definitionsCoincide = true)
      literalScopeCandidate.holds transpositionCandidate.holds ↔
      ∃ c : CrossLawCase,
        c.definitionsCoincide = true ∧ c.underAntitrust = true ∧
        c.unfairOperator = true ∧ c.antitrustOperator = false) ∧
    literalCrossLawOutcome
      { unfairOperator := true, antitrustOperator := false,
        definitionsCoincide := true, underAntitrust := true } = false := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  constructor
  · rintro ⟨c, hd, hdiff⟩
    cases hua : c.underAntitrust <;> cases huf : c.unfairOperator <;>
      cases hau : c.antitrustOperator <;>
      simp_all [literalScopeCandidate, transpositionCandidate,
        literalCrossLawOutcome, transposedCrossLawOutcome] <;>
      exact ⟨c, hd, hua, huf, hau⟩
  · rintro ⟨c, hd, hua, huf, hau⟩
    refine ⟨c, hd, ?_⟩
    simp [literalScopeCandidate, transpositionCandidate, literalCrossLawOutcome,
      transposedCrossLawOutcome, hua, huf, hau, hd]

/-- 合成对照：跨法适用反垄断法时，若两法定义同文且反不正当竞争法已认定，
两项候选给出相反结论；若反垄断法亦已独立认定则两者一致。
防误报；不作为缺陷入库；待法学复核。 -/
theorem crossLawExamples :
    let c : CrossLawCase :=
      { unfairOperator := true, antitrustOperator := false,
        definitionsCoincide := true, underAntitrust := true }
    literalCrossLawOutcome c = false ∧
    transposedCrossLawOutcome c = true ∧
    literalCrossLawOutcome { c with antitrustOperator := true } = true ∧
    transposedCrossLawOutcome { c with antitrustOperator := true } = true ∧
    literalCrossLawOutcome { c with underAntitrust := false } = true := by
  decide

end CnLaw.Semantics.UnfairCompetition.OperatorDefinitions
