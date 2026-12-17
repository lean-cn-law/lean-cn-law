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
  /-- 第2条第1款的主体：须先按第2条第3款判断经营者身份。 -/
  operator : OperatorFacts
  /-- 是否处于生产经营活动中（该款的适用前提）。 -/
  inBusinessActivity : FactStatus
  voluntary : FactStatus
  equal : FactStatus
  fair : FactStatus
  goodFaith : FactStatus
  compliesLaw : FactStatus
  commercialEthics : FactStatus
  fairCompetition : FactStatus

/-- 第2条第1款的适用前提：主体为经营者且处于生产经营活动中。 -/
@[legal_model] def principlesApplicable (p : PrincipleFacts) : FactStatus :=
  (operatorStatus p.operator).and p.inBusinessActivity

/-- 第2条第1款七项原则、守法与商业道德义务的遵守状态，与适用前提分列。 -/
@[legal_model] def principlesCompliance (p : PrincipleFacts) : FactStatus :=
  FactStatus.all
    [p.voluntary, p.equal, p.fair, p.goodFaith,
     p.compliesLaw, p.commercialEthics, p.fairCompetition]

/-- 第2条第1款判定输出：适用前提与义务遵守状态分别列出，不合并为同一否定。 -/
@[legal_model] structure PrinciplesOutcome where
  applicable : FactStatus
  compliant : FactStatus

@[legal_model] def principlesStatus (p : PrincipleFacts) : PrinciplesOutcome :=
  { applicable := principlesApplicable p
    compliant := principlesCompliance p }

@[legal_model] def principlesModel : LegalModel (PrincipleFacts → PrinciplesOutcome) :=
  ⟨{ source := art2p1Source
     methods := [.literal]
     conclusion := "第2条第1款以经营者为主体、以生产经营活动为适用场景；适用前提与七项原则、守法及商业道德义务分列判定，不以适用前提不成立代替义务违反结论。"
     scopeNote := "仅核对第2条第1款的主体、适用前提与列明义务的满足状态，不自行判断个案中的商业道德或竞争秩序；适用前提不成立时不另行认定义务违反。"
     externalFacts := ["主体是否符合第2条第3款经营者定义、是否处于生产经营活动中，以及各项原则、守法和商业道德要求的满足情况。"] },
   principlesStatus⟩

/-- 防误报；不作为缺陷入库；待法学复核。
适用前提（经营者身份与生产经营活动）与七项义务遵守状态分别刻画，互不替代。 -/
theorem principlesStatus_iff (p : PrincipleFacts) :
    ((principlesStatus p).applicable = .established ↔
      operatorStatus p.operator = .established ∧ p.inBusinessActivity = .established) ∧
    ((principlesStatus p).compliant = .established ↔
      p.voluntary = .established ∧ p.equal = .established ∧ p.fair = .established ∧
      p.goodFaith = .established ∧ p.compliesLaw = .established ∧
      p.commercialEthics = .established ∧ p.fairCompetition = .established) := by
  constructor
  · change principlesApplicable p = .established ↔ _
    unfold principlesApplicable
    rw [FactStatus.and_eq_established_iff]
  · change principlesCompliance p = .established ↔ _
    unfold principlesCompliance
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

/-- 跨法适用个案。目标法条为《反垄断法》第15条第1款的经营者认定。
`definitionsCoincide` 仅表示两法定义文字实质要件相同，不表示两法独立认定必然一致：
两法各自认定可因证据、程序或适用事实不同而不同，该差异作为外部事实输入。 -/
@[legal_model] structure CrossLawCase where
  /-- 《反不正当竞争法》第2条第3款下的经营者认定状态。 -/
  unfairOperator : Bool
  /-- 《反垄断法》第15条第1款下的经营者认定状态。 -/
  antitrustOperator : Bool
  /-- 两法定义文字是否仅存在括号说明差异而实质要件相同。 -/
  definitionsCoincide : Bool
  /-- 当前个案适用的是《反垄断法》第15条第1款，而非《反不正当竞争法》。 -/
  underAntitrust : Bool

/-- 严格文义读法：在个案适用《反垄断法》时，第15条第1款「本法所称」仅在
《反垄断法》内有效，经营者身份以该法独立认定为准。 -/
@[legal_model] def literalCrossLawOutcome (c : CrossLawCase) : Bool :=
  c.antitrustOperator

/-- 体系/文义等同候选读法：定义实质要件同文时，将《反不正当竞争法》第2条第3款
的认定单向参照至《反垄断法》第15条第1款的适用；不检验反向转致。 -/
@[legal_model] def transposedCrossLawOutcome (c : CrossLawCase) : Bool :=
  c.antitrustOperator || (c.definitionsCoincide && c.unfairOperator)

@[legal_model] def crossLawModel : LegalModel ((CrossLawCase → Bool) × (CrossLawCase → Bool)) :=
  ⟨{ source := antitrustArt15p1Source
     methods := [.literal, .systematic]
     supporting := [⟨art2p3Source, .relatedProvision,
       "《反不正当竞争法》第2条第3款的经营者定义，作为单向跨法参照的对象。"⟩]
     conclusion := "在个案适用《反垄断法》第15条第1款时，其经营者认定是否可单向参照《反不正当竞争法》第2条第3款的定义，存在严格文义与定义同文参照两项候选解释；不检验反向转致。"
     scopeNote := "仅检验两法定义在共同事实下的适用边界与单向参照方向，不判断其他法律、行政法规对经营者的定义，也不把任一候选读法当作现行规则。"
     assumptions := ["两法定义是否实质同文由外部核对；定义同文不等于两法独立认定一致，认定差异作为外部事实输入。", "本模型仅检验将《反不正当竞争法》第2条第3款认定参照至《反垄断法》第15条第1款适用的单向候选。"]
     externalFacts := ["两法各自的经营者认定状态及定义文字比对结论；本模型个案均以适用《反垄断法》第15条第1款为前提。"] },
   (literalCrossLawOutcome, transposedCrossLawOutcome)⟩

/-- 候选解释均属审计线索，未完成法学复核，不进入现行规则集。 -/
@[legal_auxiliary "跨法术语相对性的候选解释记录，非现行法律判断"]
def literalScopeCandidate : Interpretation.Candidate CrossLawCase where
  id := "unfair-operator.literal-scope"
  provisionId := "cn_05_041#art15p1"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "《反垄断法》第15条第1款「本法所称经营者」的严格文义假设"
             effectiveDate := some 20220801
             scopeNote := "仅在个案适用《反垄断法》第15条第1款时，按其自身文义独立认定经营者，不参照《反不正当竞争法》定义；待法学复核。" }
  status := .unverified
  applies := fun c => c.underAntitrust = true
  holds := fun c => literalCrossLawOutcome c = true

@[legal_auxiliary "跨法术语相对性的候选解释记录，非现行法律判断"]
def transpositionCandidate : Interpretation.Candidate CrossLawCase where
  id := "unfair-operator.transposition"
  provisionId := "cn_05_041#art15p1"
  methods := [.systematic, .purposive]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "两法经营者定义实质同文时单向参照至《反垄断法》第15条第1款的适用假设"
             effectiveDate := some 20220801
             scopeNote := "仅在个案适用《反垄断法》第15条第1款时，将《反不正当竞争法》第2条第3款认定单向参照至该款；不检验反向转致；待法学复核。" }
  status := .unverified
  applies := fun c => c.underAntitrust = true
  holds := fun c => transposedCrossLawOutcome c = true

/-- 两项候选均不进入现行规则集。在个案适用《反垄断法》第15条第1款的共同
适用域内，两项读法是否一致逐点等价于“并非两法定义同文且反不正当竞争法已认定
而反垄断法未独立认定”；即分歧恰出现在定义同文、跨法认定成立而目标法未独立
认定之时。防误报；不作为缺陷入库；待法学复核。 -/
theorem crossLaw_disagreement_iff :
    literalScopeCandidate.isCurrent = false ∧
    transpositionCandidate.isCurrent = false ∧
    (∀ c : CrossLawCase,
      literalScopeCandidate.applies c → transpositionCandidate.applies c →
        ((literalScopeCandidate.holds c ↔ transpositionCandidate.holds c) ↔
          ¬ (c.definitionsCoincide = true ∧ c.unfairOperator = true ∧
            c.antitrustOperator = false))) ∧
    literalCrossLawOutcome
      { unfairOperator := true, antitrustOperator := false,
        definitionsCoincide := true, underAntitrust := true } = false := by
  refine ⟨rfl, rfl, ?_, by decide⟩
  intro c _ _
  simp only [literalScopeCandidate, transpositionCandidate,
    literalCrossLawOutcome, transposedCrossLawOutcome]
  cases hd : c.definitionsCoincide <;> cases hu : c.unfairOperator <;>
    cases ha : c.antitrustOperator <;> simp [hd, hu, ha]

/-- 合成对照：个案适用《反垄断法》第15条第1款时，若两法定义同文且反不正当
竞争法已认定，两项候选给出相反结论；若反垄断法亦已独立认定则两者一致。
防误报；不作为缺陷入库；待法学复核。 -/
theorem crossLawExamples :
    let c : CrossLawCase :=
      { unfairOperator := true, antitrustOperator := false,
        definitionsCoincide := true, underAntitrust := true }
    literalScopeCandidate.applies c ∧ transpositionCandidate.applies c ∧
    literalCrossLawOutcome c = false ∧
    transposedCrossLawOutcome c = true ∧
    literalCrossLawOutcome { c with antitrustOperator := true } = true ∧
    transposedCrossLawOutcome { c with antitrustOperator := true } = true := by
  dsimp only
  decide

end CnLaw.Semantics.UnfairCompetition.OperatorDefinitions
