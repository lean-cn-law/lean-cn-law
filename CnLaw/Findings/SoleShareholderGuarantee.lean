import CnLaw.Semantics.CivilCommercial.Company.CompanyVeil
import CnLaw.Semantics.CivilCommercial.Company.JscGovernance
import CnLaw.Semantics.CivilCommercial.Company.UltraViresCorporateSurety

/-!
复核 7656e5a94321。将《公司法》（2023 年修订，2024 年 7 月 1 日施行）
第 15 条第 3 款的内部表决，与《民法典担保制度解释》（法释〔2020〕28 号，
2021 年 1 月 1 日施行）第 8 条第 1 款第 3 项、第 9、10 条的对外问题分开。
第 10 条两句分开提问。某读法未覆盖请求，不能推出相反裁判结果。
-/
namespace CnLaw.Findings.SoleShareholderGuarantee

open CnLaw.Interpretation CnLaw.Semantics.CompanyLaw CnLaw.Semantics.UltraViresCorporateSurety

open CnLaw.Semantics.CivilCommercial.CompanyLawGeneralAndGovernance.JscGovernance

inductive Form where
  | limited | jointStock
  deriving DecidableEq

/-- 已核实提出的抗辩或请求。第二种的布尔值专指因承担担保责任而无法清偿其他债务。 -/
inductive Question where
  | proceduralDefense
  | otherCreditor (respondent : Nat) (causedInability : Option Bool)

structure Facts where
  form : Form
  /-- 提供担保时的完整股东名册及针对该时点股东的财产独立举证结果。空名册待查。 -/
  debtor : Veil.Debtor
  beneficiary : Nat
  kind : Option CompanyKind
  /-- 股票在国务院批准的其他全国性证券交易场所交易，原有公司类别未单列。 -/
  otherNationalVenue : Option Bool
  /-- 为他人取得本公司或母公司股份提供担保。 -/
  acquisitionAid : Option Bool
  question : Question

/-- 比较域限普通担保。特别规则重叠、资料缺失或举证待定时，不在这里给出结论。 -/
def comparable (f : Facts) : Prop :=
  f.kind = some .ordinary ∧ f.otherNationalVenue = some false ∧
  f.acquisitionAid = some false ∧ f.debtor.owners ≠ [] ∧
  match f.question with
  | .proceduralDefense => True
  | .otherCreditor _ cause => cause ≠ none ∧ f.debtor.independence ≠ .pending

/-- 被担保者是唯一股东。按身份去重，不从发起人数或全员回避推定。 -/
def soleBeneficiary (f : Facts) : Prop :=
  ∀ t, t ∈ f.debtor.owners ↔ t = f.beneficiary

/-- 第十条两句分别核对。第二句另核提供担保时的股东、清偿不能的原因和举证结果。 -/
def claimConditions (f : Facts) : Prop :=
  soleBeneficiary f ∧
  match f.question with
  | .proceduralDefense => True
  | .otherCreditor s cause =>
    cause = some true ∧ s = f.beneficiary ∧ Veil.sole f.debtor s = true

/-- 仅取原模型中的公司类型范围，不把第一句的程序抗辩当作第二句的前提。 -/
def expressForm (k : Form) : Bool :=
  securityInterpArt10BarsProceduralDefense
    (match k with | .limited => .onePersonLLC | .jointStock => .onePersonJSC)

def literal : Candidate Facts :=
  { id := "guarantee-art10-express-form"
    provisionId := "法释〔2020〕28号第十条"
    methods := [.literal]
    basis := ⟨.judicialInterpretation,
      "最高人民法院关于适用《中华人民共和国民法典》有关担保制度的解释",
      "法释〔2020〕28号", some 20210101, none, "仅检验第十条明列的公司类型与两句各自要件"⟩
    status := .admissibleOpen
    applies := comparable
    holds := fun f => expressForm f.form = true ∧ claimConditions f }

/-- 将两句的公司类型均扩展至一人股份有限公司的待复核意见。 -/
def analogy : Candidate Facts :=
  { id := "guarantee-art10-sole-shareholder-analogy"
    provisionId := literal.provisionId
    methods := [.systematic, .purposive]
    basis := ⟨.doctrinalOpinion, "一人股份有限公司担保的目的解释意见",
      "复核线索 7656e5a94321", none, none, "参照公司法第二十三条第三款、第六十条和第一百一十二条第二款"⟩
    status := .unverified
    applies := comparable
    holds := claimConditions }

def readings : List (Candidate Facts) := [literal, analogy]

/-- 何时两种读法的覆盖范围真正不同。左端同时要求适用域，不将未核实事实计入分歧。 -/
theorem difference_iff (f : Facts) :
    (literal.applies f ∧ analogy.applies f ∧ ¬ (literal.holds f ↔ analogy.holds f)) ↔
      comparable f ∧ f.form = .jointStock ∧ claimConditions f := by
  cases hf : f.form <;>
    simp [literal, analogy, hf, expressForm, securityInterpArt10BarsProceduralDefense]

/-- 其他债权人的请求必须指向提供担保时的唯一股东。财产独立未获证明是独立要件。 -/
theorem other_creditor_iff (f : Facts) (s : Nat) (cause : Option Bool)
    (h : f.question = .otherCreditor s cause) :
    analogy.holds f ↔ soleBeneficiary f ∧ cause = some true ∧
      s = f.beneficiary ∧ f.debtor.independence = .failed := by
  simp only [analogy, claimConditions, h, Veil.sole_iff]
  constructor
  · rintro ⟨hu, hc, hs, _, hp⟩
    exact ⟨hu, hc, hs, hp⟩
  · rintro ⟨hu, hc, rfl, hp⟩
    exact ⟨hu, hc, rfl, hu, hp⟩

/-- 一人公司的财产独立举证失败可以触发公司法第 23 条第 3 款，
但不能补出第 10 条第二句所需的清偿不能原因。 -/
theorem independence_alone_insufficient (f : Facts) (h : soleBeneficiary f)
    (hp : f.debtor.independence = .failed)
    (hq : f.question = .otherCreditor f.beneficiary (some false)) :
    Veil.sole f.debtor f.beneficiary = true ∧ ¬ analogy.holds f ∧ ¬ literal.holds f := by
  have hn : ¬ analogy.holds f := by rw [other_creditor_iff f _ _ hq]; simp
  exact ⟨(Veil.sole_iff _ _).mpr ⟨h, hp⟩, hn, fun hl => hn hl.2⟩

/-- 同受一人控制或全部签字都不消去其他股东。补丁的书面一致决也不能代替主体审查。 -/
theorem other_owner_blocks_both (f : Facts) (t : Nat)
    (ht : t ∈ f.debtor.owners) (hne : t ≠ f.beneficiary) :
    ¬ literal.holds f ∧ ¬ analogy.holds f := by
  have hu : ¬ soleBeneficiary f := fun h => hne ((h t).mp ht)
  exact ⟨fun h => hu h.2.1, fun h => hu h.1⟩

/-- 全员回避时，按剩余权数机械交叉相乘会把零签字算作达标。
已有第八条两候选的适用域均排除这种输入，任何签字数都不能由该模型得出结论。 -/
theorem full_recusal_no_signature_conclusion (day total signed attend yes : Nat) (p : Prop) :
    art15GuaranteePasses 0 attend yes = false ∧
    signatureReadingExcluding ⟨total, total, 0⟩ = true ∧
    ¬ ConclusionAt signatureCandidates day ⟨total, total, signed⟩ p := by
  refine ⟨art15_empty_eligible_impossible _ _, by simp [signatureReadingExcluding], ?_⟩
  have h := invalid_signature_ineligible day ⟨total, total, signed⟩ (.inl (Nat.le_refl _))
  rintro ⟨⟨c, hm, he⟩, _⟩
  simp only [signatureCandidates, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact h.1 he
  · exact h.2 he

theorem outside_domain_no_conclusion (f : Facts) (day : Nat) (p : Prop)
    (hn : ¬ comparable f) : ¬ ConclusionAt readings day f p := by
  rintro ⟨⟨c, hm, he⟩, _⟩
  simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact hn he.2.2

theorem special_or_unknown_no_conclusion (f : Facts) (day : Nat) (p : Prop)
    (h : f.kind ≠ some .ordinary ∨ f.otherNationalVenue ≠ some false ∨
      f.acquisitionAid ≠ some false ∨ f.debtor.owners = []) :
    ¬ ConclusionAt readings day f p := by
  have hn : ¬ comparable f := by
    rintro ⟨hk, hv, ha, ho, _⟩
    rcases h with h | h | h | h
    · exact h hk
    · exact h hv
    · exact h ha
    · exact ho h
  exact outside_domain_no_conclusion f day p hn

theorem pending_evidence_no_conclusion (f : Facts) (day s : Nat) (p : Prop)
    (cause : Option Bool) (h : f.question = .otherCreditor s cause)
    (hp : cause = none ∨ f.debtor.independence = .pending) :
    ¬ ConclusionAt readings day f p := by
  apply outside_domain_no_conclusion
  rintro ⟨_, _, _, _, hm⟩
  rw [h] at hm
  exact hp.elim hm.1 hm.2

theorem analogy_never_current (day : Nat) (f : Facts) :
    ¬ analogy.eligibleAt day f := by
  intro h
  exact Bool.false_ne_true h.1

/-- 在已确定适用新公司法的样本中，现有候选集能肯定第十条明文覆盖的全部条件。
这只回答文本覆盖问题。 -/
theorem express_coverage_iff (day : Nat) (hd : 20240701 ≤ day) (f : Facts) :
    ConclusionAt readings day f True ↔
      comparable f ∧ f.form = .limited ∧ claimConditions f := by
  have ha : literal.basis.activeOn day = true := by
    simp only [literal, AuthorityBasis.activeOn]
    have h : 20210101 ≤ day := by omega
    simpa using h
  have ht : literal.holds f ↔ f.form = .limited ∧ claimConditions f := by
    cases hk : f.form <;> simp [literal, hk, expressForm, securityInterpArt10BarsProceduralDefense]
  have hm : literal ∈ readings := by simp [readings]
  constructor
  · rintro ⟨⟨c, hc, he⟩, hall⟩
    simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨he.2.2, ht.mp ((hall _ hm he).mpr trivial)⟩
    · exact (analogy_never_current day f he).elim
  · rintro ⟨hf, h⟩
    refine ⟨⟨literal, hm, rfl, ha, hf⟩, ?_⟩
    intro c hc he
    simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨fun _ => trivial, fun _ => ht.mpr h⟩
    · exact (analogy_never_current day f he).elim

/-- 同一股东在名册中有两条记录，程序抗辩的比较不以财产独立举证完成为前提。 -/
def specimen (q : Question) (proof : Veil.ProofStatus) : Facts :=
  ⟨.jointStock, ⟨7, [42, 42], proof⟩, 42, some .ordinary, some false, some false, q⟩

theorem procedural_disagreement :
    DisagreeOn (fun f => comparable f ∧ f.question = .proceduralDefense)
      literal.holds analogy.holds := by
  refine ⟨specimen .proceduralDefense .pending, ⟨?_, rfl⟩, .inr ⟨?_, ?_⟩⟩
  · simp [comparable, specimen]
  · simp [analogy, claimConditions, soleBeneficiary, specimen]
  · exact fun h => Bool.false_ne_true h.1

theorem other_creditor_disagreement :
    DisagreeOn (fun f => comparable f ∧ f.question = .otherCreditor 42 (some true))
      literal.holds analogy.holds := by
  refine ⟨specimen (.otherCreditor 42 (some true)) .failed, ⟨?_, rfl⟩, .inr ⟨?_, ?_⟩⟩
  · simp [comparable, specimen]
  · rw [other_creditor_iff _ _ _ rfl]
    simp [soleBeneficiary, specimen]
  · exact fun h => Bool.false_ne_true h.1

/-- 即使采用现有治理模型的书面决定读法且置备合规，仍要分开判断内部票数与外部抗辩。 -/
theorem written_decision_does_not_settle_defense (attend yes : Nat) :
    (art112JscPowersAndSingleShareholder.expected ⟨.established, .established, .established⟩
      ).singleShareholderJscDecisionCompliant = .established ∧
    art15GuaranteePatched 0 0 0 true = true ∧
    art15GuaranteePasses 0 attend yes = false ∧
    ¬ literal.holds (specimen .proceduralDefense .pending) ∧
    analogy.holds (specimen .proceduralDefense .pending) := by
  refine ⟨rfl, rfl, art15_empty_eligible_impossible attend yes, fun h => Bool.false_ne_true h.1, ?_⟩
  simp [analogy, claimConditions, soleBeneficiary, specimen]

end CnLaw.Findings.SoleShareholderGuarantee
