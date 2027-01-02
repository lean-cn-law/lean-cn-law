import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第十四、十五条：故意、过失、过失法定例外闸门与假想防卫学说分歧

主法源：《中华人民共和国刑法》（2023-12-29 修正、2024-03-01 施行，`cn_08_001`）第十四条与第十五条：
- 第十四条：明知自己的行为会发生危害社会的结果，并且希望或者放任这种结果发生，因而构成犯罪的，是故意犯罪。故意犯罪，应当负刑事责任。
- 第十五条：应当预见自己的行为可能发生危害社会的结果，因为疏忽大意而没有预见，或者已经预见而轻信能够避免，以致发生这种结果的，是过失犯罪。过失犯罪，法律有规定的才负刑事责任。

隔离声明：本模块严守上游在审边界，不重复建模第13条（在审 PR #4742）与第16条不可抗力/意外事件（在审 PR #4741），
仅聚焦第14–15条主观罪过核心结构、第15条第2款过失归责法定例外闸门及假想防卫的 `CnLaw.Interpretation.DisagreeOn` 条件化推演对照。

阅读与核验导航：
1. **第14条故意主观要件与分类**：区分直接故意（明知且希望）与间接故意（明知且放任，不附加情绪冷漠要求）；
   先判总故意 `art14IntentionalCrime` 再细分类型，修复 `(U, F, F)` 信息损失，保留 `(T, U, T)` “故意成立而类型待定”。
2. **第15条第1款过失构成与第2款法定例外闸门**：区分疏忽大意过失与过于自信过失；
   证明当适用范围内确定缺乏可适用的过失犯罪处罚法律依据（`statutoryNegligenceProvision = .negated`）时，
   排除该过失归责路径的刑事责任（是否构成其他罪名或承担行政、民事责任仍须另依相应法规范判断）。
3. **假想防卫双学说 `DisagreeOn` 条件化推演对照**：
   假想防卫涉及对正当化事实前提发生错误认识（客观上不存在正在进行的不法侵害，行为人误信存在且假定事实若为真足以正当化，
   并非欠缺对损害结果的认识）。在共享论域设定（同一既遂结果犯、假定事实若为真足以正当化、其余成立条件满足、可避免性取值一致）下：
   - 不按故意犯处罚之路径（`putativeDefenseIntentNegationLiability`）：排除按故意犯处罚，仅在相应过失构成与法定处罚依据满足时保留过失处罚；
   - 严格罪责说参照路径（`putativeDefenseStrictCulpabilityLiability`）：不因事实误认而排除故意犯归责，可避免时仍保留故意犯罪归责（德法 §17 可避免禁止错误可酌情减轻）。
   模型中的布尔值 `false` 仅表征“在该模型设定下不支持按该罪归责”，不等于“整案无罪”；
   附 `(true, false, false)`、`(true, true, false)` 与 `(true, true, true)` 三组边界回归。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.IntentAndNegligence

open CnLaw CnLaw.LawSource CnLaw.Interpretation CnLaw.Organization

/-! ## 一、第十四条：故意主观要件识别与类型细分 -/

/-- 第十四条故意主观要件输入（针对同一行为、同一对象与同一法定危害结果）。
`acceptsResultIndifferently` 对应法定“放任”意志态度，不附加情绪冷漠要求。 -/
@[legal_model] structure Art14IntentInput where
  knowsHarmfulResult : FactStatus
  desiresResult : FactStatus
  acceptsResultIndifferently : FactStatus
  deriving DecidableEq, Repr

/-- 第十四条：就指定危害结果，识别是否具备明知且希望（直接故意）或放任（间接故意）的主观故意要件。 -/
@[legal_model] def art14IntentionalCrime :
    LegalModel (Art14IntentInput → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 14 "1"
       "明知自己的行为会发生危害社会的结果，并且希望或者放任这种结果发生，因而构成犯罪的，是故意犯罪。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 14 "2"
         "故意犯罪，应当负刑事责任。",
        .relatedProvision, "第2款规定故意犯罪应当负刑事责任。"⟩]
     methods := [.literal]
     conclusion := "就指定的法定危害结果，认知因素（明知）与意志因素（希望或放任）同时确立时可认定第14条故意主观要件。"
     scopeNote := "仅核第14条主观故意要件，是否构成具体犯罪仍须另行审查第13条但书、分则构成要件、违法阻却事由及责任能力。"
     externalFacts := ["行为人对同一法定危害结果的主观认识状态与希望或放任意志态度。"] },
   fun x =>
     x.knowsHarmfulResult.and (x.desiresResult.or x.acceptsResultIndifferently)⟩

/-- 第十四条故意形态细分标签。 -/
@[legal_auxiliary "第14条故意形态分类输出标签（非制定法枚举清单）"]
inductive IntentKind where
  | directIntent
  | indirectIntent
  | notIntent
  deriving DecidableEq, Repr

@[legal_model] def art14ClassifyIntent :
    LegalModel (Art14IntentInput → Option IntentKind) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 14 "1"
       "明知自己的行为会发生危害社会的结果，并且希望或者放任这种结果发生，因而构成犯罪的，是故意犯罪。"
     methods := [.literal]
     conclusion := "先判定总故意 `art14IntentionalCrime`：总故意为 `.negated` 时返回 `some .notIntent`（含 `(U, F, F)`）；总故意为 `.established` 时，希望确立归直接故意、希望否定归间接故意、希望待查则返回 `none`（故意成立而类型待定）；总故意为 `.undetermined` 时返回 `none`。"
     scopeNote := "当希望与放任同为 `.established` 时按主导态度优先归入直接故意；`none` 须结合总谓词区分“故意本身待定”与“故意成立而类型待定”，不得解读为无罪。" },
   fun x =>
     match art14IntentionalCrime.expected x with
     | .negated => some .notIntent
     | .undetermined => none
     | .established =>
       match x.desiresResult with
       | .established => some .directIntent
       | .negated => some .indirectIntent
       | .undetermined => none⟩

theorem art14_intent_iff_and_kinds (x : Art14IntentInput) :
    (art14IntentionalCrime.expected x = .established ↔
      x.knowsHarmfulResult = .established ∧
      (x.desiresResult = .established ∨ x.acceptsResultIndifferently = .established)) ∧
    (art14IntentionalCrime.expected x = .negated ↔
      x.knowsHarmfulResult = .negated ∨
      (x.desiresResult = .negated ∧ x.acceptsResultIndifferently = .negated)) ∧
    art14ClassifyIntent.expected ⟨.established, .established, .negated⟩ = some .directIntent ∧
    art14ClassifyIntent.expected ⟨.established, .negated, .established⟩ = some .indirectIntent ∧
    art14ClassifyIntent.expected ⟨.established, .negated, .negated⟩ = some .notIntent ∧
    art14ClassifyIntent.expected ⟨.established, .undetermined, .established⟩ = none ∧
    art14ClassifyIntent.expected ⟨.negated, .established, .established⟩ = some .notIntent ∧
    art14ClassifyIntent.expected ⟨.undetermined, .negated, .negated⟩ = some .notIntent ∧
    art14ClassifyIntent.expected ⟨.undetermined, .established, .negated⟩ = none := by
  simp only [art14IntentionalCrime, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.or_eq_established_iff,
    FactStatus.or_eq_negated_iff]
  exact ⟨trivial, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 二、第十五条：两类过失与第2款法定例外闸门 -/

/-- 第十五条过失犯罪输入。
其中 `oughtToForesee` 在本模型中仅挂接疏忽大意分支；
`harmfulResultOccurred` 须指与本过失风险对应且可归责于本行为的法定危害结果；
`statutoryNegligenceProvision` 指适用范围内是否存在针对本行为与本结果的可适用过失处罚法律依据（待查不得记为 `.negated`）。 -/
@[legal_model] structure Art15NegligenceInput where
  oughtToForesee : FactStatus
  failedToForeseeByInattention : FactStatus
  alreadyForesaw : FactStatus
  lightlyBelievedAvoidable : FactStatus
  harmfulResultOccurred : FactStatus
  statutoryNegligenceProvision : FactStatus
  deriving DecidableEq, Repr

/-- 第十五条第1款：疏忽大意过失或过于自信过失，且相应可归责法定危害结果已发生。 -/
@[legal_model] def art15NegligenceConduct :
    LegalModel (Art15NegligenceInput → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 15 "1"
       "应当预见自己的行为可能发生危害社会的结果，因为疏忽大意而没有预见，或者已经预见而轻信能够避免，以致发生这种结果的，是过失犯罪。"
     methods := [.literal]
     conclusion := "具备疏忽大意未预见或已经预见而轻信能避免任一路径，且相应可归责的法定危害结果已发生，方满足第15条第1款过失行为条件。"
     scopeNote := "仅评局部过失行为条件，并非两类过失互斥分类器；`alreadyForesaw` 与 `failedToForeseeByInattention` 须就同一风险、同一行为时点编码；是否负刑事责任另受第15条第2款及分则构成制约。" },
   fun x =>
     let inadvertent := x.oughtToForesee.and x.failedToForeseeByInattention
     let overconfident := x.alreadyForesaw.and x.lightlyBelievedAvoidable
     (inadvertent.or overconfident).and x.harmfulResultOccurred⟩

/-- 第十五条第2款法定例外闸门：过失犯罪，法律有规定的才负刑事责任。 -/
@[legal_model] def art15NegligenceCriminalLiability :
    LegalModel (Art15NegligenceInput → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 15 "2"
       "过失犯罪，法律有规定的才负刑事责任。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 15 "1"
         "应当预见自己的行为可能发生危害社会的结果，因为疏忽大意而没有预见，或者已经预见而轻信能够避免，以致发生这种结果的，是过失犯罪。",
        .relatedProvision, "第1款界定疏忽大意与过于自信两类过失。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在特定过失归责路径内，确定缺乏适用的过失处罚法律依据（`statutoryNegligenceProvision = .negated`）时，排除该过失归责路径的刑事责任；存在规定仅表示通过本门槛，仍须满足分则其他成立条件。"
     scopeNote := "排除该过失归责路径不自动排除其他罪名，也不当然推出民事或行政责任必然成立或免除。可作为高风险活动致损案件刑法评价的法定性前提检查。" },
   fun x =>
     (art15NegligenceConduct.expected x).and x.statutoryNegligenceProvision⟩

theorem art15_negligence_and_statutory_gate_iff (x : Art15NegligenceInput) :
    (art15NegligenceCriminalLiability.expected x = .established ↔
      ((x.oughtToForesee = .established ∧ x.failedToForeseeByInattention = .established) ∨
       (x.alreadyForesaw = .established ∧ x.lightlyBelievedAvoidable = .established)) ∧
      x.harmfulResultOccurred = .established ∧
      x.statutoryNegligenceProvision = .established) ∧
    (art15NegligenceCriminalLiability.expected x = .negated ↔
      ((x.oughtToForesee = .negated ∨ x.failedToForeseeByInattention = .negated) ∧
       (x.alreadyForesaw = .negated ∨ x.lightlyBelievedAvoidable = .negated)) ∨
      x.harmfulResultOccurred = .negated ∨
      x.statutoryNegligenceProvision = .negated) ∧
    (x.statutoryNegligenceProvision = .negated →
      art15NegligenceCriminalLiability.expected x = .negated) ∧
    art15NegligenceCriminalLiability.expected
      ⟨.established, .established, .negated, .negated, .established, .undetermined⟩ =
      .undetermined := by
  simp only [art15NegligenceCriminalLiability, art15NegligenceConduct,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff, and_assoc, or_assoc]
  refine ⟨trivial, trivial, ?_, by decide⟩
  intro hno
  exact Or.inr (Or.inr hno)

/-! ## 三、假想防卫双学说 `DisagreeOn` 条件化推演对照 -/

/-- 假想防卫抽象场景输入。
共享论域前提：针对同一既遂结果犯，行为人对正当化事实前提发生错误认识（客观上不存在正在进行的不法侵害，
行为人误信存在且假定事实若为真足以使防卫正当化，并非欠缺对损害结果的认识），其余犯罪成立条件已满足，
且两种错误判断的可避免性取值一致。 -/
@[legal_model] structure PutativeDefenseScenario where
  mistakeAvoidable : Bool
  harmfulResultOccurred : Bool
  statutoryNegligenceProvision : Bool
  deriving DecidableEq, Repr

/-- 学说一（不按故意犯处罚之结果模型 / 限制罪责说多种路径的效果参照）：
假想防卫涉及对正当化事实前提发生错误认识（误信存在正在进行的不法侵害且假定情形足以正当化），
按此路线排除按故意犯处罚，仅在误认可避免、相应构成结果发生且存在可适用过失处罚法律依据时保留过失处罚路径。 -/
@[legal_model] def putativeDefenseIntentNegationLiability :
    LegalModel (PutativeDefenseScenario → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 14 "1"
       "明知自己的行为会发生危害社会的结果，并且希望或者放任这种结果发生，因而构成犯罪的，是故意犯罪。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 15 "2"
         "过失犯罪，法律有规定的才负刑事责任。",
        .relatedProvision, "排除按故意犯处罚后，过失归责须经第15条第2款法定例外闸门检验。"⟩]
     methods := [.systematic]
     conclusion := "在此模型设定下，仅当误认可避免、相应构成结果已发生且存在适用的过失处罚规定时返回 `true`（支持过失归责路径）；`false` 仅表征该模型不支持按该罪归责，不等于整案无罪。"
     scopeNote := "仅表征排除按故意犯处罚并保留过失可能的条件化推演结果（不将限制罪责说诸变体压缩为单一结构），不作单方立法断言。" },
   fun s => s.mistakeAvoidable && s.harmfulResultOccurred && s.statutoryNegligenceProvision⟩

/-- 学说二（严格罪责说参照模型）：
假想防卫原则上不因对正当化事实前提的误认而排除故意犯归责；在其余犯罪成立条件已满足且发生相应构成结果时，
若误认可避免仍保留故意犯罪归责（对照德国 `StGB §17`，可避免的禁止错误仅允许酌情减轻而非自动免刑）。 -/
@[legal_model] def putativeDefenseStrictCulpabilityLiability :
    LegalModel (PutativeDefenseScenario → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 14 "2"
       "故意犯罪，应当负刑事责任。"
     methods := [.systematic]
     conclusion := "在此模型设定下，只要误认可避免且相应构成结果已发生，即便无适用过失处罚条款，仍返回 `true`（保留故意归责路径）；`false` 仅表征该模型不支持按该罪归责。"
     scopeNote := "与排除故意犯处罚路径并列作为条件化 `DisagreeOn` 推演对照；不预设中国现行法采纳该说，亦不替代事实错误与禁止错误的独立区分。" },
   fun s => s.mistakeAvoidable && s.harmfulResultOccurred⟩

@[legal_auxiliary "不按故意犯处罚路径布尔归责谓词（供 DisagreeOn 调用）"]
private def intentNegationHolds (s : PutativeDefenseScenario) : Prop :=
  putativeDefenseIntentNegationLiability.expected s = true

@[legal_auxiliary "严格罪责说参照路径布尔归责谓词（供 DisagreeOn 调用）"]
private def strictCulpabilityHolds (s : PutativeDefenseScenario) : Prop :=
  putativeDefenseStrictCulpabilityLiability.expected s = true

/-- 条件化分歧见证与边界回归定理：
1. 在“误认可避免（`true`）、相应构成结果已发生（`true`）、无适用过失处罚规定（`false`）”的共享设定下，两模型产生可证分歧（`DisagreeOn`）；
2. 在“误认不可避免（`false`）”的共享设定下，两模型均返回 `false`（不支持在该设定下按该罪正归责）；
3. 边界回归：`(true, false, false)` 两端均为 `false`（未发生相应结果时不分离）；
   `(true, true, true)` 两端均为 `true`（均触发归责路径，但责任性质分别为过失与故意，不可等同）。 -/
theorem putative_defense_disagree_and_unavoidable_converge :
    DisagreeOn (fun _ : PutativeDefenseScenario => True)
      intentNegationHolds strictCulpabilityHolds ∧
    (∀ h p : Bool,
      putativeDefenseIntentNegationLiability.expected ⟨false, h, p⟩ = false ∧
      putativeDefenseStrictCulpabilityLiability.expected ⟨false, h, p⟩ = false) ∧
    (putativeDefenseIntentNegationLiability.expected ⟨true, false, false⟩ = false ∧
     putativeDefenseStrictCulpabilityLiability.expected ⟨true, false, false⟩ = false) ∧
    (putativeDefenseIntentNegationLiability.expected ⟨true, true, false⟩ = false ∧
     putativeDefenseStrictCulpabilityLiability.expected ⟨true, true, false⟩ = true) ∧
    (putativeDefenseIntentNegationLiability.expected ⟨true, true, true⟩ = true ∧
     putativeDefenseStrictCulpabilityLiability.expected ⟨true, true, true⟩ = true) := by
  refine ⟨⟨⟨true, true, false⟩, trivial, Or.inr ⟨?_, ?_⟩⟩, ?_,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
  · unfold strictCulpabilityHolds putativeDefenseStrictCulpabilityLiability; decide
  · unfold intentNegationHolds putativeDefenseIntentNegationLiability; decide
  · intro h p; exact ⟨by simp [putativeDefenseIntentNegationLiability],
      by simp [putativeDefenseStrictCulpabilityLiability]⟩

theorem anchor_locations :
    art14IntentionalCrime.provision.article = .ordinary 14 ∧
    (art14IntentionalCrime.supporting.map (fun s => s.provision.article)) = [.ordinary 14] ∧
    art14ClassifyIntent.provision.article = .ordinary 14 ∧
    art15NegligenceConduct.provision.article = .ordinary 15 ∧
    art15NegligenceCriminalLiability.provision.article = .ordinary 15 ∧
    (art15NegligenceCriminalLiability.supporting.map (fun s => s.provision.article)) = [.ordinary 15] ∧
    putativeDefenseIntentNegationLiability.provision.article = .ordinary 14 ∧
    (putativeDefenseIntentNegationLiability.supporting.map (fun s => s.provision.article)) = [.ordinary 15] ∧
    putativeDefenseStrictCulpabilityLiability.provision.article = .ordinary 14 := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.IntentAndNegligence
