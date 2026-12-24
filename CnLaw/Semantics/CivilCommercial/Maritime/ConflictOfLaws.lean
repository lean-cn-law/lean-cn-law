import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国海商法》（2025 修订）涉外关系法律适用章

2025-10-28 公布，2026-05-01 起施行，全国骨架 `cn_03_005`（310 条）。
覆盖第二百九十五条至第三百零四条。官方公开文本见
https://www.ssf.gov.cn/portal/rootfiles/2025/12/10/1767095839072960-1767095839080717.pdf
以下把各条处理为外部事实连接点到准据法选择的规则族；外部连接点事实用
`FactStatus` 保持成立、否定与未查明三态，不把未查明推定为否定或成立。
输出 `Selection` 区分已确定准据法、本条规定未提供准据法与其他待核状态。

第二百九十六条第二款但书仅排除光船租赁引起船旗变更时适用新船旗国法律，
未规定替代准据法。本模块忠实保留该选择空位，不用第二百九十七条第二款
自动填补；按原船舶登记国法类推作为 `unverified` 解释候选与字面空位并列，不是现行明文。
本模块登记主要正面规则；第296条光船租赁船旗变更线索仍待法学复核，
不因此宣称既有其他海商法缺陷已获新证明。
-/

namespace CnLaw.Semantics.MaritimeConflict

open CnLaw CnLaw.LawSource CnLaw.Organization

/-! ## 准据法引用与选择结果类型 -/

/-- 本章连接点指向的准据法类别；构造子对应条文列举的连接点。 -/
@[legal_model, legal_non_action] inductive LawRef where
  | partyChosen
  | closestConnection
  | chapterFour
  | flagState
  | newFlagState
  | originalRegistry
  | registryState
  | buildingPlace
  | courtState
  | detentionPlace
  | tortPlace
  | averagePlace
  | voyageTerminationPlace
  | oilDamagePlace
  deriving DecidableEq, Repr

/-- 规则输出：已确定准据法、本条规定未提供准据法、外部事实待核。 -/
@[legal_model, legal_non_action] inductive Selection where
  | determined (law : LawRef)
  | noProvision
  | undetermined
  deriving DecidableEq, Repr

attribute [legal_auxiliary "已确定准据法的结果包装，不是法条明列项目"] Selection.determined
attribute [legal_auxiliary "本条规定未提供准据法的技术状态，不是法条明列项目"] Selection.noProvision
attribute [legal_auxiliary "外部事实未查明的技术状态，不是法条明列项目"] Selection.undetermined

/-! ## 第二百九十五条：合同选法、最密切联系与境内港口强制适用第四章 -/

@[legal_source] def art295P1 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (295 : ArticleId), "1"⟩
  quotation := "合同当事人可以选择合同适用的法律，但是法律另有规定的除外。合同当事人没有选择的，适用与合同有最密切联系的国家的法律。"

@[legal_source] def art295P2 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (295 : ArticleId), "2"⟩
  quotation := "装货港或者卸货港位于中华人民共和国境内的国际海上货物运输合同，适用本法第四章的规定。"

/-- 境内装货港或卸货港的国际海上货物运输合同优先强制适用第四章；
其余合同先排除法律另有规定，再由当事人选择，无选择时适用最密切联系地法。 -/
@[legal_model] def contractChoice
    (internationalCarriage prcPort otherwiseProvided partyChose : FactStatus) : Selection :=
  match internationalCarriage, prcPort with
  | .established, .established => .determined .chapterFour
  | .negated, _ | _, .negated =>
      match otherwiseProvided with
      | .established => .noProvision
      | .undetermined => .undetermined
      | .negated =>
          match partyChose with
          | .established => .determined .partyChosen
          | .negated => .determined .closestConnection
          | .undetermined => .undetermined
  | _, _ => .undetermined

@[legal_model] def contractChoiceBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Selection) :=
  ⟨{ source := art295P1
     methods := [.literal, .systematic]
     supporting := [⟨art295P2, .relatedProvision, "同条第二款对境内装货港或卸货港国际海上货物运输合同规定强制适用第四章。"⟩]
     conclusion := "第二款强制适用范围成立时适用本法第四章；否则先排除法律另有规定，再按当事人选择或无选择时的最密切联系地法。"
     scopeNote := "仅确定本章规则指向的准据法类别，不判断合同是否成立、第四章实体责任或最密切联系的具体国家。"
     externalFacts := ["是否属于国际海上货物运输合同、装货港或卸货港是否位于中华人民共和国境内、法律是否另有规定、当事人是否选择法律。"] },
   contractChoice⟩

theorem art295_contractChoice_iff
    (internationalCarriage prcPort otherwiseProvided partyChose : FactStatus) :
    (contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .determined .chapterFour ↔
      internationalCarriage = .established ∧ prcPort = .established) ∧
    (contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .determined .partyChosen ↔
      (internationalCarriage = .negated ∨ prcPort = .negated) ∧
        otherwiseProvided = .negated ∧ partyChose = .established) ∧
    (contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .determined .closestConnection ↔
      (internationalCarriage = .negated ∨ prcPort = .negated) ∧
        otherwiseProvided = .negated ∧ partyChose = .negated) ∧
    (contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .noProvision ↔
      (internationalCarriage = .negated ∨ prcPort = .negated) ∧
        otherwiseProvided = .established) ∧
    (contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .undetermined ↔
      ((internationalCarriage = .negated ∨ prcPort = .negated) ∧
          (otherwiseProvided = .undetermined ∨
            (otherwiseProvided = .negated ∧ partyChose = .undetermined))) ∨
        (internationalCarriage ≠ .negated ∧ prcPort ≠ .negated ∧
          (internationalCarriage = .undetermined ∨ prcPort = .undetermined))) := by
  cases internationalCarriage <;> cases prcPort <;>
    cases otherwiseProvided <;> cases partyChose <;> decide

/-- 第295条输出完整范围：任意外部事实组合下只可能得到第四章、当事人选择法、
最密切联系地法、本条未提供准据法或未定五种结果之一，不会落入其他连接点。 -/
theorem art295_contractChoice_range
    (internationalCarriage prcPort otherwiseProvided partyChose : FactStatus) :
    contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .determined .chapterFour ∨
    contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .determined .partyChosen ∨
    contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .determined .closestConnection ∨
    contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .noProvision ∨
    contractChoice internationalCarriage prcPort otherwiseProvided partyChose =
        .undetermined := by
  cases internationalCarriage <;> cases prcPort <;>
    cases otherwiseProvided <;> cases partyChose <;> decide

/-! ## 第二百九十六条：船舶所有权连接点与光船租赁船旗变更的选择空位 -/

@[legal_source] def art296P1 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (296 : ArticleId), "1"⟩
  quotation := "船舶所有权，适用船旗国法律。"

@[legal_source] def art296P2 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (296 : ArticleId), "2"⟩
  quotation := "船旗发生变更的，变更后的船舶所有权，适用新船旗国法律，但是光船租赁引起的船旗变更除外。"

@[legal_source] def art296P3 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (296 : ArticleId), "3"⟩
  quotation := "建造中的船舶所有权，船舶已经登记的，适用登记国法律；未经登记，适用船舶建造地法律。"

/-- 建造中船舶先按登记状态选择登记国法或建造地法；非建造中船舶船旗变更后，
只有争议涉及变更后的船舶所有权时才按新船旗国法，但光船租赁引起的船旗变更被
但书排除，未规定替代规则。建造中船舶声明光船租赁引起船旗变更、船旗未变更却
声明光船租赁引起变更等跨字段矛盾输入按未定拦截，不返回肯定准据法。 -/
@[legal_model] def shipOwnershipChoice
    (building registered flagChanged charterCaused postFlagChange : FactStatus) : Selection :=
  if (building = .established ∧ charterCaused = .established) ∨
      (flagChanged = .negated ∧ charterCaused = .established) then
    .undetermined
  else
    match building with
    | .established =>
        match registered with
        | .established => .determined .registryState
        | .negated => .determined .buildingPlace
        | .undetermined => .undetermined
    | .undetermined => .undetermined
    | .negated =>
        match flagChanged with
        | .negated => .determined .flagState
        | .undetermined => .undetermined
        | .established =>
            match postFlagChange with
            | .negated => .determined .flagState
            | .undetermined => .undetermined
            | .established =>
                match charterCaused with
                | .established => .noProvision
                | .negated => .determined .newFlagState
                | .undetermined => .undetermined

@[legal_model] def shipOwnershipBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → Selection) :=
  ⟨{ source := art296P2
     methods := [.literal, .systematic]
     supporting := [⟨art296P1, .relatedProvision, "同条第一款规定船舶所有权的一般连接点为船旗国法律。"⟩,
                    ⟨art296P3, .relatedProvision, "同条第三款规定建造中船舶按登记国法或建造地法。"⟩]
     conclusion := "非建造中船舶船旗变更后，争议涉及变更后的船舶所有权时适用新船旗国法；变更前的所有权争议不落入该款，仍按一般规则适用船旗国法。光船租赁引起的船旗变更仅被但书排除，本条未给出替代准据法。建造中船舶按登记状态分别适用登记国法或建造地法。"
     scopeNote := "仅按字面连接点输出准据法类别或未提供状态；不把第297条第二款原船舶登记国法自动读入第296条，也不判断所有权归属。变更后的船舶所有权与船旗变更原因等矛盾状态按未定拦截。"
     externalFacts := ["是否建造中船舶、建造中船舶是否登记、船旗是否变更、变更是否由光船租赁引起、争议是否涉及变更后的船舶所有权。"] },
   shipOwnershipChoice⟩

/-- 第296条船舶所有权字面规则的分支充要条件；船旗变更条款以“变更后的船舶所有权”
为限，光船租赁船旗变更落入未提供状态，矛盾输入按未定拦截。 -/
theorem art296_shipOwnership_iff
    (building registered flagChanged charterCaused postFlagChange : FactStatus) :
    (shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .determined .registryState ↔
      building = .established ∧ registered = .established ∧
        ¬ charterCaused = .established) ∧
    (shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .determined .buildingPlace ↔
      building = .established ∧ registered = .negated ∧
        ¬ charterCaused = .established) ∧
    (shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .determined .flagState ↔
      building = .negated ∧
        ((flagChanged = .negated ∧ ¬ charterCaused = .established) ∨
         (flagChanged = .established ∧ postFlagChange = .negated))) ∧
    (shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .determined .newFlagState ↔
      building = .negated ∧ flagChanged = .established ∧
        postFlagChange = .established ∧ charterCaused = .negated) ∧
    (shipOwnershipChoice building registered flagChanged charterCaused postFlagChange = .noProvision ↔
      building = .negated ∧ flagChanged = .established ∧
        postFlagChange = .established ∧ charterCaused = .established) ∧
    (shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .undetermined ↔
      (charterCaused = .established ∧
          (building = .established ∨ flagChanged = .negated)) ∨
        building = .undetermined ∨
        (building = .established ∧ registered = .undetermined) ∨
        (building = .negated ∧ flagChanged = .undetermined) ∨
        (building = .negated ∧ flagChanged = .established ∧
          postFlagChange = .undetermined) ∨
        (building = .negated ∧ flagChanged = .established ∧
          postFlagChange = .established ∧ charterCaused = .undetermined)) := by
  cases building <;> cases registered <;> cases flagChanged <;>
    cases charterCaused <;> cases postFlagChange <;> decide

/-- 第296条输出完整范围：任意外部事实组合下只可能得到登记国法、建造地法、
船旗国法、新船旗国法、本条未提供准据法或未定六种结果之一。 -/
theorem art296_shipOwnership_range
    (building registered flagChanged charterCaused postFlagChange : FactStatus) :
    shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .determined .registryState ∨
    shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .determined .buildingPlace ∨
    shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .determined .flagState ∨
    shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .determined .newFlagState ∨
    shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .noProvision ∨
    shipOwnershipChoice building registered flagChanged charterCaused postFlagChange =
        .undetermined := by
  cases building <;> cases registered <;> cases flagChanged <;>
    cases charterCaused <;> cases postFlagChange <;> decide

/-- 光船租赁引起船旗变更、争议涉及变更后所有权且非建造中船舶时，字面规则不产生
任何准据法。防误报：本定理仅记录待法学复核候选，不作为缺陷入库。 -/
theorem art296_bareboat_change_no_provision (registered : FactStatus) :
    shipOwnershipChoice .negated registered .established .established .established = .noProvision ∧
    shipOwnershipChoice .negated registered .established .established .established ≠
      .determined .flagState ∧
    shipOwnershipChoice .negated registered .established .established .established ≠
      .determined .newFlagState := by
  cases registered <;> decide

/-- 跨字段矛盾输入的失序回归：船旗未变更却声明光船租赁引起变更、建造中船舶
声明光船租赁引起船旗变更时，均按未定拦截，不返回登记国法等肯定准据法。 -/
theorem art296_contradictory_inputs_fail_closed :
    shipOwnershipChoice .negated .negated .negated .established .negated = .undetermined ∧
    shipOwnershipChoice .established .established .established .established .established =
      .undetermined := by
  decide

/-- 第296条解释候选的五元事实输入投影；纯技术辅助，不改变字面选择函数。 -/
@[legal_auxiliary "解释候选的五元事实输入投影，纯技术辅助"]
def shipOwnershipOfTuple
    (i : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) : Selection :=
  shipOwnershipChoice i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2

/-- 光船租赁引起船旗变更且争议涉及变更后所有权的共同适用域。 -/
@[legal_auxiliary "第296条字面空位与类推候选的共同适用域，纯技术辅助"]
def ownershipGapDomain
    (i : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) : Prop :=
  i.1 = .negated ∧ i.2.2.1 = .established ∧ i.2.2.2.1 = .established ∧
    i.2.2.2.2 = .established

instance (i : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :
    Decidable (ownershipGapDomain i) := by
  unfold ownershipGapDomain
  infer_instance

/-- 第296条字面读法在同一事实输入上的结果：直接承接字面规则输出。 -/
@[legal_auxiliary "第296条字面读法结果函数，非独立规则。"]
def ownershipLiteralResult
    (i : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) : Selection :=
  shipOwnershipOfTuple i

/-- 第296条类推读法在同一事实输入上的结果：共同适用域内按第297条第二款
类推选择原船舶登记国法，域外保持未定。仅为待法学复核的解释候选，不改变
字面规则，不预断类推在现行法下成立。 -/
@[legal_auxiliary "第296条类推原船舶登记国法结果函数，待法学复核，非现行规则。"]
def ownershipAnalogyResult
    (i : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) : Selection :=
  if ownershipGapDomain i then .determined .originalRegistry else .undetermined

/-- 第296条字面空位解释候选：但书仅排除新船旗国法，本条未提供替代准据法。 -/
@[legal_auxiliary "第296条第2款光船租赁船旗变更但书的字面空位候选，待法学复核，不认定为现行规则。"]
def ownershipLiteralGapReading :
    Interpretation.Candidate (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) where
  id := "maritime-296-bareboat-flag-change-literal-gap"
  provisionId := "cn_03_005#art296"
  methods := [.literal]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "《海商法》第296条第2款光船租赁船旗变更但书文义候选"
      effectiveDate := some 20260501
      scopeNote := "按字面读法，但书仅排除新船旗国法，本条未提供替代准据法；待法学复核。" }
  status := .unverified
  applies := ownershipGapDomain
  holds := fun i => ownershipLiteralResult i = .noProvision

/-- 第296条类推解释候选：按第297条第二款类推适用原船舶登记国法。
该候选不是现行明文；`holds` 表示类推读法的结果应为原船舶登记国法。 -/
@[legal_auxiliary "第296条类推原船舶登记国法的开放解释候选，待法学复核，不认定为现行规则。"]
def ownershipAnalogyReading :
    Interpretation.Candidate (FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) where
  id := "maritime-296-bareboat-flag-change-analogy-original-registry"
  provisionId := "cn_03_005#art296"
  methods := [.systematic, .custom "analogy"]
  basis :=
    { kind := .doctrinalOpinion
      sourceTitle := "《海商法》第297条第2款原船舶登记国法的类推对照候选"
      effectiveDate := some 20260501
      scopeNote := "主张参照第297条第2款由原船舶登记国法填补第296条但书空位；待法学复核。" }
  status := .unverified
  applies := ownershipGapDomain
  holds := fun i => ownershipAnalogyResult i = .determined .originalRegistry

/-- 第296条字面读法在共同适用域内保留空位：其结果为 `noProvision` 当且仅当
光船租赁引起船旗变更且争议涉及变更后所有权。 -/
theorem art296_literal_gap_iff
    (i : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :
    ownershipLiteralResult i = .noProvision ↔ ownershipGapDomain i := by
  rcases i with ⟨building, registered, flagChanged, charterCaused, postFlagChange⟩
  cases building <;> cases registered <;> cases flagChanged <;>
    cases charterCaused <;> cases postFlagChange <;>
    simp [ownershipLiteralResult, shipOwnershipOfTuple, shipOwnershipChoice, ownershipGapDomain]

/-- 第296条类推读法选且仅选原船舶登记国法：在共同适用域内结果为
`determined originalRegistry`，域外保持未定，且任何已确定输出都只能是原登记国法。
仅刻画待法学复核的解释候选，不主张该类推为现行法。 -/
theorem art296_analogy_selects_iff
    (i : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus) :
    (ownershipAnalogyResult i = .determined .originalRegistry ↔ ownershipGapDomain i) ∧
    (ownershipAnalogyResult i = .undetermined ↔ ¬ ownershipGapDomain i) ∧
    (∀ law, ownershipAnalogyResult i = .determined law → law = .originalRegistry) := by
  unfold ownershipAnalogyResult
  by_cases h : ownershipGapDomain i <;> simp [h]

/-- 第296条同一事实输入下两读法分别给出结果：共同适用域内字面读法保留空位，
类推读法选原船舶登记国法，二者结果不同。仅刻画待法学复核的解释候选。 -/
theorem art296_reading_results_on_domain
    (i : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus)
    (h : ownershipGapDomain i) :
    ownershipLiteralResult i = .noProvision ∧
      ownershipAnalogyResult i = .determined .originalRegistry ∧
      ownershipLiteralResult i ≠ ownershipAnalogyResult i := by
  have hl := (art296_literal_gap_iff i).mpr h
  have ha := (art296_analogy_selects_iff i).1.mpr h
  refine ⟨hl, ha, ?_⟩
  rw [hl, ha]
  decide

/-- 光船租赁船旗变更且争议涉及变更后所有权时，字面空位读法与类推原登记国法
读法对同一待选结果（原登记国法）构成真实分歧：字面读法保留空位而不选原登记国法，
类推读法选原登记国法。 -/
theorem art296_reading_disagreement :
    Interpretation.DisagreeOn
      ownershipGapDomain
      (fun i => ownershipLiteralResult i = .determined .originalRegistry)
      (fun i => ownershipAnalogyResult i = .determined .originalRegistry) := by
  let witness : FactStatus × FactStatus × FactStatus × FactStatus × FactStatus :=
    (.negated, .negated, .established, .established, .established)
  refine ⟨witness, ?_, Or.inr ⟨?_, ?_⟩⟩
  · simp [ownershipGapDomain, witness]
  · simp [ownershipAnalogyResult, ownershipGapDomain, witness]
  · simp [ownershipLiteralResult, shipOwnershipOfTuple, shipOwnershipChoice, witness]

/-! ## 第二百九十七条：船舶抵押权连接点与原船舶登记国法 -/

@[legal_source] def art297P1 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (297 : ArticleId), "1"⟩
  quotation := "船舶抵押权，适用船旗国法律。"

@[legal_source] def art297P2 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (297 : ArticleId), "2"⟩
  quotation := "船舶在光船租赁以前或者光船租赁期间，设立船舶抵押权的，适用原船舶登记国法律。"

@[legal_source] def art297P3 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (297 : ArticleId), "3"⟩
  quotation := "建造中的船舶抵押权，船舶已经登记的，适用登记国法律；未经登记，适用船舶建造地法律。"

/-- 建造中船舶抵押权按登记状态选择；非建造中船舶在光船租赁以前或期间设立
抵押权的，明文适用原船舶登记国法，否则适用船旗国法。建造中船舶同时声明
光船租赁设立抵押权属于跨字段矛盾输入，按未定拦截。 -/
@[legal_model] def mortgageChoice
    (building registered charterMortgage : FactStatus) : Selection :=
  if building = .established ∧ charterMortgage = .established then
    .undetermined
  else
    match building with
    | .established =>
        match registered with
        | .established => .determined .registryState
        | .negated => .determined .buildingPlace
        | .undetermined => .undetermined
    | .undetermined => .undetermined
    | .negated =>
        match charterMortgage with
        | .established => .determined .originalRegistry
        | .negated => .determined .flagState
        | .undetermined => .undetermined

@[legal_model] def mortgageBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → Selection) :=
  ⟨{ source := art297P2
     methods := [.literal, .systematic]
     supporting := [⟨art297P1, .relatedProvision, "同条第一款规定船舶抵押权的一般连接点为船旗国法律。"⟩,
                    ⟨art297P3, .relatedProvision, "同条第三款规定建造中船舶抵押权按登记国法或建造地法。"⟩]
     conclusion := "光船租赁以前或期间设立船舶抵押权，本条明文适用原船舶登记国法律；非该情形适用船旗国法；建造中船舶抵押权依登记状态确定。"
     scopeNote := "charterMortgage 是外部核定的复合事实（在光船租赁以前或期间设立抵押权）；不把该明文扩张到第296条所有权。"
     externalFacts := ["是否建造中船舶、建造中船舶是否登记、抵押权是否在光船租赁以前或期间设立。"] },
   mortgageChoice⟩

theorem art297_mortgageChoice_iff
    (building registered charterMortgage : FactStatus) :
    (mortgageChoice building registered charterMortgage = .determined .registryState ↔
      building = .established ∧ registered = .established ∧
        ¬ charterMortgage = .established) ∧
    (mortgageChoice building registered charterMortgage = .determined .buildingPlace ↔
      building = .established ∧ registered = .negated ∧
        ¬ charterMortgage = .established) ∧
    (mortgageChoice building registered charterMortgage =
        .determined .originalRegistry ↔
      building = .negated ∧ charterMortgage = .established) ∧
    (mortgageChoice building registered charterMortgage = .determined .flagState ↔
      building = .negated ∧ charterMortgage = .negated) ∧
    (mortgageChoice building registered charterMortgage = .undetermined ↔
      (building = .established ∧ charterMortgage = .established) ∨
        building = .undetermined ∨
        (building = .established ∧ registered = .undetermined) ∨
        (building = .negated ∧ charterMortgage = .undetermined)) := by
  cases building <;> cases registered <;> cases charterMortgage <;> decide

/-- 第297条输出完整范围：任意外部事实组合下只可能得到登记国法、建造地法、
原船舶登记国法、船旗国法或未定五种结果之一，不会输出本条未提供准据法或其他连接点。 -/
theorem art297_mortgageChoice_range
    (building registered charterMortgage : FactStatus) :
    mortgageChoice building registered charterMortgage = .determined .registryState ∨
    mortgageChoice building registered charterMortgage = .determined .buildingPlace ∨
    mortgageChoice building registered charterMortgage = .determined .originalRegistry ∨
    mortgageChoice building registered charterMortgage = .determined .flagState ∨
    mortgageChoice building registered charterMortgage = .undetermined := by
  cases building <;> cases registered <;> cases charterMortgage <;> decide

/-- 建造中船舶同时声明光船租赁设立抵押权的矛盾输入按未定拦截，
不返回登记国法或建造地法等肯定准据法。 -/
theorem art297_building_charter_mortgage_fail_closed :
    mortgageChoice .established .established .established = .undetermined := by
  decide

/-- 相同外部事实下，第296条字面规则未提供准据法，而第297条第二款明文
指向原船舶登记国法，体现两处立法表述差异。
防误报：本定理仅记录待法学复核候选，不作为缺陷入库。 -/
theorem art296_contrast_art297 (registered : FactStatus) :
    shipOwnershipChoice .negated registered .established .established .established = .noProvision ∧
    mortgageChoice .negated registered .established = .determined .originalRegistry := by
  cases registered <;> decide

/-! ## 第二百九十八条至第三百条：船舶优先权、留置权与受偿顺序 -/

@[legal_source] def art298 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (298 : ArticleId), "1"⟩
  quotation := "船舶优先权，适用法院地法律。"

@[legal_model] def maritimeLienChoice : Selection := .determined .courtState

@[legal_model] def maritimeLienBinding : LegalModel Selection :=
  ⟨{ source := art298
     methods := [.literal]
     conclusion := "船舶优先权统一适用法院地法律，不另设其他连接点。"
     scopeNote := "只确定准据法为法院地法，不判断船舶优先权是否成立或具体受偿数额。"
     externalFacts := ["受理案件的法院所在地。"] },
   maritimeLienChoice⟩

theorem art298_maritimeLien_iff :
    maritimeLienChoice = .determined .courtState := rfl

@[legal_source] def art299 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (299 : ArticleId), "1"⟩
  quotation := "船舶留置权，适用船舶被留置地法律。"

@[legal_model] def detentionLienChoice : Selection := .determined .detentionPlace

@[legal_model] def detentionLienBinding : LegalModel Selection :=
  ⟨{ source := art299
     methods := [.literal]
     conclusion := "船舶留置权适用船舶被留置地法律。"
     scopeNote := "只确定准据法为船舶被留置地法，不判断留置权是否成立或留置是否合法。"
     externalFacts := ["船舶实际被留置的地点。"] },
   detentionLienChoice⟩

theorem art299_detentionLien_iff :
    detentionLienChoice = .determined .detentionPlace := rfl

@[legal_source] def art300 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (300 : ArticleId), "1"⟩
  quotation := "船舶优先权、船舶留置权和船舶抵押权相互之间的受偿顺序，适用法院地法律。"

@[legal_model] def priorityOrderChoice : Selection := .determined .courtState

@[legal_model] def priorityOrderBinding : LegalModel Selection :=
  ⟨{ source := art300
     methods := [.literal]
     conclusion := "三类船舶担保权利相互之间的受偿顺序统一适用法院地法律。"
     scopeNote := "只确定受偿顺序的准据法为法院地法，不判断各类权利是否存在或具体顺位。"
     externalFacts := ["受理案件的法院所在地。"] },
   priorityOrderChoice⟩

theorem art300_priorityOrder_iff :
    priorityOrderChoice = .determined .courtState := rfl

/-! ## 第三百零一条：船舶碰撞责任的连接点与协议选择 -/

@[legal_source] def art301P1 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (301 : ArticleId), "1"⟩
  quotation := "船舶碰撞责任，适用侵权行为地法律。船舶碰撞发生在公海的，适用法院地法律。同一国籍船舶发生碰撞的，碰撞船舶之间的责任，适用船旗国法律。"

@[legal_source] def art301P2 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (301 : ArticleId), "2"⟩
  quotation := "船舶碰撞发生后，当事人协议选择适用法律的，按照其协议。"

/-- 碰撞后协议选择优先；无协议时，只有“碰撞船舶之间”且同一国籍的船舶碰撞责任
适用船旗国法；非同一国籍或争议不属于碰撞船舶之间时，公海碰撞适用法院地法，
非公海适用侵权行为地法。 -/
@[legal_model] def collisionChoice
    (agreedAfterCollision highSeas sameNationality betweenCollidingShips : FactStatus) : Selection :=
  match agreedAfterCollision with
  | .established => .determined .partyChosen
  | .undetermined => .undetermined
  | .negated =>
      match betweenCollidingShips.and sameNationality with
      | .established => .determined .flagState
      | .undetermined => .undetermined
      | .negated =>
          match highSeas with
          | .established => .determined .courtState
          | .negated => .determined .tortPlace
          | .undetermined => .undetermined

@[legal_model] def collisionBinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Selection) :=
  ⟨{ source := art301P1
     methods := [.literal, .systematic]
     supporting := [⟨art301P2, .relatedProvision, "同条第二款规定碰撞发生后当事人协议选择适用法律按其协议。"⟩]
     conclusion := "协议选择优先；无协议时，只有争议属于碰撞船舶之间的责任且船舶同一国籍才适用船旗国法；非同一国籍或非碰撞船舶之间的责任，公海碰撞适用法院地法，其他适用侵权行为地法。"
     scopeNote := "仅按连接点选择准据法类别，不判断碰撞责任成立、过失比例或协议有效性；船旗国规则以‘碰撞船舶之间的责任’为法定限定，不扩张到货主、旅客或岸上设施等第三人请求。"
     externalFacts := ["碰撞发生后是否存在协议选择、碰撞是否发生在公海、碰撞船舶是否同一国籍、争议是否属于碰撞船舶之间的责任。"] },
   collisionChoice⟩

theorem art301_collisionChoice_iff
    (agreed highSeas sameNationality betweenCollidingShips : FactStatus) :
    (collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .determined .partyChosen ↔
      agreed = .established) ∧
    (collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .determined .flagState ↔
      agreed = .negated ∧ betweenCollidingShips = .established ∧
        sameNationality = .established) ∧
    (collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .determined .courtState ↔
      agreed = .negated ∧
        (betweenCollidingShips = .negated ∨ sameNationality = .negated) ∧
        highSeas = .established) ∧
    (collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .determined .tortPlace ↔
      agreed = .negated ∧
        (betweenCollidingShips = .negated ∨ sameNationality = .negated) ∧
        highSeas = .negated) ∧
    (collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .undetermined ↔
      agreed = .undetermined ∨
        (agreed = .negated ∧ betweenCollidingShips ≠ .negated ∧
          sameNationality ≠ .negated ∧
          (betweenCollidingShips = .undetermined ∨ sameNationality = .undetermined)) ∨
        (agreed = .negated ∧
          (betweenCollidingShips = .negated ∨ sameNationality = .negated) ∧
          highSeas = .undetermined)) := by
  cases agreed <;> cases highSeas <;> cases sameNationality <;>
    cases betweenCollidingShips <;> decide

/-- 第301条输出完整范围：任意外部事实组合下只可能得到协议选择法、船旗国法、
法院地法、侵权行为地法或未定五种结果之一，不会输出本条未提供准据法或其他连接点。 -/
theorem art301_collisionChoice_range
    (agreed highSeas sameNationality betweenCollidingShips : FactStatus) :
    collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .determined .partyChosen ∨
    collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .determined .flagState ∨
    collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .determined .courtState ∨
    collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .determined .tortPlace ∨
    collisionChoice agreed highSeas sameNationality betweenCollidingShips =
        .undetermined := by
  cases agreed <;> cases highSeas <;> cases sameNationality <;>
    cases betweenCollidingShips <;> decide

/-- 同一国籍但争议并非碰撞船舶之间的责任时，不得适用船旗国法，
仍按公海/非公海分别落入法院地法或侵权行为地法。 -/
theorem art301_sameNationality_thirdParty_not_flag (highSeas : FactStatus) :
    collisionChoice .negated highSeas .established .negated =
      (match highSeas with
       | .established => .determined .courtState
       | .negated => .determined .tortPlace
       | .undetermined => .undetermined) := by
  cases highSeas <;> rfl

/-- 同一国籍事实已成立但“争议是否属于碰撞船舶之间”尚未核定时，
不得径行选择船旗国法，结论保持未定。 -/
theorem art301_between_unknown_undetermined :
    collisionChoice .negated .established .established .undetermined = .undetermined := by
  rfl

/-! ## 第三百零二条：共同海损理算与分摊请求 -/

@[legal_source] def art302P1 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (302 : ArticleId), "1"⟩
  quotation := "共同海损理算，适用理算地法律。"

@[legal_source] def art302P2 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (302 : ArticleId), "2"⟩
  quotation := "当事人可以协议选择共同海损分摊请求适用的法律；当事人未选择的，适用航程终止地法律。"

/-- 共同海损理算适用理算地法律，不因分摊请求协议选择而改变。 -/
@[legal_model] def generalAverageAdjustmentChoice : Selection := .determined .averagePlace

@[legal_model] def generalAverageAdjustmentBinding : LegalModel Selection :=
  ⟨{ source := art302P1
     methods := [.literal]
     conclusion := "共同海损理算适用理算地法律。"
     scopeNote := "只确定理算准据法为理算地法，不判断共同海损是否成立或理算金额。"
     externalFacts := ["共同海损理算地。"] },
   generalAverageAdjustmentChoice⟩

/-- 共同海损分摊请求先按当事人协议选择，未选择时适用航程终止地法律。 -/
@[legal_model] def generalAverageContributionChoice (agreed : FactStatus) : Selection :=
  match agreed with
  | .established => .determined .partyChosen
  | .negated => .determined .voyageTerminationPlace
  | .undetermined => .undetermined

@[legal_model] def generalAverageContributionBinding : LegalModel (FactStatus → Selection) :=
  ⟨{ source := art302P2
     methods := [.literal]
     conclusion := "共同海损分摊请求适用当事人协议选择的法律；未选择时适用航程终止地法律。"
     scopeNote := "只确定分摊请求准据法类别，不判断分摊请求权成立、数额或协议有效性。"
     externalFacts := ["当事人是否协议选择分摊请求适用的法律、航程终止地。"] },
   generalAverageContributionChoice⟩

theorem art302_generalAverage_iff (agreed : FactStatus) :
    generalAverageAdjustmentChoice = .determined .averagePlace ∧
    (generalAverageContributionChoice agreed = .determined .partyChosen ↔
      agreed = .established) ∧
    (generalAverageContributionChoice agreed = .determined .voyageTerminationPlace ↔
      agreed = .negated) ∧
    (generalAverageContributionChoice agreed = .undetermined ↔
      agreed = .undetermined) := by
  cases agreed <;> decide

/-! ## 第三百零三条、第三百零四条：海事赔偿责任限制与船舶油污损害责任 -/

@[legal_source] def art303 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (303 : ArticleId), "1"⟩
  quotation := "海事赔偿责任限制，适用法院地法律。"

@[legal_model] def limitationChoice : Selection := .determined .courtState

@[legal_model] def limitationBinding : LegalModel Selection :=
  ⟨{ source := art303
     methods := [.literal]
     conclusion := "海事赔偿责任限制适用法院地法律。"
     scopeNote := "只确定准据法为法院地法，不判断责任限制是否成立或限额数额。"
     externalFacts := ["受理案件的法院所在地。"] },
   limitationChoice⟩

theorem art303_limitationChoice_iff :
    limitationChoice = .determined .courtState := rfl

@[legal_source] def art304 : SourceText where
  provision := ⟨.registered "cn_03_005", "2026-05-01", (304 : ArticleId), "1"⟩
  quotation := "船舶油污损害责任，适用油污损害结果发生地法律。"

@[legal_model] def oilPollutionChoice : Selection := .determined .oilDamagePlace

@[legal_model] def oilPollutionBinding : LegalModel Selection :=
  ⟨{ source := art304
     methods := [.literal]
     conclusion := "船舶油污损害责任适用油污损害结果发生地法律。"
     scopeNote := "只确定准据法为油污损害结果发生地法，不判断责任成立、损害范围或赔偿数额。"
     externalFacts := ["油污损害结果实际发生地。"] },
   oilPollutionChoice⟩

theorem art304_oilPollutionChoice_iff :
    oilPollutionChoice = .determined .oilDamagePlace := rfl

/-! ## 本章连接点类型的明列映射 -/

/-- 第295至304条连接点法源类别清单，用作 `LawRef` 的明列范围模型。 -/
@[legal_model] def lawRefScope : LegalModel (List LawRef) :=
  ⟨{ source := art295P1
     methods := [.literal, .systematic]
     supporting := [
       ⟨art295P2, .relatedProvision, "境内装货港或卸货港国际海上货物运输合同适用第四章。"⟩,
       ⟨art296P1, .relatedProvision, "船舶所有权适用船旗国法律。"⟩,
       ⟨art296P2, .relatedProvision, "船旗变更后适用新船旗国法律及光船租赁例外。"⟩,
       ⟨art296P3, .relatedProvision, "建造中船舶所有权适用登记国法或建造地法。"⟩,
       ⟨art297P1, .relatedProvision, "船舶抵押权适用船旗国法律。"⟩,
       ⟨art297P2, .relatedProvision, "光船租赁期间抵押权适用原船舶登记国法律。"⟩,
       ⟨art297P3, .relatedProvision, "建造中船舶抵押权适用登记国法或建造地法。"⟩,
       ⟨art298, .relatedProvision, "船舶优先权适用法院地法律。"⟩,
       ⟨art299, .relatedProvision, "船舶留置权适用船舶被留置地法律。"⟩,
       ⟨art300, .relatedProvision, "担保权利相互间受偿顺序适用法院地法律。"⟩,
       ⟨art301P1, .relatedProvision, "船舶碰撞责任适用侵权行为地、法院地或船旗国法律。"⟩,
       ⟨art301P2, .relatedProvision, "碰撞后协议选择适用法律。"⟩,
       ⟨art302P1, .relatedProvision, "共同海损理算适用理算地法律。"⟩,
       ⟨art302P2, .relatedProvision, "共同海损分摊请求适用协议选择法或航程终止地法律。"⟩,
       ⟨art303, .relatedProvision, "海事赔偿责任限制适用法院地法律。"⟩,
       ⟨art304, .relatedProvision, "船舶油污损害责任适用油污损害结果发生地法律。"⟩]
     conclusion := "第295至304条分别列举合同选择法、最密切联系地法、第四章、船旗国法、新船旗国法、原船舶登记国法、登记国法、建造地法、法院地法、船舶被留置地法、侵权行为地法、理算地法、航程终止地法和油污损害结果发生地法。"
     scopeNote := "仅汇总本章明确出现的准据法连接点类别，不表示各连接点可互相替代，也不把光船租赁所有权类推解释列入现行结果。"
     externalFacts := ["个案外部连接点事实。"] },
   [.partyChosen, .closestConnection, .chapterFour, .flagState, .newFlagState,
    .originalRegistry, .registryState, .buildingPlace, .courtState, .detentionPlace,
    .tortPlace, .averagePlace, .voyageTerminationPlace, .oilDamagePlace]⟩

@[legal_model] def lawRefMapping : LegalModel.EnumerationMapping lawRefScope :=
  { entries := [
      ("合同当事人可以选择合同适用的法律", [.partyChosen]),
      ("与合同有最密切联系的国家的法律", [.closestConnection]),
      ("本法第四章的规定", [.chapterFour]),
      ("船旗国法律", [.flagState]),
      ("新船旗国法律", [.newFlagState]),
      ("原船舶登记国法律", [.originalRegistry]),
      ("登记国法律", [.registryState]),
      ("建造地法律", [.buildingPlace]),
      ("法院地法律", [.courtState]),
      ("船舶被留置地法律", [.detentionPlace]),
      ("侵权行为地法律", [.tortPlace]),
      ("理算地法律", [.averagePlace]),
      ("航程终止地法律", [.voyageTerminationPlace]),
      ("油污损害结果发生地法律", [.oilDamagePlace])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

end CnLaw.Semantics.MaritimeConflict
