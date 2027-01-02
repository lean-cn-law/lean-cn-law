import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 农村土地承包经营权的保护、交回、妇女权益、继承与互换转让

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日施行；
原文取自 `corpus/rural_land_contract_law.md`）第二章第四节。

## 覆盖条号

- 建模：第 27、28、29、30、31、32、33、34、35 条（9 条，各款均进入判断）。

## 建模口径

- 第 27 条：承包期内发包方不得收回承包地；不得以退出土地承包经营权作为农户进城落户的
  条件；进城落户农户按自愿有偿原则在本集体经济组织内转让经营权或者交回承包地，也可
  流转土地经营权；交回或者依法收回时对提高土地生产能力的投入有权获得补偿。
  其中第二款只以「是否设置退地条件」为判断，落户结果独立记录，不随其结果改变本款判断。
- 第 28 条：承包期内不得调整承包地；自然灾害严重毁损等特殊情形下对个别农户之间承包的
  耕地、草地作适当调整，须经村民会议三分之二以上成员或者三分之二以上村民代表同意，
  并报乡（镇）人民政府与县级人民政府农业农村、林业和草原等主管部门批准；承包合同
  约定不得调整的，依照约定。林地不在可调整地类之列。
- 第 29 条：依法预留的机动地、依法开垦等方式增加的、发包方依法收回和承包方依法、自愿
  交回的三类土地，应当用于调整承包土地或者承包给新增人口。
- 第 30 条：承包期内承包方可以自愿交回承包地，可以获得合理补偿，但应当提前半年以书面
  形式通知发包方；承包期内交回承包地的，承包期内不得再要求承包土地。
- 第 31 条：妇女结婚，在新居住地未取得承包地的，发包方不得收回其原承包地；妇女离婚或者
  丧偶，仍在原居住地生活或者不在原居住地生活但在新居住地未取得承包地的，同样不得
  收回其原承包地。
- 第 32 条：承包人应得的承包收益依照继承法的规定继承；林地承包的承包人死亡，其继承人
  可以在承包期内继续承包。
- 第 33 条：承包方之间为方便耕种或者各自需要，可以对属于同一集体经济组织的土地的
  土地承包经营权进行互换，并向发包方备案。
- 第 34 条：经发包方同意，承包方可以将全部或者部分土地承包经营权转让给本集体经济组织
  的其他农户，由该农户同发包方确立新的承包关系，原承包方与发包方在该土地上的承包
  关系即行终止。
- 第 35 条：土地承包经营权互换、转让的，当事人可以向登记机构申请登记；未经登记，
  不得对抗善意第三人。

## 规范空白（interpretiveGap，非立法缺陷）

- 第 27 条第四款"发包方依法收回承包地"的"依法"所指的实体事由与程序不在本条内，本模块
  只按外部已核定的合法性事实判断补偿权，不自行认定收回合法。
- 第 30 条"合理补偿"的计算标准与"半年"的起止计算方式未由本条明确。
- 第 32 条"继承人可以在承包期内继续承包"的行权程序、是否须经发包方同意未由本条明确。
- 第 33 条向发包方"备案"是否为互换的生效要件、未备案的法律后果未由本条明确。

第 27 条第三款的引导支持、鼓励属政策性表述（constructiveLeave），不作缺陷登记。
零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.RuralLand.ContractProtection

open CnLaw
open CnLaw.LegalModel
open CnLaw.LawSource
open CnLaw.Organization

/-! ## 法源 -/

@[legal_source] def art27p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 27, "1"⟩
  quotation := "承包期内，发包方不得收回承包地。"

@[legal_source] def art27p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 27, "2"⟩
  quotation := "国家保护进城农户的土地承包经营权。不得以退出土地承包经营权作为农户进城落户的条件。"

@[legal_source] def art27p3Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 27, "3"⟩
  quotation := "承包期内，承包农户进城落户的，引导支持其按照自愿有偿原则依法在本集体经济组织内转让土地承包经营权或者将承包地交回发包方，也可以鼓励其流转土地经营权。"

@[legal_source] def art27p4Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 27, "4"⟩
  quotation := "承包期内，承包方交回承包地或者发包方依法收回承包地时，承包方对其在承包地上投入而提高土地生产能力的，有权获得相应的补偿。"

@[legal_source] def art28p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 28, "1"⟩
  quotation := "承包期内，发包方不得调整承包地。"

@[legal_source] def art28p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 28, "2"⟩
  quotation := "承包期内，因自然灾害严重毁损承包地等特殊情形对个别农户之间承包的耕地和草地需要适当调整的，必须经本集体经济组织成员的村民会议三分之二以上成员或者三分之二以上村民代表的同意，并报乡（镇）人民政府和县级人民政府农业农村、林业和草原等主管部门批准。承包合同中约定不得调整的，按照其约定。"

@[legal_source] def art29Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 29, "1"⟩
  quotation := "下列土地应当用于调整承包土地或者承包给新增人口：\n（一）集体经济组织依法预留的机动地；\n（二）通过依法开垦等方式增加的；\n（三）发包方依法收回和承包方依法、自愿交回的。"

@[legal_source] def art30Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 30, "1"⟩
  quotation := "承包期内，承包方可以自愿将承包地交回发包方。承包方自愿交回承包地的，可以获得合理补偿，但是应当提前半年以书面形式通知发包方。承包方在承包期内交回承包地的，在承包期内不得再要求承包土地。"

@[legal_source] def art31Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 31, "1"⟩
  quotation := "承包期内，妇女结婚，在新居住地未取得承包地的，发包方不得收回其原承包地；妇女离婚或者丧偶，仍在原居住地生活或者不在原居住地生活但在新居住地未取得承包地的，发包方不得收回其原承包地。"

@[legal_source] def art32p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 32, "1"⟩
  quotation := "承包人应得的承包收益，依照继承法的规定继承。"

@[legal_source] def art32p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 32, "2"⟩
  quotation := "林地承包的承包人死亡，其继承人可以在承包期内继续承包。"

@[legal_source] def art33Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 33, "1"⟩
  quotation := "承包方之间为方便耕种或者各自需要，可以对属于同一集体经济组织的土地的土地承包经营权进行互换，并向发包方备案。"

@[legal_source] def art34Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 34, "1"⟩
  quotation := "经发包方同意，承包方可以将全部或者部分的土地承包经营权转让给本集体经济组织的其他农户，由该农户同发包方确立新的承包关系，原承包方与发包方在该土地上的承包关系即行终止。"

@[legal_source] def art35Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 35, "1"⟩
  quotation := "土地承包经营权互换、转让的，当事人可以向登记机构申请登记。未经登记，不得对抗善意第三人。"

/-! ## 三值逻辑辅助引理 -/

@[legal_auxiliary "三值逻辑强 Kleene 合取的纯辅助化简引理，不对应独立规范判断"]
private theorem fs_and_left_negated (a : FactStatus) : FactStatus.and .negated a = .negated := rfl

@[legal_auxiliary "三值逻辑强 Kleene 合取的纯辅助化简引理，不对应独立规范判断"]
private theorem fs_and_right_negated (a : FactStatus) : FactStatus.and a .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑强 Kleene 析取与成立的纯辅助等价引理，不对应独立规范判断"]
private theorem fs_or_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑强 Kleene 否定的纯辅助等价引理，不对应独立规范判断"]
private theorem fs_not_established_iff (a : FactStatus) :
    FactStatus.not a = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑强 Kleene 否定的纯辅助常量化简，不对应独立规范判断"]
private theorem fs_not_established : FactStatus.not .established = .negated := rfl

/-! ## 第 27 条 承包地收回的禁止、进城农户与投入补偿 -/

/-- 第二十七条第一款：承包期内发包方收回承包地的，落入禁止。 -/
@[legal_model] def takeBackProhibited (inTerm takeBack : FactStatus) : FactStatus :=
  inTerm.and takeBack

@[legal_model] def art27p1Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art27p1Text, methods := [.literal]
     conclusion := "承包期内，发包方不得收回承包地；承包期内且发包方作出收回行为的，落入禁止。"
     scopeNote := "只判承包期内与收回行为的组合；发包方主体资格依第十三条确定，承包期是否尚未届满由外部核定。第四款所称'依法收回'的合法性来源在其他条文，本条第一款仅设原则性禁止。"
     externalFacts := ["是否处于承包期内", "发包方是否作出收回承包地的行为"] },
   takeBackProhibited⟩

/-- 第二十七条第二款：以退出土地承包经营权作为农户进城落户条件的，落入禁止。
    本款只以「是否设置退地条件」为判断；落户结果（已落户、落户被拒或未落户、待定）
    作为独立记录的事实传入，不参与也不改变判断：设置该条件即落入禁止，未设置即不落入
    禁止，设置与否待定则结论待定，对一切落户结果均如此。 -/
@[legal_model] def exitAsSettlementConditionProhibited
    (_settledIntoCity usingExitAsCondition : FactStatus) : FactStatus :=
  usingExitAsCondition

@[legal_model] def art27p2Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art27p2Text, methods := [.literal]
     conclusion := "国家保护进城农户的土地承包经营权；不得以退出土地承包经营权作为农户进城落户的条件。本款禁止的是把退出土地承包经营权设为进城落户条件的做法：只要设置了该条件即落入禁止，不以农户已经落户为前提，也不因落户被拒或尚未落户而排除；未设置该条件即不落入禁止；设置与否待定则结论待定。"
     scopeNote := "只评本款，不推定具体责任。判断只取决于发包方是否设置「以退出土地承包经营权作为农户进城落户的条件」，落户结果（已落户、落户被拒或未落户、待定）单独记录，对全部落户结果判断不变；承包经营权是否实际退出、落户是否已经完成均非要件。国家保护进城农户土地承包经营权的宣示本身不另设判定谓词。"
     externalFacts := ["农户进城落户的结果（已落户、落户被拒或未落户、待定），仅独立记录，不影响本款判断", "发包方是否设置以退出土地承包经营权作为农户进城落户的条件"] },
   exitAsSettlementConditionProhibited⟩

/-- 第二十七条第三款：进城落户农户自愿有偿、依法、在本集体经济组织内转让或交回的
处置路径。属引导性规定，不设强制义务。 -/
@[legal_model] def voluntaryExitPath
    (inTerm settled voluntary compensated withinCollective legal : FactStatus) : FactStatus :=
  inTerm.and (settled.and (voluntary.and (compensated.and (withinCollective.and legal))))

@[legal_model] def art27p3Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art27p3Text, methods := [.literal, .purposive]
     conclusion := "承包期内承包农户进城落户的，引导支持其按照自愿有偿原则依法在本集体经济组织内转让土地承包经营权或者将承包地交回发包方，也可以鼓励其流转土地经营权。承包期内、已进城落户、自愿、有偿、本集体经济组织内、依法六项同时具备时，落入该引导支持路径。"
     scopeNote := "第三款的引导、支持、鼓励属政策性表述（constructiveLeave），不作立法缺陷登记；本判断只标识自愿有偿路径的构成条件，不把未走该路径认定为违法，也不判断受让方资格与流转合同效力。"
     externalFacts := ["是否处于承包期内", "承包农户是否已进城落户", "是否自愿", "是否有偿", "是否在本集体经济组织内", "是否符合法律规定"] },
   voluntaryExitPath⟩

/-- 第二十七条第四款：承包方交回或者发包方依法收回承包地时，对其在承包地上投入而
提高土地生产能力的，有权获得相应补偿。 -/
@[legal_model] def improvementCompensation
    (inTerm returned lawfulTakeBack improvedProductivity : FactStatus) : FactStatus :=
  inTerm.and ((returned.or lawfulTakeBack).and improvedProductivity)

@[legal_model] def art27p4Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art27p4Text, methods := [.literal]
     conclusion := "承包期内，承包方交回承包地或者发包方依法收回承包地时，承包方对其在承包地上投入而提高土地生产能力的，有权获得相应的补偿；承包期内、交回或依法收回、投入提高生产能力三项同时具备时补偿权成立。"
     scopeNote := "只判补偿权的构成要件是否成立与补偿权归属承包方；'依法收回'的合法性由外部核定，补偿数额与计算方式不在本条明文，留待其他规范与事实认定（interpretiveGap）。"
     externalFacts := ["是否处于承包期内", "承包方是否交回承包地", "发包方是否依法收回承包地", "承包方的投入是否提高土地生产能力"] },
   improvementCompensation⟩

theorem takeBackProhibited_iff (inTerm takeBack : FactStatus) :
    takeBackProhibited inTerm takeBack = .established ↔
      inTerm = .established ∧ takeBack = .established := by
  simp [takeBackProhibited, FactStatus.and_eq_established_iff]

/-- 承包期之外的收回行为不落入本款禁止。 -/
theorem no_takeback_outside_term (takeBack : FactStatus) :
    takeBackProhibited .negated takeBack = .negated := by
  cases takeBack <;> rfl

/-- 承包期内发包方作出收回行为，即落入禁止。 -/
theorem takeback_during_term_forbidden :
    takeBackProhibited .established .established = .established := by decide

/-- 本款判断值就是「是否设置退地条件」的事实状态，落户结果不入判断式。 -/
theorem exitAsSettlementConditionProhibited_eq
    (settledIntoCity usingExitAsCondition : FactStatus) :
    exitAsSettlementConditionProhibited settledIntoCity usingExitAsCondition =
      usingExitAsCondition := rfl

/-- 不变性：固定是否设置退地条件，任取两个落户结果，本款判断值相同。 -/
theorem exitAsSettlementConditionProhibited_invariant_settlement
    (usingExitAsCondition settled₁ settled₂ : FactStatus) :
    exitAsSettlementConditionProhibited settled₁ usingExitAsCondition =
      exitAsSettlementConditionProhibited settled₂ usingExitAsCondition := rfl

theorem exitAsSettlementConditionProhibited_iff
    (settledIntoCity usingExitAsCondition : FactStatus) :
    exitAsSettlementConditionProhibited settledIntoCity usingExitAsCondition = .established ↔
      usingExitAsCondition = .established :=
  Iff.rfl

/-- 设置与否为否时，无论落户结果如何，结论保留为否。 -/
theorem exitAsSettlementConditionProhibited_negated_iff
    (settledIntoCity usingExitAsCondition : FactStatus) :
    exitAsSettlementConditionProhibited settledIntoCity usingExitAsCondition = .negated ↔
      usingExitAsCondition = .negated :=
  Iff.rfl

/-- 设置与否待定时，无论落户结果如何，结论保留为待定。 -/
theorem exitAsSettlementConditionProhibited_undetermined_iff
    (settledIntoCity usingExitAsCondition : FactStatus) :
    exitAsSettlementConditionProhibited settledIntoCity usingExitAsCondition = .undetermined ↔
      usingExitAsCondition = .undetermined :=
  Iff.rfl

/-- 以退出承包经营权作为进城落户条件，落入第二十七条第二款禁止；对落户结果全称成立。 -/
theorem exit_condition_forbidden (settledIntoCity : FactStatus) :
    exitAsSettlementConditionProhibited settledIntoCity .established = .established := rfl

/-- 未以退出作为落户条件时，不落入本款禁止；对落户结果全称成立。 -/
theorem no_exit_condition_no_prohibition (settledIntoCity : FactStatus) :
    exitAsSettlementConditionProhibited settledIntoCity .negated = .negated := rfl

/-- 是否设置退地条件待定时，结论待定；对落户结果全称成立。 -/
theorem exit_condition_undetermined (settledIntoCity : FactStatus) :
    exitAsSettlementConditionProhibited settledIntoCity .undetermined = .undetermined := rfl

/-- 场景一：拒绝退地而落户被拒（未落户），只要设置了退地条件，仍落入本款禁止。 -/
theorem exit_condition_settlement_refused_forbidden :
    exitAsSettlementConditionProhibited .negated .established = .established := rfl

/-- 场景二：先退地再落户（已落户），设置了退地条件的同样落入本款禁止。 -/
theorem exit_before_settlement_forbidden :
    exitAsSettlementConditionProhibited .established .established = .established := rfl

/-- 落户结果待定时，只要设置了退地条件，仍落入本款禁止。 -/
theorem exit_condition_settlement_undetermined_forbidden :
    exitAsSettlementConditionProhibited .undetermined .established = .established := rfl

theorem voluntaryExitPath_iff
    (inTerm settled voluntary compensated withinCollective legal : FactStatus) :
    voluntaryExitPath inTerm settled voluntary compensated withinCollective legal = .established ↔
      inTerm = .established ∧ settled = .established ∧ voluntary = .established ∧
        compensated = .established ∧ withinCollective = .established ∧ legal = .established := by
  simp [voluntaryExitPath, FactStatus.and_eq_established_iff]

/-- 非自愿的交回不属于第三款的引导支持路径。 -/
theorem non_voluntary_exit_not_supported
    (inTerm settled compensated withinCollective legal : FactStatus) :
    voluntaryExitPath inTerm settled .negated compensated withinCollective legal = .negated := by
  simp [voluntaryExitPath, fs_and_left_negated, fs_and_right_negated]

theorem improvementCompensation_iff
    (inTerm returned lawfulTakeBack improvedProductivity : FactStatus) :
    improvementCompensation inTerm returned lawfulTakeBack improvedProductivity = .established ↔
      inTerm = .established ∧
        (returned = .established ∨ lawfulTakeBack = .established) ∧
          improvedProductivity = .established := by
  simp [improvementCompensation, FactStatus.and_eq_established_iff, fs_or_established_iff]

/-- 投入未提高土地生产能力的，不享有第四款的补偿权。 -/
theorem no_improvement_no_compensation
    (inTerm returned lawfulTakeBack : FactStatus) :
    improvementCompensation inTerm returned lawfulTakeBack .negated = .negated := by
  simp [improvementCompensation, fs_and_right_negated]

/-- 承包方自愿交回承包地并已提高生产能力的，补偿权成立。 -/
theorem returned_with_improvement_compensable :
    improvementCompensation .established .established .negated .established = .established := by
  decide

/-! ## 第 28 条 承包地调整的禁止与法定例外 -/

/-- 第二十八条第二款的同意门槛：村民会议三分之二以上成员或者三分之二以上村民代表；
    总数非正或同意人数超过总数时不构成有效表决。 -/
@[legal_model] def adjustmentTwoThirds (total yes : Nat) : Bool :=
  decide (0 < total) && decide (yes ≤ total) && decide (2 * total ≤ 3 * yes)

/-- 成员会议门槛或者村民代表门槛达到其一即满足第二十八条第二款的同意要件。 -/
@[legal_model] def adjustmentConsent
    (memberTotal memberYes repTotal repYes : Nat) : Bool :=
  adjustmentTwoThirds memberTotal memberYes || adjustmentTwoThirds repTotal repYes

/-- 第二十八条第二款只对耕地、草地规定特殊情形下的适当调整，林地不在其列。 -/
@[legal_auxiliary "第二十八条第二款法定可调整地类（耕地、草地）与林地的分类标签"]
inductive AdjustableLand where
  | farmland
  | grassland
  | forestland
  deriving DecidableEq, Repr

/-- 该地类是否属于第二十八条第二款可作适当调整的耕地、草地。 -/
@[legal_model] def adjustmentInScope : AdjustableLand → Bool
  | .farmland => true
  | .grassland => true
  | .forestland => false

/-- 第二十八条第一款：承包期内发包方调整承包地的，落入禁止。 -/
@[legal_model] def adjustmentProhibited (inTerm adjust : FactStatus) : FactStatus :=
  inTerm.and adjust

/-- 第二十八条第二款法定例外：承包期内、特殊情形、可调整地类、个别农户之间、
村民会议或村民代表同意、主管部门批准，且承包合同未约定不得调整。 -/
@[legal_model] def adjustmentLawful
    (inTerm special scope individual consent approval contractForbids : FactStatus) : FactStatus :=
  inTerm.and (special.and (scope.and (individual.and (consent.and (approval.and contractForbids.not)))))

@[legal_model] def art28p1Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art28p1Text, methods := [.literal]
     conclusion := "承包期内，发包方不得调整承包地；承包期内且发包方作出调整行为的，落入禁止。"
     scopeNote := "只判承包期内与调整行为的组合；第二款特殊情形下的法定例外由 adjustmentLawful 单独判断，不与本款禁止混同。"
     externalFacts := ["是否处于承包期内", "发包方是否作出调整承包地的行为"] },
   adjustmentProhibited⟩

@[legal_model] def art28p2Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art28p2Text, methods := [.literal, .systematic]
     conclusion := "承包期内因自然灾害严重毁损承包地等特殊情形，对个别农户之间承包的耕地和草地需要适当调整的，必须经本集体经济组织成员的村民会议三分之二以上成员或者三分之二以上村民代表的同意，并报乡（镇）人民政府和县级人民政府农业农村、林业和草原等主管部门批准；承包合同中约定不得调整的，按照其约定。七项要件均具备且合同未约定不得调整时，调整才落入法定例外。"
     scopeNote := "只判法定例外的要件组合与合同特约优先；同意门槛以 adjustmentConsent 的整数交叉比较单独判断。是否属于'自然灾害严重毁损等特殊情形'、'个别农户之间'、'适当'由外部核定；批准机关是否为乡（镇）人民政府与县级人民政府农业农村、林业和草原等主管部门，属批准事实的组成部分。承包合同约定不得调整的，即便其余要件具备也不得调整。"
     externalFacts := ["是否处于承包期内", "是否属于自然灾害严重毁损承包地等特殊情形", "是否属于可调整地类", "是否为个别农户之间", "是否经成员会议或村民代表会议三分之二以上同意", "是否经乡（镇）人民政府与县级人民政府主管部门批准", "承包合同是否约定不得调整"] },
   adjustmentLawful⟩

theorem adjustmentTwoThirds_iff (total yes : Nat) :
    adjustmentTwoThirds total yes = true ↔ 0 < total ∧ yes ≤ total ∧ 2 * total ≤ 3 * yes := by
  simp [adjustmentTwoThirds, decide_eq_true_eq, and_assoc]

/-- 同意票数超过应到总数时属不自洽输入，不构成有效表决。 -/
theorem adjustmentTwoThirds_rejects_votes_exceeding_total :
    adjustmentTwoThirds 3 4 = false := by decide

/-- 三人村民会议中两人同意，恰好达到三分之二。 -/
theorem adjustmentTwoThirds_exact_three : adjustmentTwoThirds 3 2 = true := by decide

/-- 三人村民会议中仅一人同意，不足三分之二。 -/
theorem adjustmentTwoThirds_three_one : adjustmentTwoThirds 3 1 = false := by decide

/-- 百人村民会议须六十七人同意，六十六人仍不足三分之二。 -/
theorem adjustmentTwoThirds_hundred_boundary :
    adjustmentTwoThirds 100 67 = true ∧ adjustmentTwoThirds 100 66 = false := by decide

/-- 成员门槛与村民代表门槛为或：任一达到三分之二，同意要件即满足。 -/
theorem adjustmentConsent_iff (mt my rt ry : Nat) :
    adjustmentConsent mt my rt ry = true ↔
      adjustmentTwoThirds mt my = true ∨ adjustmentTwoThirds rt ry = true := by
  simp [adjustmentConsent]

/-- 林地不属于第二十八条第二款可作适当调整的地类。 -/
theorem adjustmentInScope_iff (land : AdjustableLand) :
    adjustmentInScope land = true ↔ land ≠ .forestland := by
  cases land <;> decide

/-- 林地承包不得依第二十八条第二款的例外调整。 -/
theorem forestland_no_adjustment
    (inTerm special individual consent approval contractForbids : FactStatus) :
    adjustmentLawful inTerm special .negated individual consent approval contractForbids = .negated := by
  simp [adjustmentLawful, fs_and_left_negated, fs_and_right_negated]

theorem adjustmentLawful_iff
    (inTerm special scope individual consent approval contractForbids : FactStatus) :
    adjustmentLawful inTerm special scope individual consent approval contractForbids = .established ↔
      inTerm = .established ∧ special = .established ∧ scope = .established ∧
        individual = .established ∧ consent = .established ∧ approval = .established ∧
          contractForbids = .negated := by
  simp [adjustmentLawful, FactStatus.and_eq_established_iff, fs_not_established_iff]

/-- 未取得第二十八条第二款的同意，调整不落入法定例外。 -/
theorem adjustment_without_consent_not_lawful
    (inTerm special scope individual approval contractForbids : FactStatus) :
    adjustmentLawful inTerm special scope individual .negated approval contractForbids = .negated := by
  simp [adjustmentLawful, fs_and_left_negated, fs_and_right_negated]

/-- 承包合同约定不得调整的，即便其余要件具备，调整也不落入法定例外。 -/
theorem adjustment_contract_clause_blocks
    (inTerm special scope individual consent approval : FactStatus) :
    adjustmentLawful inTerm special scope individual consent approval .established = .negated := by
  simp [adjustmentLawful, fs_and_right_negated, fs_not_established]

/-- 承包期内发包方作出调整行为，即落入第一款禁止。 -/
theorem adjustment_during_term_forbidden :
    adjustmentProhibited .established .established = .established := by decide

/-! ## 第 29 条 可用于调整或承包给新增人口的三类土地 -/

/-- 第二十九条列举的三类土地来源。 -/
@[legal_auxiliary "第二十九条三类土地来源（机动地、依法开垦等方式增加、依法收回与自愿交回）的分类标签"]
inductive AdjustmentLandSource where
  | reservedFlexibleLand
  | increasedByReclamation
  | returnedOrReclaimed
  deriving DecidableEq, Repr

/-- 第二十九条的三类土地清单，顺序与原文一致。 -/
@[legal_model] def adjustmentLandSources : List AdjustmentLandSource :=
  [.reservedFlexibleLand, .increasedByReclamation, .returnedOrReclaimed]

/-- 某类土地是否属于第二十九条指定的三类来源。 -/
@[legal_model] def isDesignatedSource (s : AdjustmentLandSource) : Bool :=
  decide (s ∈ adjustmentLandSources)

/-- 第二十九条三类土地被"应当用于"的两类法定用途，并设其他用途以作对照。 -/
@[legal_auxiliary "第二十九条法定用途（调整承包土地、承包给新增人口）与对照用途的分类标签"]
inductive AdjustmentDestination where
  | adjustmentOfContractLand
  | newPopulation
  | otherUse
  deriving DecidableEq, Repr

/-- 用途是否为第二十九条规定的两类法定用途。 -/
@[legal_model] def destinationPermitted : AdjustmentDestination → Bool
  | .adjustmentOfContractLand => true
  | .newPopulation => true
  | .otherUse => false

/-- 三类指定土地用于法定用途的，落入第二十九条的"应当用于"。 -/
@[legal_model] def designatedUseLawful (s : AdjustmentLandSource) (d : AdjustmentDestination) : Bool :=
  isDesignatedSource s && destinationPermitted d

@[legal_model] def art29Binding : LegalModel (AdjustmentLandSource → AdjustmentDestination → Bool) :=
  ⟨{ source := art29Text, methods := [.literal]
     conclusion := "集体经济组织依法预留的机动地、通过依法开垦等方式增加的、发包方依法收回和承包方依法、自愿交回的三类土地，应当用于调整承包土地或者承包给新增人口；用于其他用途的不落入本条的法定用途。"
     scopeNote := "只核对三类土地来源与两类法定用途的组合；土地是否确系'依法预留''依法开垦''依法收回和依法、自愿交回'，以及'新增人口'的认定，由外部事实与第五、六十九条等另定。本条是来源与用途的限定，不判断调整行为本身是否合法（第二十八条）。"
     externalFacts := ["争议土地是否属于三类来源之一", "土地的用途是否为调整承包土地或承包给新增人口"] },
   designatedUseLawful⟩

theorem adjustmentLandSources_length : adjustmentLandSources.length = 3 := rfl

/-- 三类土地来源互不相同。 -/
theorem adjustmentLandSources_nodup : adjustmentLandSources.Nodup := by decide

theorem isDesignatedSource_iff (s : AdjustmentLandSource) :
    isDesignatedSource s = true ↔ s ∈ adjustmentLandSources := by
  simp [isDesignatedSource]

/-- 三类来源全部属于第二十九条指定的土地。 -/
theorem all_sources_designated (s : AdjustmentLandSource) :
    isDesignatedSource s = true := by
  cases s <;> decide

/-- 用途属法定两类（调整承包土地、承包给新增人口）之一时才被允许。 -/
theorem destinationPermitted_iff (d : AdjustmentDestination) :
    destinationPermitted d = true ↔ d ≠ .otherUse := by
  cases d <;> decide

/-- 三类指定土地用于其他用途的，不符合第二十九条的用途限定。 -/
theorem other_use_not_lawful (s : AdjustmentLandSource) :
    designatedUseLawful s .otherUse = false := by
  cases s <;> decide

theorem designatedUseLawful_iff (s : AdjustmentLandSource) (d : AdjustmentDestination) :
    designatedUseLawful s d = true ↔ d ≠ .otherUse := by
  cases s <;> cases d <;> decide

/-! ## 第 30 条 自愿交回、合理补偿、提前半年书面通知与再要求限制 -/

/-- "提前半年"以月计为六个月。 -/
@[legal_model] def halfYearMonths : Nat := 6

/-- 提前通知的期限是否达到半年（六个月）。 -/
@[legal_model] def advanceNoticeOk (months : Nat) : Bool :=
  decide (halfYearMonths ≤ months)

/-- 第三十条自愿交回：承包期内、自愿、书面、提前半年通知发包方四项同时具备。 -/
@[legal_model] def voluntaryReturnLawful
    (inTerm voluntary written notice : FactStatus) : FactStatus :=
  inTerm.and (voluntary.and (written.and notice))

/-- 第三十条合理补偿请求权：承包期内自愿交回承包地并提前半年以书面形式通知发包方的，
承包方即享有获得合理补偿的请求权。请求权成立不以发包方实际支付或者拟支付的补偿是否合理
为前提；补偿是否实际支付、是否合理属补偿义务履行与数额确定问题。 -/
@[legal_model] def returnCompensationEntitled
    (inTerm voluntary written notice : FactStatus) : FactStatus :=
  voluntaryReturnLawful inTerm voluntary written notice

/-- 承包期内交回承包地后，在承包期内再要求承包土地的，落入第三十条禁止。 -/
@[legal_model] def reRequestBarred
    (inTerm returnedInTerm reRequest : FactStatus) : FactStatus :=
  inTerm.and (returnedInTerm.and reRequest)

@[legal_model] def art30Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art30Text, methods := [.literal]
     conclusion := "承包期内，承包方可以自愿将承包地交回发包方；自愿交回的可以获得合理补偿，但应当提前半年以书面形式通知发包方；承包期内交回承包地的，在承包期内不得再要求承包土地。承包期内、自愿、书面、提前半年通知四项同时具备时，交回落入本条许可路径，承包方取得合理补偿请求权；发包方是否实际支付或者补偿是否合理不影响请求权成立。"
     scopeNote := "只判交回的许可路径、补偿请求权与再要求限制；'合理补偿'的数额标准与'半年'期间的起止计算未由本条明确（interpretiveGap），以外部事实核定。提前通知以月数输入，半年按六个月计，月历起算点由外部核定。补偿请求权仅以合法自愿交回为要件；发包方拒付、少付或者拟付补偿是否合理，属补偿义务履行与数额确定问题，不以之否定请求权本身。"
     externalFacts := ["是否处于承包期内", "是否自愿交回", "是否采用书面形式", "是否提前半年通知（提前通知的月数）", "是否在承包期内交回后又要求承包土地"] },
   voluntaryReturnLawful⟩

theorem halfYearMonths_eq : halfYearMonths = 6 := rfl

theorem advanceNoticeOk_iff (months : Nat) :
    advanceNoticeOk months = true ↔ 6 ≤ months := by
  unfold advanceNoticeOk halfYearMonths
  exact decide_eq_true_iff

/-- 提前五个月通知，不足半年。 -/
theorem notice_five_months_fails : advanceNoticeOk 5 = false := by decide

/-- 提前六个月通知，恰好达到半年。 -/
theorem notice_six_months_ok : advanceNoticeOk 6 = true := by decide

theorem voluntaryReturnLawful_iff
    (inTerm voluntary written notice : FactStatus) :
    voluntaryReturnLawful inTerm voluntary written notice = .established ↔
      inTerm = .established ∧ voluntary = .established ∧
        written = .established ∧ notice = .established := by
  simp [voluntaryReturnLawful, FactStatus.and_eq_established_iff]

/-- 未采用书面形式通知的，交回不落入第三十条的许可路径。 -/
theorem return_requires_written (inTerm voluntary notice : FactStatus) :
    voluntaryReturnLawful inTerm voluntary .negated notice = .negated := by
  simp [voluntaryReturnLawful, fs_and_left_negated, fs_and_right_negated]

/-- 非自愿的交回不落入第三十条的自愿交回路径。 -/
theorem return_requires_voluntary (inTerm written notice : FactStatus) :
    voluntaryReturnLawful inTerm .negated written notice = .negated := by
  simp [voluntaryReturnLawful, fs_and_left_negated, fs_and_right_negated]

/-- 未提前半年通知的，交回不落入第三十条的许可路径。 -/
theorem return_requires_advance_notice (inTerm voluntary written : FactStatus) :
    voluntaryReturnLawful inTerm voluntary written .negated = .negated := by
  simp [voluntaryReturnLawful, fs_and_right_negated]

theorem returnCompensationEntitled_iff
    (inTerm voluntary written notice : FactStatus) :
    returnCompensationEntitled inTerm voluntary written notice = .established ↔
      inTerm = .established ∧ voluntary = .established ∧
        written = .established ∧ notice = .established := by
  simp [returnCompensationEntitled, voluntaryReturnLawful, FactStatus.and_eq_established_iff]

/-- 全称定理：补偿请求权只取决于合法自愿交回，其成立与否不取决于发包方实际支付或者
拟支付的补偿是否合理（补偿是否合理不进入请求权判断）。 -/
theorem art30_compensation_claim_independent_of_payment
    (inTerm voluntary written notice : FactStatus) :
    returnCompensationEntitled inTerm voluntary written notice =
      voluntaryReturnLawful inTerm voluntary written notice := rfl

/-- 反例边界：承包方在承包期内自愿交回并提前半年书面通知（四项均成立）的，即使发包方拒付
或者仅提出不合理补偿，承包方的合理补偿请求权仍成立。 -/
theorem art30_claim_survives_refusal_or_unreasonable_payment :
    returnCompensationEntitled .established .established .established .established = .established := by
  decide

/-- 非自愿交回的，不享有第三十条的补偿资格。 -/
theorem no_lawful_return_no_compensation (inTerm written notice : FactStatus) :
    returnCompensationEntitled inTerm .negated written notice = .negated := by
  simp [returnCompensationEntitled, voluntaryReturnLawful, fs_and_left_negated,
    fs_and_right_negated]

/-- 未在承包期内交回的，不享有第三十条的补偿资格。 -/
theorem no_in_term_return_no_compensation (voluntary written notice : FactStatus) :
    returnCompensationEntitled .negated voluntary written notice = .negated := rfl

theorem reRequestBarred_iff (inTerm returnedInTerm reRequest : FactStatus) :
    reRequestBarred inTerm returnedInTerm reRequest = .established ↔
      inTerm = .established ∧ returnedInTerm = .established ∧ reRequest = .established := by
  simp [reRequestBarred, FactStatus.and_eq_established_iff]

/-- 承包期内交回承包地后又要求承包土地的，落入第三十条禁止。 -/
theorem re_request_after_return_barred :
    reRequestBarred .established .established .established = .established := by decide

/-- 承包期内未交回承包地的，不发生第三十条"不得再要求承包土地"的限制。 -/
theorem reRequestBarred_requires_return (reRequest : FactStatus) :
    reRequestBarred .established .negated reRequest = .negated := by
  simp [reRequestBarred, fs_and_left_negated, fs_and_right_negated]

/-! ## 第 31 条 妇女结婚、离婚、丧偶时的原承包地保护 -/

/-- 第三十一条前段：承包期内妇女结婚，在新居住地未取得承包地的，发包方不得收回
其原承包地。 -/
@[legal_model] def womanMarriageReclaimProhibited
    (inTerm woman married newLandObtained : FactStatus) : FactStatus :=
  inTerm.and (woman.and (married.and newLandObtained.not))

/-- 第三十一条后段：承包期内妇女离婚或者丧偶，仍在原居住地生活，或者不在原居住地
生活但在新居住地未取得承包地的，发包方不得收回其原承包地。 -/
@[legal_model] def womanDivorceWidowReclaimProhibited
    (inTerm woman divorcedOrWidowed stillOriginalResidence newLandObtained : FactStatus) : FactStatus :=
  inTerm.and (woman.and (divorcedOrWidowed.and (stillOriginalResidence.or newLandObtained.not)))

@[legal_model] def art31MarriageBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art31Text, methods := [.literal, .purposive]
     conclusion := "承包期内妇女结婚，在新居住地未取得承包地的，发包方不得收回其原承包地；承包期内、妇女、结婚、新居住地未取得承包地四项同时成立时，收回落入禁止。"
     scopeNote := "只判结婚情形下原承包地保护的构成要件；输入事实为'在新居住地是否已取得承包地'，未取得的即该事实被否定，由外部核定；'妇女'身份与婚姻事实亦由外部核定。本条是第 27 条第一款禁止在妇女权益上的具体化，不以妇女是否仍在本集体生活为条件。"
     externalFacts := ["是否处于承包期内", "承包方是否为妇女", "是否结婚", "在新居住地是否已取得承包地"] },
   womanMarriageReclaimProhibited⟩

@[legal_model] def art31DivorceWidowBinding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art31Text, methods := [.literal, .purposive]
     conclusion := "承包期内妇女离婚或者丧偶，仍在原居住地生活，或者不在原居住地生活但在新居住地未取得承包地的，发包方不得收回其原承包地；两组条件任一成立即落入禁止。"
     scopeNote := "只判离婚或丧偶情形下原承包地保护的构成要件；'仍在原居住地生活'与'在新居住地是否已取得承包地'由外部事实核定，未取得即该事实被否定。离婚与丧偶适用同一规则，不另作区分判断。"
     externalFacts := ["是否处于承包期内", "承包方是否为妇女", "是否离婚或者丧偶", "是否仍在原居住地生活", "在新居住地是否已取得承包地"] },
   womanDivorceWidowReclaimProhibited⟩

theorem womanMarriageReclaimProhibited_iff
    (inTerm woman married newLandObtained : FactStatus) :
    womanMarriageReclaimProhibited inTerm woman married newLandObtained = .established ↔
      inTerm = .established ∧ woman = .established ∧ married = .established ∧
        newLandObtained = .negated := by
  simp [womanMarriageReclaimProhibited, FactStatus.and_eq_established_iff, fs_not_established_iff]

/-- 妇女结婚且在新居住地未取得承包地的，不得收回原承包地。 -/
theorem married_no_new_land_protected :
    womanMarriageReclaimProhibited .established .established .established .negated = .established := by
  decide

/-- 妇女结婚且在新居住地已取得承包地的，保护不成立。 -/
theorem married_with_new_land_not_protected :
    womanMarriageReclaimProhibited .established .established .established .established = .negated := by
  decide

/-- 新居住地是否取得承包地待定时，保护是否成立同样待定。 -/
theorem married_new_land_pending :
    womanMarriageReclaimProhibited .established .established .established .undetermined = .undetermined := by
  decide

theorem womanDivorceWidowReclaimProhibited_iff
    (inTerm woman divorcedOrWidowed stillOriginalResidence newLandObtained : FactStatus) :
    womanDivorceWidowReclaimProhibited inTerm woman divorcedOrWidowed stillOriginalResidence
      newLandObtained = .established ↔
      inTerm = .established ∧ woman = .established ∧ divorcedOrWidowed = .established ∧
        (stillOriginalResidence = .established ∨ newLandObtained = .negated) := by
  simp [womanDivorceWidowReclaimProhibited, FactStatus.and_eq_established_iff,
    fs_or_established_iff, fs_not_established_iff]

/-- 离婚后仍居住在原居住地的，不得收回其原承包地。 -/
theorem divorce_still_original_protected :
    womanDivorceWidowReclaimProhibited .established .established .established .established
      .negated = .established := by
  decide

/-- 离婚后不在原居住地生活，但在新居住地未取得承包地的，仍不得收回原承包地。 -/
theorem divorce_left_no_new_land_protected :
    womanDivorceWidowReclaimProhibited .established .established .established .negated
      .negated = .established := by
  decide

/-- 离婚后不在原居住地生活且在新居住地已取得承包地的，保护不成立。 -/
theorem divorce_left_with_new_land_not_protected :
    womanDivorceWidowReclaimProhibited .established .established .established .negated
      .established = .negated := by
  decide

/-- 承包期之外不适用第三十一条的特别保护。 -/
theorem woman_protection_outside_term :
    womanMarriageReclaimProhibited .negated .established .established .negated = .negated := by
  decide

/-! ## 第 32 条 承包收益继承与林地继承人继续承包 -/

/-- 第三十二条第一款：承包人应得的承包收益，承包人死亡且依继承法继承的，发生继承。 -/
@[legal_model] def incomeInherited (contractorDied inheritanceLaw : FactStatus) : FactStatus :=
  contractorDied.and inheritanceLaw

/-- 第三十二条第二款适用的承包地类别：仅林地承包允许继承人继续承包。 -/
@[legal_auxiliary "第三十二条第二款仅林地承包的继承人可继续承包，区分林地与耕地、草地的分类标签"]
inductive InheritableLand where
  | forestland
  | farmland
  | grassland
  deriving DecidableEq, Repr

/-- 该地类的承包人死亡后，其继承人是否可以在承包期内继续承包。 -/
@[legal_model] def heirMayContinue : InheritableLand → Bool
  | .forestland => true
  | .farmland => false
  | .grassland => false

/-- 第三十二条第二款：林地承包、承包人死亡、存在继承人、在承包期内四项同时成立时，
继承人可以继续承包。 -/
@[legal_model] def forestlandHeirContinue
    (forestland contractorDied heir inTerm : FactStatus) : FactStatus :=
  forestland.and (contractorDied.and (heir.and inTerm))

@[legal_model] def art32p1Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32p1Text, methods := [.literal, .systematic]
     conclusion := "承包人应得的承包收益，依照继承法的规定继承；承包人死亡且继承法适用于该收益时，继承发生。承包收益继承不因承包方式为家庭承包而排除。"
     scopeNote := "只判承包收益继承的触发条件；继承法上的继承人范围、顺序、份额与遗嘱效力转由继承法（现为民法典继承编）调整，本模块不判。承包收益的具体范围亦由其他规范与事实认定（interpretiveGap）。"
     externalFacts := ["承包人是否死亡", "继承法是否适用于该承包收益"] },
   incomeInherited⟩

@[legal_model] def art32p2Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art32p2Text, methods := [.literal]
     conclusion := "林地承包的承包人死亡，其继承人可以在承包期内继续承包；林地承包、承包人死亡、存在继承人、在承包期内四项同时成立时，继承人取得继续承包的资格。"
     scopeNote := "只判继续承包的资格要件；继续承包是否须经发包方同意、是否变更承包合同、继承人范围如何确定，本条未作规定，留待其他规范填补（interpretiveGap）。第二款限于林地承包，耕地、草地承包不适用。"
     externalFacts := ["是否为林地承包", "承包人是否死亡", "是否存在继承人", "是否在承包期内"] },
   forestlandHeirContinue⟩

theorem incomeInherited_iff (contractorDied inheritanceLaw : FactStatus) :
    incomeInherited contractorDied inheritanceLaw = .established ↔
      contractorDied = .established ∧ inheritanceLaw = .established := by
  simp [incomeInherited, FactStatus.and_eq_established_iff]

/-- 承包人未死亡的，承包收益继承不成立。 -/
theorem income_inheritance_requires_death (inheritanceLaw : FactStatus) :
    incomeInherited .negated inheritanceLaw = .negated := by
  simp [incomeInherited, fs_and_left_negated]

/-- 仅林地承包的继承人可以在承包期内继续承包。 -/
theorem heirMayContinue_iff (land : InheritableLand) :
    heirMayContinue land = true ↔ land = .forestland := by
  cases land <;> decide

/-- 耕地、草地承包的承包人不适用继承人继续承包。 -/
theorem no_heir_continue_non_forestland :
    heirMayContinue .farmland = false ∧ heirMayContinue .grassland = false := by
  decide

theorem forestlandHeirContinue_iff
    (forestland contractorDied heir inTerm : FactStatus) :
    forestlandHeirContinue forestland contractorDied heir inTerm = .established ↔
      forestland = .established ∧ contractorDied = .established ∧
        heir = .established ∧ inTerm = .established := by
  simp [forestlandHeirContinue, FactStatus.and_eq_established_iff]

/-- 非林地承包的，不适用第二款继承人继续承包。 -/
theorem heir_continue_requires_forestland (contractorDied heir inTerm : FactStatus) :
    forestlandHeirContinue .negated contractorDied heir inTerm = .negated := by
  simp [forestlandHeirContinue, fs_and_left_negated]

/-- 承包人未死亡的，不适用第二款继承人继续承包。 -/
theorem heir_continue_requires_death (forestland heir inTerm : FactStatus) :
    forestlandHeirContinue forestland .negated heir inTerm = .negated := by
  simp [forestlandHeirContinue, fs_and_left_negated, fs_and_right_negated]

/-- 承包期届满后的，不适用第二款继承人继续承包。 -/
theorem heir_continue_requires_in_term (forestland contractorDied heir : FactStatus) :
    forestlandHeirContinue forestland contractorDied heir .negated = .negated := by
  simp [forestlandHeirContinue, fs_and_right_negated]

/-! ## 第 33 条 同一集体经济组织内的土地承包经营权互换 -/

/-- 两块承包地是否属于同一集体经济组织（以集体经济组织编号比较）。 -/
@[legal_model] def sameCollectiveLand (a b : Nat) : Bool :=
  decide (a = b)

/-- 互换目的：为方便耕种或者各自需要，二者任一成立。 -/
@[legal_model] def exchangePurpose (convenience ownNeed : FactStatus) : FactStatus :=
  convenience.or ownNeed

/-- 第三十三条互换：承包方之间、属于同一集体经济组织、为方便耕种或者各自需要三项
同时成立时，可以互换。 -/
@[legal_model] def exchangePermitted
    (bothContractors sameCollective purpose : FactStatus) : FactStatus :=
  bothContractors.and (sameCollective.and purpose)

/-- 互换完成后向发包方备案。备案是否构成互换的生效要件由解释填补，本判断只记录
备案事实是否具备。 -/
@[legal_model] def exchangeWithFiling (permitted filed : FactStatus) : FactStatus :=
  permitted.and filed

@[legal_model] def art33Binding : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art33Text, methods := [.literal, .systematic]
     conclusion := "承包方之间为方便耕种或者各自需要，可以对属于同一集体经济组织的土地的土地承包经营权进行互换，并向发包方备案；承包方之间、同一集体经济组织、互换目的三项同时成立时互换获允许，并应向发包方备案。"
     scopeNote := "只判互换的允许要件与备案事实；互换双方是否为承包方、两块土地是否属于同一集体经济组织、互换目的是否成立均由外部事实核定。'向发包方备案'是否为互换的生效要件、未备案的民事后果未由本条明确（interpretiveGap），本判断将其与互换允许分开，不因未备案直接否定互换。本条不涉及发包方同意，区别于第三十四条的转让。"
     externalFacts := ["互换双方是否均为承包方", "互换的土地是否属于同一集体经济组织", "互换是否出于方便耕种或者各自需要", "是否向发包方备案"] },
   exchangePermitted⟩

theorem sameCollectiveLand_iff (a b : Nat) :
    sameCollectiveLand a b = true ↔ a = b := by
  simp [sameCollectiveLand]

theorem exchangePurpose_iff (convenience ownNeed : FactStatus) :
    exchangePurpose convenience ownNeed = .established ↔
      convenience = .established ∨ ownNeed = .established := by
  simp [exchangePurpose, fs_or_established_iff]

theorem exchangePermitted_iff (bothContractors sameCollective purpose : FactStatus) :
    exchangePermitted bothContractors sameCollective purpose = .established ↔
      bothContractors = .established ∧ sameCollective = .established ∧
        purpose = .established := by
  simp [exchangePermitted, FactStatus.and_eq_established_iff]

/-- 没有互换目的的，不落入第三十三条的互换允许。 -/
theorem exchange_without_purpose_not_permitted (bothContractors sameCollective : FactStatus) :
    exchangePermitted bothContractors sameCollective .negated = .negated := by
  simp [exchangePermitted, fs_and_right_negated]

/-- 不属于同一集体经济组织的土地的，不落入第三十三条的互换允许。 -/
theorem exchange_outside_collective_not_permitted (bothContractors purpose : FactStatus) :
    exchangePermitted bothContractors .negated purpose = .negated := by
  simp [exchangePermitted, fs_and_left_negated, fs_and_right_negated]

theorem exchangeWithFiling_iff (permitted filed : FactStatus) :
    exchangeWithFiling permitted filed = .established ↔
      permitted = .established ∧ filed = .established := by
  simp [exchangeWithFiling, FactStatus.and_eq_established_iff]

/-- 未向发包方备案的，互换备案要件不成立。 -/
theorem exchange_filing_required (permitted : FactStatus) :
    exchangeWithFiling permitted .negated = .negated := by
  simp [exchangeWithFiling, fs_and_right_negated]

/-! ## 第 34 条 经发包方同意的转让与承包关系更替 -/

/-- 第三十四条允许的转让标的范围：全部或者部分土地承包经营权。 -/
@[legal_auxiliary "第三十四条转让标的范围（全部或者部分土地承包经营权）的分类标签"]
inductive TransferScope where
  | all
  | part
  deriving DecidableEq, Repr

/-- 全部与部分土地承包经营权的转让均在第三十四条允许范围内。 -/
@[legal_model] def transferScopePermitted : TransferScope → Bool
  | .all => true
  | .part => true

/-- 受让方是否为本集体经济组织的其他农户：同一集体经济组织且为本集体其他农户。 -/
@[legal_model] def eligibleTransferee (sameCollective otherHousehold : Bool) : Bool :=
  sameCollective && otherHousehold

/-- 第三十四条转让：发包方同意、本集体经济组织内、其他农户、全部或部分标的四项
同时成立时，承包方可以转让。 -/
@[legal_model] def transferPermitted
    (consent sameCollective otherHousehold scope : FactStatus) : FactStatus :=
  consent.and (sameCollective.and (otherHousehold.and scope))

/-- 转让完成：经同意的转让实际实施（受让农户与发包方确立新承包关系）。 -/
@[legal_model] def transferCompleted (permitted performed : FactStatus) : FactStatus :=
  permitted.and performed

/-- 转让完成后的效果：受让农户同发包方确立新的承包关系。 -/
@[legal_model] def newContractEstablished (completed : FactStatus) : FactStatus := completed

/-- 转让完成后的效果：原承包方与发包方在该土地上的承包关系即行终止。 -/
@[legal_model] def originalContractTerminated (completed : FactStatus) : FactStatus := completed

@[legal_model] def art34Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art34Text, methods := [.literal]
     conclusion := "经发包方同意，承包方可以将全部或者部分的土地承包经营权转让给本集体经济组织的其他农户；发包方同意、同一集体经济组织、其他农户、全部或部分标的四项同时成立时转让获允许。"
     scopeNote := "只判转让的允许要件；'同意'须由发包方作出、受让方须为本集体经济组织的其他农户，均由外部事实核定。与第三十三条互换的区别在于本条以发包方同意为要件；与第三十六条土地经营权流转的区别在于本条转移的是土地承包经营权本身。"
     externalFacts := ["发包方是否同意", "受让方是否同属本集体经济组织", "受让方是否为本集体其他农户", "转让标的是全部还是部分土地承包经营权"] },
   transferPermitted⟩

@[legal_model] def art34EffectBinding : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art34Text, methods := [.literal, .systematic]
     conclusion := "转让一经完成，受让农户同发包方确立新的承包关系，原承包方与发包方在该土地上的承包关系即行终止；两项效果同步发生。"
     scopeNote := "只判转让完成后的两项效果及同步性；转让是否有效成立依其他规范判断，新承包关系的期限、登记与对抗依第三十五条及承包程序规定另判。"
     externalFacts := ["转让是否已经完成"] },
   newContractEstablished⟩

theorem transferScopePermitted_iff (s : TransferScope) :
    transferScopePermitted s = true := by
  cases s <;> rfl

theorem eligibleTransferee_iff (sameCollective otherHousehold : Bool) :
    eligibleTransferee sameCollective otherHousehold = true ↔
      sameCollective = true ∧ otherHousehold = true := by
  cases sameCollective <;> cases otherHousehold <;> decide

/-- 不属于同一集体经济组织的农户，不符合受让方资格。 -/
theorem outsider_not_eligible : eligibleTransferee false true = false := by decide

/-- 本集体经济组织的其他农户须为"其他农户"，承包方自身不作为受让方。 -/
theorem self_not_other_household : eligibleTransferee true false = false := by decide

theorem transferPermitted_iff
    (consent sameCollective otherHousehold scope : FactStatus) :
    transferPermitted consent sameCollective otherHousehold scope = .established ↔
      consent = .established ∧ sameCollective = .established ∧
        otherHousehold = .established ∧ scope = .established := by
  simp [transferPermitted, FactStatus.and_eq_established_iff]

/-- 未经发包方同意的转让，不落入第三十四条的允许。 -/
theorem transfer_without_consent_not_permitted
    (sameCollective otherHousehold scope : FactStatus) :
    transferPermitted .negated sameCollective otherHousehold scope = .negated := by
  simp [transferPermitted, fs_and_left_negated]

/-- 转让给本集体经济组织之外农户的，不落入第三十四条的允许。 -/
theorem transfer_to_outsider_not_permitted (consent otherHousehold scope : FactStatus) :
    transferPermitted consent .negated otherHousehold scope = .negated := by
  simp [transferPermitted, fs_and_left_negated, fs_and_right_negated]

theorem transferCompleted_iff (permitted performed : FactStatus) :
    transferCompleted permitted performed = .established ↔
      permitted = .established ∧ performed = .established := by
  simp [transferCompleted, FactStatus.and_eq_established_iff]

theorem newContractEstablished_iff (completed : FactStatus) :
    newContractEstablished completed = .established ↔ completed = .established := Iff.rfl

theorem originalContractTerminated_iff (completed : FactStatus) :
    originalContractTerminated completed = .established ↔ completed = .established := Iff.rfl

/-- 新承包关系确立与原承包关系终止同步发生，无先后之分。 -/
theorem transfer_effects_simultaneous (completed : FactStatus) :
    newContractEstablished completed = originalContractTerminated completed := rfl

/-- 未经同意的转让不应视为已完成转让。 -/
theorem transfer_without_consent_not_completed (performed : FactStatus) :
    transferCompleted (transferPermitted .negated .established .established .established) performed =
      .negated := by
  simp [transferCompleted, transferPermitted, fs_and_left_negated]

/-! ## 第 35 条 互换、转让的登记与对抗善意第三人 -/

/-- 第三十五条登记对抗：已登记的可对抗善意第三人；未登记且第三人为善意的，
不得对抗该第三人。 -/
@[legal_model] def transferOpposable
    (registered goodFaithThirdParty : FactStatus) : FactStatus :=
  registered.or goodFaithThirdParty.not

@[legal_model] def art35Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art35Text, methods := [.literal, .systematic]
     conclusion := "土地承包经营权互换、转让的，当事人可以向登记机构申请登记；未经登记，不得对抗善意第三人。已登记的可以对抗善意第三人；未登记且第三人为善意的，不得对抗该第三人；未登记但第三人非善意的，不受本条对抗限制。"
     scopeNote := "只判登记事实与第三人的善意状态对对抗力的影响；'可以申请登记'为授权性规定，登记不是互换、转让的生效要件，登记机构、登记程序与'善意'的具体认定由其他规范与事实认定。本判断把未登记与第三人善意两项同时成立作为不得对抗的条件，第三人是否存在、是否善意由外部核定。"
     externalFacts := ["互换、转让是否已办理登记", "第三人是否为善意第三人"] },
   transferOpposable⟩

theorem transferOpposable_iff (registered goodFaithThirdParty : FactStatus) :
    transferOpposable registered goodFaithThirdParty = .established ↔
      registered = .established ∨ goodFaithThirdParty = .negated := by
  simp [transferOpposable, fs_or_established_iff, fs_not_established_iff]

/-- 已办理登记的互换、转让，可以对抗善意第三人。 -/
theorem registered_opposable (goodFaithThirdParty : FactStatus) :
    transferOpposable .established goodFaithThirdParty = .established := by
  cases goodFaithThirdParty <;> decide

/-- 未登记且第三人为善意的，不得对抗该善意第三人。 -/
theorem unregistered_good_faith_not_opposable :
    transferOpposable .negated .established = .negated := by decide

/-- 未登记但第三人并非善意的，不受"不得对抗"的限制。 -/
theorem unregistered_non_good_faith_opposable :
    transferOpposable .negated .negated = .established := by decide

/-- 未登记且第三人善意与否待定的，是否可对抗同样待定。 -/
theorem unregistered_third_party_undetermined :
    transferOpposable .negated .undetermined = .undetermined := by decide

/-- 登记待定且第三人为善意的，是否可对抗同样待定。 -/
theorem pending_registration_good_faith :
    transferOpposable .undetermined .established = .undetermined := by decide

/-! ## 法源与模型登记 -/

/-- 本模块全部实质判断的统一登记，把法源、解释与判断闭合于同一模型。 -/
@[legal_model] def moduleJudgments :=
  (takeBackProhibited, exitAsSettlementConditionProhibited, voluntaryExitPath,
   improvementCompensation, adjustmentTwoThirds, adjustmentConsent, adjustmentInScope,
   adjustmentProhibited, adjustmentLawful, adjustmentLandSources, isDesignatedSource,
   destinationPermitted, designatedUseLawful, halfYearMonths, advanceNoticeOk,
   voluntaryReturnLawful, returnCompensationEntitled, reRequestBarred,
   womanMarriageReclaimProhibited, womanDivorceWidowReclaimProhibited,
   incomeInherited, heirMayContinue, forestlandHeirContinue,
   sameCollectiveLand, exchangePurpose, exchangePermitted, exchangeWithFiling,
   transferScopePermitted, eligibleTransferee, transferPermitted, transferCompleted,
   newContractEstablished, originalContractTerminated, transferOpposable)

/-- 完整法律模型：模型值为 `moduleJudgments` 登记的判断元组，法源、解释方法与
外部事实分层登记。α 为整个判断元组类型，不是 Unit。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art27p1Text, methods := [.literal, .systematic, .purposive]
      supporting :=
        [⟨art27p2Text, .relatedProvision, "第二十七条第二款规定不得以退出土地承包经营权作为进城落户条件。"⟩,
         ⟨art27p3Text, .relatedProvision, "第二十七条第三款规定进城落户农户的自愿有偿处置路径。"⟩,
         ⟨art27p4Text, .relatedProvision, "第二十七条第四款规定交回或依法收回时对提高生产能力的投入给予补偿。"⟩,
         ⟨art28p1Text, .relatedProvision, "第二十八条第一款规定承包期内不得调整承包地。"⟩,
         ⟨art28p2Text, .relatedProvision, "第二十八条第二款规定特殊情形下调整的同意、批准要件与合同特约优先。"⟩,
         ⟨art29Text, .relatedProvision, "第二十九条规定可用于调整或承包给新增人口的三类土地。"⟩,
         ⟨art30Text, .relatedProvision, "第三十条规定自愿交回、提前半年书面通知与承包期内不得再要求承包土地。"⟩,
         ⟨art31Text, .relatedProvision, "第三十一条规定妇女结婚、离婚、丧偶时原承包地的保护。"⟩,
         ⟨art32p1Text, .relatedProvision, "第三十二条第一款规定承包收益依照继承法的规定继承。"⟩,
         ⟨art32p2Text, .relatedProvision, "第三十二条第二款规定林地承包的继承人可在承包期内继续承包。"⟩,
         ⟨art33Text, .relatedProvision, "第三十三条规定同一集体经济组织内的土地承包经营权互换与备案。"⟩,
         ⟨art34Text, .relatedProvision, "第三十四条规定经发包方同意的转让与新承包关系的设立。"⟩,
         ⟨art35Text, .relatedProvision, "第三十五条规定互换、转让的登记与对善意第三人的对抗规则。"⟩]
      conclusion := "本模块核验农村土地承包法第二章第四节第 27 至 35 条：承包期内发包方不得收回承包地，亦不得以退出土地承包经营权作为农户进城落户条件；进城落户农户可按自愿有偿原则依法在本集体经济组织内转让或交回，交回或依法收回时对提高土地生产能力的投入有权获得补偿。承包期内不得调整承包地；自然灾害严重毁损等特殊情形下对个别农户之间承包的耕地、草地作适当调整，须经村民会议三分之二以上成员或者三分之二以上村民代表同意，并报乡（镇）人民政府与县级人民政府主管部门批准，合同约定不得调整的依其约定；林地不在可调整之列。依法预留的机动地、依法开垦等方式增加的、依法收回和自愿交回的三类土地应当用于调整承包土地或者承包给新增人口。承包方可以自愿交回承包地，可以获得合理补偿，但应提前半年以书面形式通知发包方，承包期内交回后承包期内不得再要求承包土地。妇女结婚在新居住地未取得承包地的、离婚或丧偶仍在原居住地生活或者在新居住地未取得承包地的，发包方不得收回其原承包地。承包人应得的承包收益依照继承法继承；林地承包的承包人死亡，其继承人可以在承包期内继续承包。承包方之间为方便耕种或者各自需要对同一集体经济组织的土地承包经营权可以互换并备案；经发包方同意可以将全部或部分土地承包经营权转让给本集体经济组织其他农户，受让农户同发包方确立新承包关系、原承包关系即行终止。互换、转让可申请登记，未经登记不得对抗善意第三人。"
      scopeNote := "覆盖第 27 至 35 条共 9 条，全部建模。第 27 条第二款只以是否设置「以退出土地承包经营权作为进城落户的条件」为判断，落户结果独立记录、不随其结果改变本款判断。第 27 条第三款的引导支持、鼓励属政策性表述（立法有意留白），不作缺陷登记。第 30 条补偿请求权仅以承包期内自愿交回并提前半年书面通知为要件，发包方是否实际支付或者补偿是否合理不进入请求权判断。第 31 条关于新居住地的事实输入统一为「是否已取得承包地」，模型对其取否定，未取得的即该事实被否定。规范空白（待补解释空白）包括：'依法收回'的合法性基准、'合理补偿'的计算标准、林地继承人继续承包的行权程序、互换备案的效力后果；均以外部事实或解释填补，不据此登记立法缺陷。第 33 条互换与第 34 条转让依其各自要件分别判断，互换不要求发包方同意，转让以同意为要件；与 TransferRemedies 模块的第 42、46、64 条土地经营权流转解除、再流转规则分属不同条文，不重复建模。主干既有 FirstTransfer 模块对第 34 条另有按日界点的建模，本模块按相应门槛独立核验，方向一致，不相互替代，补录覆盖台账时避免重复登记。"
      assumptions := ["事实状态采用三值逻辑：成立、否定、待定，待定绝不推定为成立或否定",
        "第 27 条第二款以是否设置退地条件为本款判断，落户结果独立记录、对全部落户结果判断不变；条件为否或待定时结论相应保留为否或待定",
        "第 28 条同意门槛以精确整数交叉比较 2 × 应到人数 ≤ 3 × 同意人数，恰好三分之二为通过",
        "第 30 条'提前半年'以月为单位按六个月计，起算点与月历由外部核定",
        "第 33 条备案事实与互换允许分开判断，不因未备案直接否定互换效力",
        "第 32 条继承规则转致继承法（现为民法典继承编），本模块只判承包收益继承的触发与林地继承人继续承包的资格"]
      externalFacts := ["是否处于承包期内，是否存在收回、调整、交回、转让等行为",
        "进城落户、自愿、有偿、本集体经济组织内等事实",
        "承包地类别（耕地、草地、林地）、自然灾害严重毁损等特殊情形、个别农户之间、适当调整",
        "村民会议成员与村民代表的总人数与同意人数、主管部门批准、承包合同是否约定不得调整",
        "土地来源是否属于三类之一、土地用途是否为调整承包土地或者承包给新增人口",
        "提前通知的月数、是否采用书面形式；补偿是否实际支付及是否合理不进入补偿请求权判断",
        "妇女的婚姻状况、居住地、在新居住地是否取得承包地",
        "承包人是否死亡、是否存在继承人、继承法是否适用于承包收益",
        "互换双方是否为承包方、土地所属集体经济组织、互换目的、是否备案",
        "发包方是否同意、受让方是否为本集体其他农户、转让标的范围、转让是否完成",
        "是否办理登记、第三人是否为善意第三人"] }
    moduleJudgments

end CnLaw.Semantics.RuralLand.ContractProtection
