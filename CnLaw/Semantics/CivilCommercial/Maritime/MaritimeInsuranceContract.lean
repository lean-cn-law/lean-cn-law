import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceContract — 海上保险合同（第十三章前半）

来源：`corpus/maritime_law.md` 第十三章「海上保险合同」第二百四十条至第二百六十二条，共 23 条
（2025-10-28 修订本，2026-05-01 施行）。本模块覆盖第十三章前半：第一节一般规定（第二百四十
至二百四十五条）、第二节合同的订立、解除和转让（第二百四十六至二百五十九条）、第三节被保险人
的义务（第二百六十至二百六十二条）。

## 一、保险标的与保险价值（第二百四十二、二百四十三条）

1. 七类可保标的以 `InsurableSubject` 枚举并证明封闭（`insurable_subject_list_has_seven`、
   `every_insurable_subject_listed`）；再保险时除合同另有约定外原被保险人不享有再保险利益。
2. 保险价值有约定与法定两套：约定价值优先，未约定的按四套法定公式计算。`shipInsurableValue`
   为船壳、机器、设备、燃料、物料、索具、给养、淡水与保险费之和；`cargoInsurableValue` 为
   起运地发票价或非贸易商品实际价值、运费与保险费之和；`freightInsurableValue` 为应收运费
   总额与保险费之和；`otherInsurableValue` 为实际价值与保险费之和。四个公式均含保险费，
   以 `ship_and_cargo_values_formula`、`freight_and_other_values_formula` 逐项核验。

## 二、保险金额与超额部分无效（第二百四十四条）

`effectiveInsuredAmount = min 保险金额 保险价值`；在保险金额不超过保险价值时就是保险金额，
超过时截断为保险价值；`voidExcess` 记录超过部分，`excess_part_void` 证明超额部分为正且无效。

## 三、告知义务的分层后果（第二百四十七、二百四十八条）

1. `DisclosureFault` 分故意与非故意两档。
2. 故意不告知：保险人可解除合同、不增加保费、不退保费、解除前损失不承担赔偿责任。
3. 非故意不告知：保险人可解除合同或者要求相应增加保险费；保险责任开始前解除退还全部保费
   （可收手续费），开始后解除退还未到期保费，但航次保险合同可以不退；解除前损失承担赔偿
   责任，但未告知情况对事故发生有影响的除外。
4. 解除权自知道或者应当知道解除事由之日起超过三十日不行使而消灭。

## 四、保证条款违反的时间切分（第二百六十一条）

`WarrantyStage` 三分：违反保证之前、违反保证之后至解除通知到达前、解除通知到达后。
`insurerLiableForWarrantyBreach` 分别给出责任：违反前发生的损失负责赔偿；违反后至通知前
原则上不负责，但被保险人证明违反保证对事故没有影响、或者事故发生在已纠正违反行为之后
的除外；解除通知到达后合同已解除，不再负责。

## 五、其余条文

合同订立（第246条）、格式条款提示说明（第249条：两项义务均涵盖免责、减责及其他重大利害条款，
依请求说明另算，第二款仅建模被保险人的主张资格）、订约时已知标的损失或不可能损失
（第250条）、重复保险（第251条，沿用与《保险法》第五十六条相同的比例分摊判据）、解除与
转让（第252至258条）、预约保险（第257至259条）、保险费支付（第260条）、减损义务
（第262条）。

## 六、建模边界

保险金额、保险价值、受损价值与保险费以「分」计的 Nat 整数记录，不引入舍入；本模块对
保险人责任与解除权的判断以 `Bool` 函数承载，属外部认定的事实（是否故意、是否影响事故
发生、是否知道等）只作为输入参数，不展开证明。第251条重复保险的构成与分摊沿用与
《保险法》第五十六条相同的 `Cover`、`isDoubleInsurance`、`statutoryShares` 等判据；
现行 main 的保险法模块已改用 `Portfolio`/`Qualifies` 新接口，故本模块把第251条所需的
最小判据层内联在下方，不携带其它法律模块。海商法第251条特有的「保险价值以各合同中最高
的保险价值为准」以 `highestInsurableValue` 承载。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceContract

/-! ## 第二百五十一条的重复保险判据（模块内判据层）

下列 `Cover`、`isDoubleInsurance`、`statutoryShares` 等与《保险法》第五十六条的旧共享
模型逐字一致，海商法第二百五十一条第一款、第二款直接沿用其五项构成要件与比例分摊口径。
现行 main 的 `CnLaw.Semantics.DoubleInsurance` 已改为 `Portfolio`/`Qualifies` API，不再
导出这些名字；为保持本模块既有定理的陈述与证明不变，并避免携带非海商法模块，这里只内联
第251条实际用到的定义与三条引理。
-/

/-- 一份有效保险合同在重复保险判断中需要固定六项事实：保险人、保险标的、保险利益、
保险事故、保险金额与保险费（后两项以「分」计）。 -/
@[legal_auxiliary "合同事实的承载结构，本身不作出法律判断"]
structure Cover where
  /-- 保险人编号（同一编号代表同一保险人）。 -/
  insurer : Nat
  /-- 保险标的编号。 -/
  subjectMatter : Nat
  /-- 保险利益编号。 -/
  interest : Nat
  /-- 保险事故编号。 -/
  insuredEvent : Nat
  /-- 保险金额，单位「分」。 -/
  sumInsuredFen : Nat
  /-- 保险费，单位「分」。 -/
  premiumFen : Nat
  deriving DecidableEq, Repr

/-- 保险金额总和：分摊分母与超值判断的被比较项。 -/
@[legal_model]
def totalSumInsured (covers : List Cover) : Nat := (covers.map Cover.sumInsuredFen).sum

/-- 要件之一：同一保险标的。 -/
@[legal_model]
def sameSubjectMatter (covers : List Cover) : Bool :=
  match covers with
  | [] => false
  | c :: _ => covers.all fun d => d.subjectMatter == c.subjectMatter

/-- 要件之二：同一保险利益。 -/
@[legal_model]
def sameInsurableInterest (covers : List Cover) : Bool :=
  match covers with
  | [] => false
  | c :: _ => covers.all fun d => d.interest == c.interest

/-- 要件之三：同一保险事故。 -/
@[legal_model]
def sameInsuredEvent (covers : List Cover) : Bool :=
  match covers with
  | [] => false
  | c :: _ => covers.all fun d => d.insuredEvent == c.insuredEvent

/-- 要件之四：对同一风险分别与两个以上保险人订立保险合同（按保险人数计，不按保单数计）。 -/
@[legal_model]
def multipleInsurers : List Cover → Bool
  | [] => false
  | [_] => false
  | cs => (cs.map Cover.insurer).Nodup

/-- 要件之五：保险金额总和**超过**保险价值；等号不构成，故用严格小于的反面。 -/
@[legal_model]
def exceedsInsuredValue (covers : List Cover) (valueFen : Nat) : Bool :=
  decide (valueFen < totalSumInsured covers)

/-- 重复保险的完整判据：五项要件同时成立。 -/
@[legal_model]
def isDoubleInsurance (covers : List Cover) (valueFen : Nat) : Bool :=
  sameSubjectMatter covers && sameInsurableInterest covers && sameInsuredEvent covers &&
    multipleInsurers covers && exceedsInsuredValue covers valueFen

/-- 判据的定义式展开：重复保险 ⇔ 三项同一性、复数保险人、金额超值五项同时成立。 -/
theorem double_insurance_decomposes (covers : List Cover) (valueFen : Nat) :
    isDoubleInsurance covers valueFen = true ↔
      sameSubjectMatter covers = true ∧ sameInsurableInterest covers = true ∧
        sameInsuredEvent covers = true ∧ multipleInsurers covers = true ∧
          exceedsInsuredValue covers valueFen = true := by
  unfold isDoubleInsurance
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-- 重复保险必有保险金额总和超过保险价值。 -/
theorem double_requires_exceeds_value (covers : List Cover) (valueFen : Nat)
    (h : isDoubleInsurance covers valueFen = true) : valueFen < totalSumInsured covers := by
  have h' : exceedsInsuredValue covers valueFen = true :=
    (double_insurance_decomposes covers valueFen).mp h |>.2.2.2.2
  unfold exceedsInsuredValue at h'
  exact of_decide_eq_true h'

/-- 保险金额总和的递推展开。 -/
theorem total_cons (c : Cover) (cs : List Cover) :
    totalSumInsured (c :: cs) = c.sumInsuredFen + totalSumInsured cs := rfl

/-- 常数乘各项权重的和等于常数乘权重和。 -/
@[legal_auxiliary "分配守恒的算术引理：常数乘各项权重后的和等于常数乘权重和"]
theorem mul_sum_map (covers : List Cover) (f : Cover → Nat) (k : Nat) :
    (covers.map fun c => k * f c).sum = k * (covers.map f).sum := by
  induction covers with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.mul_add]

/-- 分摊分母：各保险人保险金额的总和。 -/
@[legal_model]
def statutoryDenominator (covers : List Cover) : Nat := totalSumInsured covers

/-- 分摊份额：以「分子／分母」保存精确分数，不做除法。 -/
@[legal_model]
def statutoryShares (covers : List Cover) (payableFen : Nat) : List (Nat × Nat) :=
  covers.map fun c => (c.insurer, payableFen * c.sumInsuredFen)

/-- 按比例分摊后各保险人应付之和恰等于应付总额乘以分母：Σᵢ(应付×保险金额ᵢ)=应付×Σᵢ保险金额ᵢ。 -/
theorem shares_conserve_payable (covers : List Cover) (payableFen : Nat) :
    ((statutoryShares covers payableFen).map Prod.snd).sum =
      payableFen * statutoryDenominator covers := by
  unfold statutoryShares statutoryDenominator totalSumInsured
  rw [List.map_map]
  exact mul_sum_map covers Cover.sumInsuredFen payableFen

/-! ## 一、条文覆盖与章数核算 -/

/-- 本模块覆盖的条文数：海商法第十三章前半共二十三条（第二百四十至二百六十二条）。 -/
@[legal_model]
def chapterArticleCount : Nat := 23

/-- 第十三章前半共二十三条。 -/
theorem chapter_article_count : chapterArticleCount = 23 := rfl

/-- 条号是否落在本模块覆盖的第二百四十至二百六十二条。 -/
@[legal_model]
def coveredArticle (n : Nat) : Bool := decide (240 ≤ n ∧ n ≤ 262)

/-- 边界：第二百四十条在覆盖内。 -/
theorem article_240_covered : coveredArticle 240 = true := by decide

/-- 边界：第二百六十二条在覆盖内。 -/
theorem article_262_covered : coveredArticle 262 = true := by decide

/-! ## 二、第二百四十条：海上保险合同与海上保险事故 -/

/-- 第二百四十条第二款：海上保险事故是保险人与被保险人约定的任何海上事故，包括与海上
    航行有关的发生于内河或者陆上的事故。`agreed` 为是否是双方约定的事故。 -/
@[legal_model]
def isMaritimeInsuranceAccident (agreed : Bool) (maritimeAccident : Bool)
    (inlandOrLandRelatedToNavigation : Bool) : Bool :=
  agreed && (maritimeAccident || inlandOrLandRelatedToNavigation)

/-- 内河、陆上事故只要与海上航行有关且经约定即属海上保险事故；未经约定的事故不属之。 -/
theorem maritime_insurance_accident_scope :
    isMaritimeInsuranceAccident true false true = true ∧
      isMaritimeInsuranceAccident true true false = true ∧
      isMaritimeInsuranceAccident false true true = false := by
  decide

/-! ## 三、第二百四十一条：合同内容八项 -/

/-- 第二百四十一条列举的八项合同内容。 -/
@[legal_auxiliary "第二百四十一条八项合同内容的枚举载体，本身不作出法律判断"]
inductive ContractContentItem where
  /-- 第一项：保险人名称。 -/
  | insurerName
  /-- 第二项：被保险人名称。 -/
  | insuredName
  /-- 第三项：保险标的。 -/
  | subjectMatter
  /-- 第四项：保险价值。 -/
  | insurableValue
  /-- 第五项：保险金额。 -/
  | insuredAmount
  /-- 第六项：保险责任和除外责任。 -/
  | coverageAndExclusions
  /-- 第七项：保险期间。 -/
  | insurancePeriod
  /-- 第八项：保险费。 -/
  | premium
  deriving DecidableEq, Repr

/-- 第二百四十一条的合同内容清单。 -/
@[legal_model]
def contractContentList : List ContractContentItem :=
  [.insurerName, .insuredName, .subjectMatter, .insurableValue, .insuredAmount,
   .coverageAndExclusions, .insurancePeriod, .premium]

/-- 合同内容清单恰为八项。 -/
theorem contract_content_list_has_eight : contractContentList.length = 8 := rfl

/-- 八项合同内容穷尽第二百四十一条的列举。 -/
theorem every_contract_content_listed (i : ContractContentItem) :
    i ∈ contractContentList := by
  cases i <;> decide

/-! ## 四、第二百四十二条：保险标的与再保险 -/

/-- 第二百四十二条第一款列举的七类可保标的。第三项船舶营运收入包括运费、租金、旅客票款。 -/
@[legal_auxiliary "第二百四十二条七类可保标的的枚举载体，本身不作出法律判断"]
inductive InsurableSubject where
  /-- 第一项：船舶。 -/
  | ship
  /-- 第二项：货物。 -/
  | cargo
  /-- 第三项：船舶营运收入，包括运费、租金、旅客票款。 -/
  | shipOperatingIncome
  /-- 第四项：货物预期利润。 -/
  | expectedCargoProfit
  /-- 第五项：船员工资和其他报酬。 -/
  | crewWagesAndRemuneration
  /-- 第六项：对第三人的责任。 -/
  | liabilityToThirdParty
  /-- 第七项：由于发生海上保险事故可能受到损失的其他财产和产生的责任、费用。 -/
  | otherPropertyLiabilityExpense
  deriving DecidableEq, Repr

/-- 第二百四十二条第一款的封闭列举：七类可保标的。 -/
@[legal_model]
def insurableSubjectList : List InsurableSubject :=
  [.ship, .cargo, .shipOperatingIncome, .expectedCargoProfit,
   .crewWagesAndRemuneration, .liabilityToThirdParty, .otherPropertyLiabilityExpense]

/-- 可保标的清单恰为七类。 -/
theorem insurable_subject_list_has_seven : insurableSubjectList.length = 7 := rfl

/-- 七类可保标的穷尽第二百四十二条第一款的列举。 -/
theorem every_insurable_subject_listed (s : InsurableSubject) :
    s ∈ insurableSubjectList := by
  cases s <;> decide

/-- 第二百四十二条第二款：保险人可以对前款保险标的的保险进行再保险；除合同另有约定外，
    原被保险人不得享有再保险的利益。`contractAgreesOtherwise` 表示合同另有约定。 -/
@[legal_model]
def originalInsuredReinsuranceBenefit (contractAgreesOtherwise : Bool) : Bool :=
  contractAgreesOtherwise

/-- 合同没有另行约定时，原被保险人不享有再保险的利益。 -/
theorem original_insured_no_reinsurance_benefit_by_default :
    originalInsuredReinsuranceBenefit false = false := rfl

/-! ## 五、第二百四十三条：保险价值的四套法定公式 -/

/-- 第二百四十三条第二款第一项船舶保险价值的构成：船壳、机器、设备的价值，以及船上燃料、
    物料、索具、给养、淡水的价值和保险费。 -/
@[legal_auxiliary "第二百四十三条船舶保险价值构成的台账结构"]
structure ShipValueComponents where
  hull : Nat
  machinery : Nat
  equipment : Nat
  fuel : Nat
  stores : Nat
  tackle : Nat
  provisions : Nat
  freshWater : Nat
  insurancePremium : Nat
  deriving DecidableEq, Repr

/-- 第二百四十三条第二款第二项货物保险价值的构成：起运地发票价格或者非贸易商品实际价值、
    运费与保险费。 -/
@[legal_auxiliary "第二百四十三条货物保险价值构成的台账结构"]
structure CargoValueComponents where
  invoiceOrActualValue : Nat
  freight : Nat
  insurancePremium : Nat
  deriving DecidableEq, Repr

/-- 第二百四十三条第二款第三项运费保险价值的构成：承运人应收运费总额与保险费。 -/
@[legal_auxiliary "第二百四十三条运费保险价值构成的台账结构"]
structure FreightValueComponents where
  freightReceivable : Nat
  insurancePremium : Nat
  deriving DecidableEq, Repr

/-- 第二百四十三条第二款第四项其他保险标的保险价值的构成：实际价值与保险费。 -/
@[legal_auxiliary "第二百四十三条其他保险标的保险价值构成的台账结构"]
structure OtherValueComponents where
  actualValue : Nat
  insurancePremium : Nat
  deriving DecidableEq, Repr

/-- 第二百四十三条第二款第一项：船舶的保险价值，是保险责任开始时船舶的价值，包括船壳、
    机器、设备的价值，以及船上燃料、物料、索具、给养、淡水的价值和保险费的总和。 -/
@[legal_model]
def shipInsurableValue (c : ShipValueComponents) : Nat :=
  c.hull + c.machinery + c.equipment + c.fuel + c.stores + c.tackle +
    c.provisions + c.freshWater + c.insurancePremium

/-- 第二百四十三条第二款第二项：货物的保险价值，是保险责任开始时货物在起运地的发票价格
    或者非贸易商品在起运地的实际价值以及运费和保险费的总和。 -/
@[legal_model]
def cargoInsurableValue (c : CargoValueComponents) : Nat :=
  c.invoiceOrActualValue + c.freight + c.insurancePremium

/-- 第二百四十三条第二款第三项：运费的保险价值，是保险责任开始时承运人应收运费总额和
    保险费的总和。 -/
@[legal_model]
def freightInsurableValue (c : FreightValueComponents) : Nat :=
  c.freightReceivable + c.insurancePremium

/-- 第二百四十三条第二款第四项：其他保险标的的保险价值，是保险责任开始时保险标的的实际
    价值和保险费的总和。 -/
@[legal_model]
def otherInsurableValue (c : OtherValueComponents) : Nat :=
  c.actualValue + c.insurancePremium

/-- 第二百四十三条第一款：保险价值由保险人与被保险人书面约定，发生损失时以约定的保险价值
    为赔偿计算标准；未约定时按第二款的法定公式计算。`compensationValueBasis` 记录有约定取
    约定值、无约定取法定值。 -/
@[legal_model]
def compensationValueBasis (agreedValue : Option Nat) (statutoryValue : Nat) : Nat :=
  agreedValue.getD statutoryValue

/-- 有约定时以约定价值为准，未约定时以法定公式计算的价值为准。 -/
theorem compensation_value_basis_agreed_or_statutory (v s : Nat) :
    compensationValueBasis (some v) s = v ∧ compensationValueBasis none s = s := by
  constructor <;> rfl

/-- **船舶与货物的保险价值公式逐项展开**：船舶为九个构成项之和，货物为发票价或者实际
    价值、运费与保险费之和。 -/
theorem ship_and_cargo_values_formula (s : ShipValueComponents) (c : CargoValueComponents) :
    shipInsurableValue s =
        s.hull + s.machinery + s.equipment + s.fuel + s.stores + s.tackle +
          s.provisions + s.freshWater + s.insurancePremium ∧
      cargoInsurableValue c = c.invoiceOrActualValue + c.freight + c.insurancePremium := by
  constructor <;> rfl

/-- **运费与其他保险标的的保险价值公式逐项展开**：运费为应收运费总额与保险费之和，
    其他标的为实际价值与保险费之和。 -/
theorem freight_and_other_values_formula (f : FreightValueComponents)
    (o : OtherValueComponents) :
    freightInsurableValue f = f.freightReceivable + f.insurancePremium ∧
      otherInsurableValue o = o.actualValue + o.insurancePremium := by
  constructor <;> rfl

/-! ## 六、第二百四十四条：保险金额不得超过保险价值 -/

/-- 第二百四十四条：保险金额由保险人与被保险人约定，保险金额不得超过保险价值。
    `effectiveInsuredAmount` 为受保险价值约束后的有效保险金额：不超过时为保险金额，
    超过时截断为保险价值。 -/
@[legal_model]
def effectiveInsuredAmount (insuredAmount insurableValue : Nat) : Nat :=
  min insuredAmount insurableValue

/-- 第二百四十四条「超过部分无效」的台账：超过保险价值的部分。 -/
@[legal_model]
def voidExcess (insuredAmount insurableValue : Nat) : Nat :=
  insuredAmount - effectiveInsuredAmount insuredAmount insurableValue

/-- 保险金额不超过保险价值时，有效保险金额就是保险金额。 -/
theorem effective_amount_equals_insured_when_within (insuredAmount insurableValue : Nat)
    (h : insuredAmount ≤ insurableValue) :
    effectiveInsuredAmount insuredAmount insurableValue = insuredAmount := by
  unfold effectiveInsuredAmount
  exact Nat.min_eq_left h

/-- 保险金额超过保险价值时，有效保险金额截断为保险价值。 -/
theorem effective_amount_equals_value_when_excess (insuredAmount insurableValue : Nat)
    (h : insurableValue < insuredAmount) :
    effectiveInsuredAmount insuredAmount insurableValue = insurableValue := by
  unfold effectiveInsuredAmount
  exact Nat.min_eq_right (Nat.le_of_lt h)

/-- **超额部分无效**：保险金额超过保险价值时，超过部分等于保险金额减保险价值且为正。 -/
theorem excess_part_void (insuredAmount insurableValue : Nat)
    (h : insurableValue < insuredAmount) :
    voidExcess insuredAmount insurableValue = insuredAmount - insurableValue ∧
      0 < voidExcess insuredAmount insurableValue := by
  unfold voidExcess
  rw [effective_amount_equals_value_when_excess insuredAmount insurableValue h]
  exact ⟨rfl, by omega⟩

/-- 保险金额不超过保险价值时不存在无效的超额部分。 -/
theorem excess_zero_when_within (insuredAmount insurableValue : Nat)
    (h : insuredAmount ≤ insurableValue) : voidExcess insuredAmount insurableValue = 0 := by
  unfold voidExcess
  rw [effective_amount_equals_insured_when_within insuredAmount insurableValue h]
  exact Nat.sub_self _

/-! ## 七、第二百四十五条：建造中的船舶保险 -/

/-- 第二百四十五条：建造中的船舶保险合同适用本章的有关规定（包括建造中用于建造船舶的
    材料、机械和设备）。 -/
@[legal_model]
def constructionInsuranceWithinChapter : Bool := true

/-- 建造中的船舶保险合同适用本章有关规定。 -/
theorem construction_insurance_applies_chapter :
    constructionInsuranceWithinChapter = true := rfl

/-! ## 八、第二百四十六条：合同的订立 -/

/-- 第二百四十六条：被保险人提出保险要求，经保险人同意承保，并就海上保险合同的条款达成
    协议后，合同成立。 -/
@[legal_model]
def contractFormed (application : Bool) (insurerAccepted : Bool) (termsAgreed : Bool) : Bool :=
  application && insurerAccepted && termsAgreed

/-- 合同成立以提出保险要求、保险人同意承保、条款达成协议三项同时具备为条件。 -/
theorem contract_formed_iff (application insurerAccepted termsAgreed : Bool) :
    contractFormed application insurerAccepted termsAgreed = true ↔
      application = true ∧ insurerAccepted = true ∧ termsAgreed = true := by
  cases application <;> cases insurerAccepted <;> cases termsAgreed <;> decide

/-- 第二百四十六条第一款后句：合同成立后保险人应当及时签发保险单或者其他保险单证。 -/
@[legal_model]
def policyIssuanceDuty (formed : Bool) : Bool := formed

/-- 合同成立即产生签发保险单或者其他保险单证的义务。 -/
theorem policy_issuance_follows_formation (formed : Bool) :
    policyIssuanceDuty formed = true ↔ formed = true := Iff.rfl

/-! ## 九、第二百四十七条：投保人（被保险人）的如实告知义务 -/

/-- 第二百四十七条第一款：合同订立前，被保险人应当将其知道的或者在通常业务中应当知道的、
    有关影响保险人据以确定保险费率或者确定是否同意承保的重要情况，如实告知保险人。
    第二款：保险人知道或者在通常业务中应当知道的情况，保险人没有询问的，被保险人无需告知。 -/
@[legal_model]
def disclosureDuty (beforeConclusion : Bool) (knowsOrOught : Bool) (material : Bool)
    (insurerKnowsAndDidNotAsk : Bool) : Bool :=
  beforeConclusion && knowsOrOught && material && !insurerKnowsAndDidNotAsk

/-- 告知义务的适用条件：限于合同订立前、被保险人知道或者应当知道、情况重要、且保险人
    并非已知而未询问。 -/
theorem disclosure_duty_scope (b k m q : Bool) :
    disclosureDuty b k m q = true ↔
      b = true ∧ k = true ∧ m = true ∧ q = false := by
  cases b <;> cases k <;> cases m <;> cases q <;> decide

/-- 保险人知道或者应当知道且未询问的，被保险人无需告知；合同订立后的告知不属于本条义务。 -/
theorem insurer_known_unasked_or_after_conclusion_no_duty (k m : Bool) :
    disclosureDuty true k m true = false ∧ disclosureDuty false k m false = false := by
  cases k <;> cases m <;> decide

/-! ## 十、第二百四十八条：违反告知义务的分层后果 -/

/-- 第二百四十八条两档主观状态：故意不告知与非故意不告知。 -/
@[legal_auxiliary "第二百四十八条告知义务违反的主观状态（故意与非故意）枚举载体"]
inductive DisclosureFault where
  /-- 因被保险人的故意未如实告知。 -/
  | intentional
  /-- 非因被保险人的故意未如实告知。 -/
  | nonIntentional
  deriving DecidableEq, Repr

/-- 第二百四十八条第二款：非故意未如实告知的，保险人有权解除合同或者要求相应增加保险
    费；故意未如实告知的没有增加保险费的选择，只有解除合同并不退还保险费。 -/
@[legal_model]
def insurerMayDemandAdditionalPremium : DisclosureFault → Bool
  | .intentional => false
  | .nonIntentional => true

/-- 第二百四十八条第一、二款的保险费退还规则：故意不告知一律不退；非故意不告知在保险
    责任开始前解除退全部，开始后解除退未到期保费，但航次保险合同可以不退。 -/
@[legal_model]
def premiumRefundableOnRescission (fault : DisclosureFault) (coverageStarted : Bool)
    (voyageInsurance : Bool) : Bool :=
  match fault with
  | .intentional => false
  | .nonIntentional => !coverageStarted || !voyageInsurance

/-- 第二百四十八条第一、二款：合同解除前发生保险事故造成损失的赔偿责任。故意不告知的，
    保险人不承担赔偿责任；非故意不告知的，保险人应当承担赔偿责任，但未告知或者错误告知
    的重要情况对海上保险事故的发生有影响的除外。 -/
@[legal_model]
def insurerLiableBeforeRescission (fault : DisclosureFault)
    (disclosureAffectedAccident : Bool) : Bool :=
  match fault with
  | .intentional => false
  | .nonIntentional => !disclosureAffectedAccident

/-- 第二百四十八条第三款：合同解除权自保险人知道或者应当知道有解除事由之日起超过三十日
    不行使而消灭。`rescissionRightAlive` 为解除权是否仍存在。 -/
@[legal_model]
def rescissionRightAlive (daysSinceInsurerKnew : Nat) : Bool :=
  decide (daysSinceInsurerKnew ≤ 30)

/-- 故意不告知的三层后果：不得要求增加保险费、不退还保险费、解除前损失不承担赔偿责任。 -/
theorem intentional_nondisclosure_consequences :
    insurerMayDemandAdditionalPremium .intentional = false ∧
      premiumRefundableOnRescission .intentional true false = false ∧
      insurerLiableBeforeRescission .intentional false = false := by
  decide

/-- 非故意不告知的，保险人可以要求相应增加保险费（也可以解除合同）。 -/
theorem negligent_nondisclosure_additional_premium :
    insurerMayDemandAdditionalPremium .nonIntentional = true := rfl

/-- 非故意不告知的退费分层：责任开始前解除退费；责任开始后退费，但航次保险合同可以不退。 -/
theorem premium_refund_rules_after_rescission :
    premiumRefundableOnRescission .nonIntentional false false = true ∧
      premiumRefundableOnRescission .nonIntentional true false = true ∧
      premiumRefundableOnRescission .nonIntentional true true = false := by
  decide

/-- 非故意不告知的赔偿责任分层：未告知情况对事故没有影响的应当赔偿，有影响的不负赔偿
    责任。 -/
theorem negligent_nondisclosure_liability :
    insurerLiableBeforeRescission .nonIntentional false = true ∧
      insurerLiableBeforeRescission .nonIntentional true = false := by
  decide

/-- 解除权的三十日除斥期间：第三十日仍可行使，第三十一日消灭。 -/
theorem rescission_right_extinguished_after_thirty_days :
    rescissionRightAlive 30 = true ∧ rescissionRightAlive 31 = false := by
  decide

/-! ## 十一、第二百四十九条：格式条款的提示与说明义务 -/

/-- 第二百四十九条第一款前句：采用保险人提供的格式条款，免除或者减轻保险人责任等与被保险人
    有重大利害关系的条款，保险人在订立合同时应当作出足以引起被保险人注意的提示。
    「免除或者减轻保险人责任」是「与被保险人有重大利害关系」的法定典型例示，而非穷尽列举：
    提示义务以重大利害关系为判据，非免责但与被保险人有重大利害关系的格式条款同样应当提示；
    免责、减轻责任条款本身即属重大利害条款，故只要具备其一即触发。`exemptsOrReducesInsurerLiability`
    记录前者，`majorInterest` 记录后者。 -/
@[legal_model]
def clausePromptDutyTriggered (exemptsOrReducesInsurerLiability : Bool)
    (majorInterest : Bool) : Bool :=
  exemptsOrReducesInsurerLiability || majorInterest

/-- 第二百四十九条第一款后句：说明义务与提示义务涵盖同一范围的条款，包括免责、减责条款。
    说明义务另以被保险人请求为要件；已作提示也不能免除依请求明确说明的义务。 -/
@[legal_model]
def clauseExplanationDutyTriggered (exemptsOrReducesInsurerLiability majorInterest
    explanationRequested : Bool) : Bool :=
  clausePromptDutyTriggered exemptsOrReducesInsurerLiability majorInterest && explanationRequested

/-- 提示义务的违反：应当提示而未作出足以引起注意的提示。 -/
@[legal_model]
def clausePromptDutyBreached (exemptsOrReducesInsurerLiability majorInterest prompted : Bool) : Bool :=
  clausePromptDutyTriggered exemptsOrReducesInsurerLiability majorInterest && !prompted

/-- 说明义务的违反：被保险人对重大利害条款要求说明而未明确说明。 -/
@[legal_model]
def clauseExplanationDutyBreached (exemptsOrReducesInsurerLiability majorInterest
    explanationRequested explained : Bool) : Bool :=
  clauseExplanationDutyTriggered exemptsOrReducesInsurerLiability majorInterest
    explanationRequested && !explained

/-- 保险人是否违反前款（提示或者说明）义务：提示义务违反与说明义务违反的析取。 -/
@[legal_model]
def clauseDisclosureBreached (exemptsOrReducesInsurerLiability majorInterest prompted
    explanationRequested explained : Bool) : Bool :=
  clausePromptDutyBreached exemptsOrReducesInsurerLiability majorInterest prompted ||
    clauseExplanationDutyBreached exemptsOrReducesInsurerLiability majorInterest
      explanationRequested explained

/-- 第二百四十九条第二款：保险人未依照前款规定履行提示或者说明义务，致使被保险人没有注意或者
    理解与其有重大利害关系的条款的，被保险人可以主张该条款不成为合同内容，但是被保险人知道
    或者应当知道该条款内容的除外。本函数判断的是「被保险人可否主张该条款不成为合同内容」的
    主张资格，不直接断言条款最终不成为合同内容（最终效果取决于被保险人是否行使主张权以及
    裁判认定）。`failedToNoticeOrUnderstand` 以布尔项承载未履行义务与未注意、未理解之间的
    因果结果；仅有义务违反而并未致未注意、未理解的，不满足本款要件。 -/
@[legal_model]
def insuredMayAssertClauseNotPart (exemptsOrReducesInsurerLiability majorInterest prompted
    explanationRequested explained failedToNoticeOrUnderstand insuredKnewOrOught : Bool) : Bool :=
  clausePromptDutyTriggered exemptsOrReducesInsurerLiability majorInterest &&
    clauseDisclosureBreached exemptsOrReducesInsurerLiability majorInterest prompted
      explanationRequested explained &&
    failedToNoticeOrUnderstand && !insuredKnewOrOught

/-- 提示义务触发的全体对照：免责或者减责、非免责但与被保险人有重大利害关系均触发；
    两者皆无的普通条款不触发。 -/
theorem standard_clause_prompt_duty_trigger :
    clausePromptDutyTriggered false true = true ∧
      clausePromptDutyTriggered true false = true ∧
      clausePromptDutyTriggered true true = true ∧
      clausePromptDutyTriggered false false = false := by
  decide

/-- 提示义务触发的全称刻画：恰在格式条款免除或者减轻保险人责任，或者与被保险人有重大利害
    关系时为真。 -/
theorem standard_clause_prompt_duty_iff
    (exemptsOrReducesInsurerLiability majorInterest : Bool) :
    clausePromptDutyTriggered exemptsOrReducesInsurerLiability majorInterest = true ↔
      exemptsOrReducesInsurerLiability = true ∨ majorInterest = true := by
  cases exemptsOrReducesInsurerLiability <;> cases majorInterest <;> decide

/-- 免责、减责及其他重大利害条款经请求均须说明；未请求时不触发，普通条款经请求也不触发。 -/
theorem standard_clause_explanation_duty_cases :
    clauseExplanationDutyTriggered true false true = true ∧
      clauseExplanationDutyTriggered true true true = true ∧
      clauseExplanationDutyTriggered false true true = true ∧
      clauseExplanationDutyTriggered true false false = false ∧
      clauseExplanationDutyTriggered false true false = false ∧
      clauseExplanationDutyTriggered false false true = false := by
  decide

/-- 说明义务恰在条款属于提示范围且被保险人要求说明时触发。 -/
theorem standard_clause_explanation_duty_iff
    (exemptsOrReducesInsurerLiability majorInterest explanationRequested : Bool) :
    clauseExplanationDutyTriggered exemptsOrReducesInsurerLiability majorInterest
        explanationRequested = true ↔
      (exemptsOrReducesInsurerLiability = true ∨ majorInterest = true) ∧
        explanationRequested = true := by
  simp [clauseExplanationDutyTriggered, standard_clause_prompt_duty_iff]

/-- 未提示非免责但重大的格式条款、致被保险人没有注意且被保险人不知情：被保险人有主张
    该条款不成为合同内容的主体资格。 -/
theorem non_exemption_major_clause_breach_supports_claim :
    insuredMayAssertClauseNotPart false true false false false true false = true := by
  decide

/-- 普通条款且无重大利害关系：即使未提示、请求说明未说明且被保险人未注意，也不触发提示
    或者说明义务，被保险人无本条主张资格。 -/
theorem ordinary_clause_without_major_interest_no_claim :
    insuredMayAssertClauseNotPart false false false true false true false = false := by
  decide

/-- 已提示的免责、减责条款，即使未另标重大利害，依请求未说明致未理解且不知情时仍可主张。 -/
theorem requested_explanation_not_given_supports_claim :
    insuredMayAssertClauseNotPart true true true true false true false = true ∧
      insuredMayAssertClauseNotPart true false true true false true false = true := by
  decide

/-- 已提示时，范围内条款的主张资格取决于请求、未明确说明、因果结果和知情例外四项。 -/
theorem prompted_clause_claim_iff
    (exemptsOrReducesInsurerLiability majorInterest explanationRequested explained
      failedToNoticeOrUnderstand insuredKnewOrOught : Bool) :
    insuredMayAssertClauseNotPart exemptsOrReducesInsurerLiability majorInterest true
        explanationRequested explained failedToNoticeOrUnderstand insuredKnewOrOught = true ↔
      (exemptsOrReducesInsurerLiability = true ∨ majorInterest = true) ∧
        explanationRequested = true ∧ explained = false ∧
        failedToNoticeOrUnderstand = true ∧ insuredKnewOrOught = false := by
  simp [insuredMayAssertClauseNotPart, clauseDisclosureBreached, clausePromptDutyBreached,
    clauseExplanationDutyBreached, standard_clause_explanation_duty_iff,
    standard_clause_prompt_duty_iff, and_assoc]

/-- 知道或者应当知道条款内容的例外：即使违反提示或者说明义务致未注意、未理解，被保险人
    知道或者应当知道该条款内容的，不得主张该条款不成为合同内容。 -/
theorem knowing_insured_cannot_assert_clause_not_part
    (exemptsOrReducesInsurerLiability majorInterest prompted explanationRequested explained
      failedToNoticeOrUnderstand : Bool) :
    insuredMayAssertClauseNotPart exemptsOrReducesInsurerLiability majorInterest prompted
      explanationRequested explained failedToNoticeOrUnderstand true = false := by
  unfold insuredMayAssertClauseNotPart
  simp

/-- 知道或者应当知道例外的具体对照：非免责但重大的条款未提示、致未注意，但被保险人知道
    或者应当知道该条款内容的，不得主张。 -/
theorem knowing_insured_exception :
    insuredMayAssertClauseNotPart false true false false false true true = false := by
  decide

/-- 无义务违反（已依法提示、应说明时已明确说明）的，被保险人不具备主张资格。 -/
theorem compliant_disclosure_no_claim :
    insuredMayAssertClauseNotPart true true true false false false false = false ∧
      insuredMayAssertClauseNotPart true true true true true false false = false := by
  decide

/-- 全称刻画：被保险人具备主张资格，当且仅当条款触发提示义务、保险人违反提示或者说明义务、
    未履行义务致被保险人没有注意或者理解该条款，且被保险人并非知道或者应当知道。 -/
theorem insured_may_assert_clause_not_part_iff
    (exemptsOrReducesInsurerLiability majorInterest prompted explanationRequested explained
      failedToNoticeOrUnderstand insuredKnewOrOught : Bool) :
    insuredMayAssertClauseNotPart exemptsOrReducesInsurerLiability majorInterest prompted
        explanationRequested explained failedToNoticeOrUnderstand insuredKnewOrOught = true ↔
      (clausePromptDutyTriggered exemptsOrReducesInsurerLiability majorInterest = true ∧
        clauseDisclosureBreached exemptsOrReducesInsurerLiability majorInterest prompted
          explanationRequested explained = true ∧
        failedToNoticeOrUnderstand = true ∧ insuredKnewOrOught = false) := by
  simp [insuredMayAssertClauseNotPart, and_assoc]

/-! ## 十二、第二百五十条：订约时保险标的已经损失或者不可能损失 -/

/-- 第二百五十条第一句：订立合同时，被保险人已经知道或者应当知道保险标的已经因发生
    海上保险事故而遭受损失的，保险人不承担赔偿责任。 -/
@[legal_model]
def insurerLiableWhenSubjectAlreadyLost (insuredKnewOrOught : Bool)
    (lossAtConclusion : Bool) : Bool :=
  !(insuredKnewOrOught && lossAtConclusion)

/-- 第二百五十条第一句但书：前句情形下保险人仍有权收取保险费。 -/
@[legal_model]
def insurerMayKeepPremiumOnKnownLoss : Bool := true

/-- 第二百五十条第二句：保险人已经知道或者应当知道保险标的已经不可能因发生海上保险事故
    而遭受损失的，被保险人有权收回已经支付的保险费。 -/
@[legal_model]
def insurerKnewSubjectImpossibleToLose (insurerKnewOrOught : Bool)
    (impossibleToLose : Bool) : Bool :=
  insurerKnewOrOught && impossibleToLose

/-- 被保险人订约时已知标的已损失，保险人不负赔偿责任但有权收取保险费；保险人订约时已知
    标的已不可能损失，被保险人有权收回保险费。 -/
theorem known_loss_at_conclusion_and_impossible_loss :
    insurerLiableWhenSubjectAlreadyLost true true = false ∧
      insurerMayKeepPremiumOnKnownLoss = true ∧
      insurerKnewSubjectImpossibleToLose true true = true := by
  decide

/-! ## 十三、第二百五十一条：重复保险（与《保险法》第五十六条共用分摊结构） -/

/-- 第二百五十一条第三款：本条所称保险价值，以各保险合同中最高的保险价值为准。
    `highestInsurableValue` 取一组合同保险价值的最大值。 -/
@[legal_model]
def highestInsurableValue (values : List Nat) : Nat :=
  values.foldr Nat.max 0

/-- 全体合同中的任一保险价值都不超过被取用的最高保险价值。 -/
theorem highest_insurable_value_dominates (values : List Nat) {v : Nat}
    (h : v ∈ values) : v ≤ highestInsurableValue values := by
  induction values with
  | nil => cases h
  | cons x xs ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · unfold highestInsurableValue
        exact Nat.le_max_left _ _
      · unfold highestInsurableValue
        exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- 第二百五十一条：被保险人对同一保险标的、同一保险利益就同一海上保险事故向两个以上
    保险人重复订立合同，致使保险金额总和超过保险价值的，适用本条。构成要件沿用与《保险法》
    第五十六条相同的 `isDoubleInsurance` 判据，保险价值取最高者。 -/
@[legal_model]
def maritimeDoubleInsurance (covers : List Cover) (values : List Nat) : Bool :=
  isDoubleInsurance covers (highestInsurableValue values)

/-- 海上重复保险的构成：以各合同中最高的保险价值为准，保险金额总和仍须超过该最高价值。 -/
theorem maritime_double_requires_sum_exceeds_highest_value (covers : List Cover)
    (values : List Nat) (h : maritimeDoubleInsurance covers values = true) :
    highestInsurableValue values < totalSumInsured covers := by
  unfold maritimeDoubleInsurance at h
  exact double_requires_exceeds_value covers (highestInsurableValue values) h

/-- 第二百五十一条第一款：被保险人获得的赔偿金额总和不得超过保险标的的受损价值。 -/
@[legal_model]
def maritimeAggregateIndemnity (damagedValue assessed : Nat) : Nat :=
  min assessed damagedValue

/-- 重复保险合同下赔偿总和以受损价值为上限。 -/
theorem maritime_double_aggregate_capped (damagedValue assessed : Nat) :
    maritimeAggregateIndemnity damagedValue assessed ≤ damagedValue := by
  unfold maritimeAggregateIndemnity
  exact Nat.min_le_right _ _

/-- 第二百五十一条第二款：各保险人按照其承保的保险金额同保险金额总和的比例承担赔偿
    责任。直接沿用与《保险法》第五十六条相同的比例分摊守恒。 -/
theorem maritime_double_shares_conserve (covers : List Cover) (payable : Nat) :
    ((statutoryShares covers payable).map Prod.snd).sum = payable * statutoryDenominator covers :=
  shares_conserve_payable covers payable

/-- 第二百五十一条第二款后句：任何一个保险人支付的赔偿金额超过其应当承担的比例份额的，
    有权向未按照其应当承担的赔偿责任支付赔偿金额的保险人追偿。 -/
@[legal_model]
def excessPaidOverShare (paid share : Nat) : Nat := paid - share

/-- 实际支付超过应分担份额的保险人，其追偿额为正。 -/
theorem excess_paid_insurer_recovers_from_others (paid share : Nat) (h : share < paid) :
    0 < excessPaidOverShare paid share := by
  unfold excessPaidOverShare
  omega

/-- 第二百五十一条第三款：受损价值按照各保险合同中最高的保险价值为标准计算所得。 -/
@[legal_model]
def maritimeDoubleCompensationValue (contractValues : List Nat) : Nat :=
  highestInsurableValue contractValues

/-- 第三款最高保险价值标准的数值校验：合同保险价值 300、500、400 中取 500。 -/
theorem maritime_double_uses_highest_contract_value :
    maritimeDoubleCompensationValue [300, 500, 400] = 500 := by decide

/-! ## 十四、第二百五十二条：保险责任开始前的解除 -/

/-- 第二百五十二条：保险责任开始前，被保险人可以要求解除合同，但是应当向保险人支付
    手续费，保险人应当退还保险费。 -/
@[legal_model]
def beforeCoverageRescissionRefund : Bool := true

/-- 第二百五十二条的手续费请求权。 -/
@[legal_model]
def beforeCoverageHandlingFee : Bool := true

/-- 保险责任开始前被保险人解除合同：保险人退还保险费，并有权收取手续费。 -/
theorem insured_may_rescind_before_coverage :
    beforeCoverageRescissionRefund = true ∧ beforeCoverageHandlingFee = true := by
  decide

/-! ## 十五、第二百五十三条：保险责任开始后的解除 -/

/-- 第二百五十三条第一款：除法律另有规定或者合同另有约定外，保险责任开始后，被保险人
    和保险人均不得解除合同。`afterCoverageRescissionPermitted` 记录法定或者约定解除的
    容许情形。 -/
@[legal_model]
def afterCoverageRescissionPermitted (lawAllows : Bool) (contractAllows : Bool) : Bool :=
  lawAllows || contractAllows

/-- 保险责任开始后，无法定或者约定情形的不得解除；法律另有规定或者合同另有约定时可以
    解除。 -/
theorem after_coverage_rescission_rules :
    afterCoverageRescissionPermitted false false = false ∧
      afterCoverageRescissionPermitted true false = true ∧
      afterCoverageRescissionPermitted false true = true := by
  decide

/-- 第二百五十三条第二款的保费计算单位：以日费率乘期间天数。 -/
@[legal_model]
def premiumForPeriod (rate fromDay toDay : Nat) : Nat := rate * (toDay - fromDay)

/-- **解除后的保险费切分守恒**：保险责任开始日至解除日的保费与解除日至保险期间届满日
    的保费之和，等于保险责任开始日至保险期间届满日的全部保费；被保险人解除时保险人收取
    前者、退还后者，保险人解除时退还后者。 -/
theorem rescission_premium_conserves (rate start rescission expiry : Nat)
    (h1 : start ≤ rescission) (h2 : rescission ≤ expiry) :
    premiumForPeriod rate start rescission + premiumForPeriod rate rescission expiry =
      premiumForPeriod rate start expiry := by
  unfold premiumForPeriod
  rw [← Nat.mul_add]
  congr 1
  omega

/-! ## 十六、第二百五十四条：货运与航次保险不得解除 -/

/-- 第二百五十四条：海上货物运输和船舶的航次保险，保险责任开始后，被保险人不得要求
    解除合同。 -/
@[legal_model]
def cargoAndVoyageInsuranceNoRescissionAfterStart : Bool := true

/-- 海上货物运输保险与船舶航次保险在保险责任开始后不得由被保险人要求解除。 -/
theorem cargo_voyage_insurance_no_rescission_after_start :
    cargoAndVoyageInsuranceNoRescissionAfterStart = true := rfl

/-! ## 十七、第二百五十五条：海上货物运输保险合同的转让 -/

/-- 第二百五十五条：海上货物运输保险合同可以由被保险人背书或者以其他方式转让，合同的
    权利义务随之转移。 -/
@[legal_model]
def cargoInsuranceTransferEffect (endorsedOrOtherwise : Bool) : Bool := endorsedOrOtherwise

/-- 第二百五十五条后句：合同转让时尚未支付保险费的，被保险人和合同受让人承担连带支付
    责任。 -/
@[legal_model]
def unpaidPremiumJointLiability (insured : Bool) (transferee : Bool) : Bool :=
  insured && transferee

/-- 货运保险单经背书或者其他方式转让的，权利义务随之转移；未付保险费时被保险人与受让人
    连带承担支付责任。 -/
theorem cargo_insurance_transfer_effects :
    cargoInsuranceTransferEffect true = true ∧
      unpaidPremiumJointLiability true true = true ∧
      unpaidPremiumJointLiability true false = false := by decide

/-! ## 十八、第二百五十六条：因船舶转让而转让船舶保险合同 -/

/-- 第二百五十六条第一款：因船舶转让而转让船舶保险合同的，应当取得保险人同意。 -/
@[legal_model]
def shipInsuranceTransferRequiresConsent (insurerConsent : Bool) : Bool := insurerConsent

/-- 第二百五十六条第一款后句：未经保险人同意的，船舶保险合同从船舶转让时起解除；船舶
    转让发生在航次之中的，船舶保险合同至航次终了时解除。 -/
@[legal_model]
def shipInsuranceRescissionTime (inVoyage : Bool) (transferTime voyageEnd : Nat) : Nat :=
  if inVoyage then voyageEnd else transferTime

/-- 船舶保险合同转让以保险人同意为条件；未经同意时，非航次中自转让时解除，航次中至
    航次终了时解除。 -/
theorem ship_insurance_transfer_consent_and_timing :
    shipInsuranceTransferRequiresConsent false = false ∧
      shipInsuranceTransferRequiresConsent true = true ∧
      shipInsuranceRescissionTime true 10 20 = 20 ∧
      shipInsuranceRescissionTime false 10 20 = 10 := by decide

/-- 第二百五十六条第二款：合同解除后，保险人应当将自合同解除之日起至保险期间届满之日止
    的保险费退还被保险人。 -/
theorem ship_transfer_rescission_premium_refund (rate rescission expiry : Nat) :
    premiumForPeriod rate rescission expiry = rate * (expiry - rescission) := rfl

/-! ## 十九、第二百五十七条：预约保险合同 -/

/-- 第二百五十七条：预约保险合同是保险人按照约定对于被保险人将来一定期间内分批运输的
    货物承担保险责任，由被保险人支付保险费的合同；应当采用书面形式订立。 -/
@[legal_model]
def openCoverWrittenFormRequired : Bool := true

/-- 预约保险合同应当采用书面形式订立。 -/
theorem open_cover_written_form_required : openCoverWrittenFormRequired = true := rfl

/-! ## 二十、第二百五十八条：预约保险合同的分批保险单证 -/

/-- 第二百五十八条：应被保险人要求，保险人应当对按照预约保险合同分批运输的货物分别签发
    保险单证；分别签发的保险单证内容与预约保险合同内容不一致的，以分别签发的保险单证为准。 -/
@[legal_model]
def separatePolicyControlsOnInconsistency (inconsistent : Bool) : Bool := inconsistent

/-- 分批保险单证与预约保险合同内容不一致的，以分别签发的保险单证为准。 -/
theorem separate_policy_controls_on_inconsistency :
    separatePolicyControlsOnInconsistency true = true ∧
      separatePolicyControlsOnInconsistency false = false := by decide

/-! ## 二十一、第二百五十九条：预约保险的如实申报 -/

/-- 第二百五十九条第二款：因被保险人故意，未申报或者错误申报运输货物的，对于该次货物
    运输发生海上保险事故造成的损失，保险人不承担赔偿责任。 -/
@[legal_model]
def openCoverUndeclaredShipmentLiability (intentional : Bool) : Bool := !intentional

/-- 第二百五十九条第二款但书：故意未申报或者错误申报的，保险人仍有权收取保险费。 -/
@[legal_model]
def openCoverPremiumKeptOnIntentionalNonDeclaration : Bool := true

/-- 第二百五十九条第三款：非因被保险人故意，未申报或者错误申报的，被保险人有权补报或者
    更正，补报或者更正不影响其要求保险赔偿的权利。 -/
@[legal_model]
def openCoverSupplementAllowed (intentional : Bool) : Bool := !intentional

/-- 第二百五十九条第三款但书：非故意未申报或者错误申报的，保险人有权依据第二百四十三条
    第二款规定的保险价值为赔偿计算标准。 -/
@[legal_model]
def openCoverUsesStatutoryValueOnNegligentMisdeclaration (intentional : Bool) : Bool :=
  !intentional

/-- 第二百五十九条第四款：本条仅在预约保险合同没有约定或者没有不同约定时适用。 -/
@[legal_model]
def openCoverDefaultRuleApplies (contractHasDifferentRule : Bool) : Bool :=
  !contractHasDifferentRule

/-- 故意未申报或者错误申报的，该次运输发生的损失不承担赔偿责任，但仍有权收取保险费。 -/
theorem open_cover_intentional_nondisclosure :
    openCoverUndeclaredShipmentLiability true = false ∧
      openCoverPremiumKeptOnIntentionalNonDeclaration = true := by decide

/-- 非故意未申报或者错误申报的，可以补报或者更正，保险人以第二百四十三条第二款保险价值
    为赔偿计算标准；本条在合同没有不同约定时适用。 -/
theorem open_cover_negligent_correction_and_default_rule :
    openCoverUndeclaredShipmentLiability false = true ∧
      openCoverSupplementAllowed false = true ∧
      openCoverUsesStatutoryValueOnNegligentMisdeclaration false = true ∧
      openCoverDefaultRuleApplies false = true ∧
      openCoverDefaultRuleApplies true = false := by decide

/-! ## 二十二、第二百六十条：保险费支付与保险单证签发 -/

/-- 第二百六十条：除合同另有约定外，被保险人应当在合同订立后立即支付保险费；被保险人
    支付保险费前，保险人可以拒绝签发保险单证。 -/
@[legal_model]
def immediatePremiumPayment (otherwiseAgreed : Bool) : Bool := !otherwiseAgreed

/-- 第二百六十条后句：支付保险费前保险人可以拒绝签发保险单证。 -/
@[legal_model]
def mayRefusePolicyBeforePremium (premiumPaid : Bool) : Bool := !premiumPaid

/-- 合同订立后立即支付保险费为原则（合同另有约定的除外）；保险费支付前保险人可以拒绝
    签发保险单证。 -/
theorem premium_payment_and_policy_issuance_rules :
    immediatePremiumPayment false = true ∧
      immediatePremiumPayment true = false ∧
      mayRefusePolicyBeforePremium false = true ∧
      mayRefusePolicyBeforePremium true = false := by decide

/-! ## 二十三、第二百六十一条：保证条款违反的时间切分 -/

/-- 第二百六十一条违反保证条款的时间轴：违反保证之前、违反保证之后至解除通知到达前、
    解除通知到达之后。 -/
@[legal_auxiliary "第二百六十一条保证条款违反的时间切分载体，本身不作出法律判断"]
inductive WarrantyStage where
  /-- 违反保证条款之前发生的损失。 -/
  | beforeBreach
  /-- 违反保证条款之时至解除合同通知到达前发生的损失。 -/
  | afterBreachBeforeNotice
  /-- 解除合同通知到达之后。 -/
  | afterRescissionNotice
  deriving DecidableEq, Repr

/-- 第二百六十一条的保证条款违反责任切分：违反保证前发生的损失保险人应当承担赔偿责任；
    违反保证后至解除通知到达前发生的损失保险人不承担保险责任，但被保险人证明违反保证
    对事故没有影响、或者事故发生在纠正违反行为之后的除外；解除通知到达后合同解除，
    保险人不再承担保险责任。`noInfluence` 与 `curedBeforeAccident` 为两项但书。 -/
@[legal_model]
def insurerLiableForWarrantyBreach (stage : WarrantyStage) (noInfluence : Bool)
    (curedBeforeAccident : Bool) : Bool :=
  match stage with
  | .beforeBreach => true
  | .afterBreachBeforeNotice => noInfluence || curedBeforeAccident
  | .afterRescissionNotice => false

/-- 保证条款违反责任的时间切分：违反前负责；违反后至通知前原则不负责，但无影响或者已
    纠正的除外；通知到达后不负责。 -/
theorem warranty_breach_time_split :
    insurerLiableForWarrantyBreach .beforeBreach false false = true ∧
      insurerLiableForWarrantyBreach .afterBreachBeforeNotice true false = true ∧
      insurerLiableForWarrantyBreach .afterBreachBeforeNotice false true = true ∧
      insurerLiableForWarrantyBreach .afterBreachBeforeNotice false false = false ∧
      insurerLiableForWarrantyBreach .afterRescissionNotice true true = false := by
  decide

/-- 第二百六十一条第一款：保险人解除合同的，应当书面通知被保险人，合同自通知到达
    被保险人时解除。 -/
@[legal_model]
def warrantyRescissionEffective (writtenNoticeDelivered : Bool) : Bool :=
  writtenNoticeDelivered

/-- 保证条款违反的解除以书面通知到达被保险人为生效要件。 -/
theorem warranty_rescission_requires_written_notice_delivery :
    warrantyRescissionEffective true = true ∧ warrantyRescissionEffective false = false := by
  decide

/-- 第二百六十一条第一款前句：被保险人违反合同约定的保证条款的，保险人有权解除合同或者
    要求修改承保条件、增加保险费。 -/
@[legal_model]
def warrantyBreachRemedyAvailable (rescind modifyTermsOrIncreasePremium : Bool) : Bool :=
  rescind || modifyTermsOrIncreasePremium

/-- 违反保证条款时保险人可以选择解除合同或者要求修改承保条件、增加保险费。 -/
theorem warranty_breach_remedies :
    warrantyBreachRemedyAvailable true false = true ∧
      warrantyBreachRemedyAvailable false true = true := by decide

/-! ## 二十四、第二百六十二条：通知与防止或者减少损失 -/

/-- 第二百六十二条第一款：发生海上保险事故，被保险人应当立即通知保险人，并采取必要的
    合理措施，防止或者减少损失；收到保险人有关合理措施的特别通知的，应当按照通知的
    要求处理。 -/
@[legal_model]
def immediateNoticeAndMitigationDuty (discovered : Bool) : Bool := discovered

/-- 第二百六十二条第一款后句：被保险人收到保险人发出的关于采取防止或者减少损失的合理
    措施的特别通知的，应当按照保险人通知的要求处理。 -/
@[legal_model]
def followInsurerSpecialNotice (received : Bool) : Bool := received

/-- 第二百六十二条第二款：对于被保险人违反前款规定所造成的扩大的损失，保险人不承担
    赔偿责任。 -/
@[legal_model]
def insurerLiableForExpandedLoss (breachOfMitigationDuty : Bool) : Bool :=
  !breachOfMitigationDuty

/-- 保险事故发生后被保险人负有立即通知与采取措施防止或者减少损失的义务，并应当遵照
    保险人的特别通知处理。 -/
theorem accident_notice_and_mitigation_duties :
    immediateNoticeAndMitigationDuty true = true ∧
      followInsurerSpecialNotice true = true := by
  decide

/-- 被保险人违反通知与减损义务所造成的扩大损失，保险人不承担赔偿责任。 -/
theorem expanded_loss_not_covered :
    insurerLiableForExpandedLoss true = false ∧
      insurerLiableForExpandedLoss false = true := by
  decide

/-! ## 二十五、法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第二百四十三条原文与版本定位（主法源：保险价值的约定与四套法定公式）。引文逐字取自
    `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 243, "0"⟩
  quotation := "保险标的的保险价值由保险人与被保险人书面约定；保险标的发生损失时，以约定的保险价值为赔偿计算标准。\n保险人与被保险人未约定保险价值的，保险价值按照下列规定计算：\n（一）船舶的保险价值，是保险责任开始时船舶的价值，包括船壳、机器、设备的价值，以及船上燃料、物料、索具、给养、淡水的价值和保险费的总和；\n（二）货物的保险价值，是保险责任开始时货物在起运地的发票价格或者非贸易商品在起运地的实际价值以及运费和保险费的总和；\n（三）运费的保险价值，是保险责任开始时承运人应收运费总额和保险费的总和；\n（四）其他保险标的的保险价值，是保险责任开始时保险标的的实际价值和保险费的总和。"

/-- 第二百四十条原文：海上保险合同与海上保险事故的定义。 -/
@[legal_source] def statuteText240 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 240, "0"⟩
  quotation := "海上保险合同，是指保险人按照约定，对被保险人遭受海上保险事故造成保险标的的损失和产生的责任负责赔偿，而由被保险人支付保险费的合同。\n海上保险事故，是指保险人与被保险人约定的任何海上事故，包括与海上航行有关的发生于内河或者陆上的事故。"

/-- 第二百四十一条原文：海上保险合同的内容。 -/
@[legal_source] def statuteText241 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 241, "0"⟩
  quotation := "海上保险合同的内容，主要包括下列各项：\n（一）保险人名称；\n（二）被保险人名称；\n（三）保险标的；\n（四）保险价值；\n（五）保险金额；\n（六）保险责任和除外责任；\n（七）保险期间；\n（八）保险费。"

/-- 第二百四十二条原文：保险标的与再保险。 -/
@[legal_source] def statuteText242 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 242, "0"⟩
  quotation := "下列各项可以作为保险标的：\n（一）船舶；\n（二）货物；\n（三）船舶营运收入，包括运费、租金、旅客票款；\n（四）货物预期利润；\n（五）船员工资和其他报酬；\n（六）对第三人的责任；\n（七）由于发生海上保险事故可能受到损失的其他财产和产生的责任、费用。\n保险人可以将对前款保险标的的保险进行再保险。除合同另有约定外，原被保险人不得享有再保险的利益。"

/-- 第二百四十四条原文：保险金额不得超过保险价值。 -/
@[legal_source] def statuteText244 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 244, "0"⟩
  quotation := "保险金额由保险人与被保险人约定。保险金额不得超过保险价值；超过保险价值的，超过部分无效。"

/-- 第二百四十五条原文：建造中的船舶保险合同。 -/
@[legal_source] def statuteText245 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 245, "0"⟩
  quotation := "建造中的船舶保险合同适用本章有关规定。\n建造中的船舶保险合同，是指保险人按照约定，对被保险人在船厂建造、试航和交船过程中的船舶遭受海上保险事故造成的损失和产生的责任负责赔偿，而由被保险人支付保险费的合同。\n建造中的船舶包括符合船舶建造合同约定，用于建造船舶的材料、机械和设备等。"

/-- 第二百四十六条原文：合同的订立与保险单证。 -/
@[legal_source] def statuteText246 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 246, "0"⟩
  quotation := "被保险人提出保险要求，经保险人同意承保，并就海上保险合同的条款达成协议后，合同成立。保险人应当及时向被保险人签发保险单或者其他保险单证，并在保险单或者其他保险单证中载明当事人双方约定的合同内容。"

/-- 第二百四十七条原文：如实告知义务。 -/
@[legal_source] def statuteText247 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 247, "0"⟩
  quotation := "合同订立前，被保险人应当将其知道的或者在通常业务中应当知道的有关影响保险人据以确定保险费率或者确定是否同意承保的重要情况，如实告知保险人。\n保险人知道或者在通常业务中应当知道的相关情况，保险人没有询问的，被保险人无需告知。"

/-- 第二百四十八条原文：违反告知义务的分层后果。 -/
@[legal_source] def statuteText248 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 248, "0"⟩
  quotation := "因被保险人的故意，未将本法第二百四十七条第一款规定的重要情况如实告知保险人的，保险人有权解除合同，并不退还保险费。合同解除前发生海上保险事故造成损失的，保险人不承担赔偿责任。\n非因被保险人的故意，未将本法第二百四十七条第一款规定的重要情况如实告知保险人的，保险人有权解除合同或者要求相应增加保险费。保险人在保险责任开始前解除合同的，应当退还全部保险费，但是有权收取手续费。保险人在保险责任开始后解除合同的，应当将自合同解除之日起至保险期间届满之日止的保险费退还被保险人，但是解除航次保险合同的，保险人可以不退还保险费。对于合同解除前发生海上保险事故造成的损失，保险人应当承担赔偿责任，但是未告知或者错误告知的重要情况对海上保险事故的发生有影响的除外。\n本条规定的合同解除权，自保险人知道或者应当知道有解除事由之日起超过三十日不行使而消灭。"

/-- 第二百四十九条原文：格式条款的提示与说明义务。 -/
@[legal_source] def statuteText249 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 249, "0"⟩
  quotation := "海上保险合同采用保险人提供的格式条款的，对于保险合同中免除或者减轻保险人责任等与被保险人有重大利害关系的条款，保险人在订立合同时应当作出足以引起被保险人注意的提示。被保险人要求说明的，保险人对该条款应当予以明确说明。\n保险人未依照前款规定履行提示或者说明义务，致使被保险人没有注意或者理解与其有重大利害关系的条款的，被保险人可以主张该条款不成为合同的内容，但是被保险人知道或者应当知道该条款内容的除外。"

/-- 第二百五十条原文：订约时保险标的已经损失或者不可能损失。 -/
@[legal_source] def statuteText250 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 250, "0"⟩
  quotation := "订立合同时，被保险人已经知道或者应当知道保险标的已经因发生海上保险事故而遭受损失的，保险人不承担赔偿责任，但是有权收取保险费；保险人已经知道或者应当知道保险标的已经不可能因发生海上保险事故而遭受损失的，被保险人有权收回已经支付的保险费。"

/-- 第二百五十一条原文：重复保险。 -/
@[legal_source] def statuteText251 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 251, "0"⟩
  quotation := "被保险人对同一保险标的、同一保险利益就同一海上保险事故向两个以上保险人重复订立合同，致使该保险标的的保险金额总和超过保险价值的，除合同另有约定外，被保险人可以向任何保险人提出赔偿请求，但是被保险人获得的赔偿金额总和不得超过保险标的的受损价值。\n各保险人按照其承保的保险金额同保险金额总和的比例承担赔偿责任；任何一个保险人支付的赔偿金额超过其应当承担的赔偿责任的，有权向未按照其应当承担的赔偿责任支付赔偿金额的保险人追偿。\n本条第一款所称保险价值，以各保险合同中最高的保险价值为准；受损价值是指按照各保险合同中最高的保险价值为标准计算所得的受损额。"

/-- 第二百五十二条原文：保险责任开始前解除合同。 -/
@[legal_source] def statuteText252 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 252, "0"⟩
  quotation := "保险责任开始前，被保险人可以要求解除合同，但是应当向保险人支付手续费，保险人应当退还保险费。"

/-- 第二百五十三条原文：保险责任开始后解除合同。 -/
@[legal_source] def statuteText253 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 253, "0"⟩
  quotation := "除法律另有规定或者合同另有约定外，保险责任开始后，被保险人和保险人均不得解除合同。\n根据合同约定在保险责任开始后可以解除合同的，被保险人要求解除合同，保险人有权收取自保险责任开始之日起至合同解除之日止的保险费，剩余部分予以退还；保险人要求解除合同，应当将自合同解除之日起至保险期间届满之日止的保险费退还被保险人。"

/-- 第二百五十四条原文：货运与航次保险不得解除。 -/
@[legal_source] def statuteText254 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 254, "0"⟩
  quotation := "海上货物运输和船舶的航次保险，保险责任开始后，被保险人不得要求解除合同。"

/-- 第二百五十五条原文：海上货物运输保险合同的转让。 -/
@[legal_source] def statuteText255 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 255, "0"⟩
  quotation := "海上货物运输保险合同可以由被保险人背书或者以其他方式转让，合同的权利义务随之转移。合同转让时尚未支付保险费的，被保险人和合同受让人承担连带支付责任。"

/-- 第二百五十六条原文：船舶转让时保险合同的转让。 -/
@[legal_source] def statuteText256 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 256, "0"⟩
  quotation := "因船舶转让而转让船舶保险合同的，应当取得保险人同意。未经保险人同意，船舶保险合同从船舶转让时起解除；船舶转让发生在航次之中的，船舶保险合同至航次终了时解除。\n合同解除后，保险人应当将自合同解除之日起至保险期间届满之日止的保险费退还被保险人。"

/-- 第二百五十七条原文：预约保险合同。 -/
@[legal_source] def statuteText257 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 257, "0"⟩
  quotation := "预约保险合同是指保险人按照约定对于被保险人将来一定期间内分批运输的货物承担保险责任，而由被保险人支付保险费的合同。\n预约保险合同应当采用书面形式订立。"

/-- 第二百五十八条原文：分批运输货物的保险单证。 -/
@[legal_source] def statuteText258 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 258, "0"⟩
  quotation := "应被保险人要求，保险人应当对按照预约保险合同分批运输的货物分别签发保险单证。\n保险人分别签发的保险单证的内容与预约保险合同的内容不一致的，以分别签发的保险单证为准。"

/-- 第二百五十九条原文：预约保险的申报义务。 -/
@[legal_source] def statuteText259 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 259, "0"⟩
  quotation := "预约保险合同下分批运输货物的名称、数量，装运货物的船名、航线，保险价值和保险金额等具体事项，被保险人应当在每一次运输前向保险人如实申报。\n因被保险人故意，未申报或者错误申报运输货物的，对于该次货物运输发生海上保险事故造成的损失，保险人不承担赔偿责任，但是有权收取保险费。\n非因被保险人的故意，未申报或者错误申报运输货物的，被保险人有权补报或者更正，补报或者更正不影响其向保险人要求保险赔偿的权利，但是保险人有权依据本法第二百四十三条第二款规定的保险价值为赔偿计算标准。\n本条规定仅在预约保险合同没有约定或者没有不同约定时适用。"

/-- 第二百六十条原文：保险费支付与保险单证签发。 -/
@[legal_source] def statuteText260 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 260, "0"⟩
  quotation := "除合同另有约定外，被保险人应当在合同订立后立即支付保险费；被保险人支付保险费前，保险人可以拒绝签发保险单证。"

/-- 第二百六十一条原文：保证条款的违反。 -/
@[legal_source] def statuteText261 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 261, "0"⟩
  quotation := "被保险人违反合同约定的保证条款的，保险人有权解除合同或者要求修改承保条件、增加保险费。保险人解除合同的，应当书面通知被保险人，合同自通知到达被保险人时解除。\n对于被保险人违反保证条款前发生海上保险事故造成的损失，保险人应当承担赔偿责任。\n对于被保险人违反保证条款之时至解除合同通知到达前发生海上保险事故造成的损失，保险人不承担保险责任，但是被保险人能够证明属于下列情形之一的除外：\n（一）被保险人违反保证条款对海上保险事故的发生没有影响；\n（二）海上保险事故发生在被保险人已纠正违反保证条款的行为之后。"

/-- 第二百六十二条原文：通知与防止或者减少损失。 -/
@[legal_source] def statuteText262 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 262, "0"⟩
  quotation := "发生海上保险事故，被保险人应当立即通知保险人，并采取必要的合理措施，防止或者减少损失。被保险人收到保险人发出的有关采取防止或者减少损失的合理措施的特别通知的，应当按照保险人通知的要求处理。\n对于被保险人违反前款规定所造成的扩大的损失，保险人不承担赔偿责任。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (chapterArticleCount, coveredArticle, isMaritimeInsuranceAccident, contractContentList,
   insurableSubjectList, originalInsuredReinsuranceBenefit, shipInsurableValue,
   cargoInsurableValue, freightInsurableValue, otherInsurableValue, compensationValueBasis,
   effectiveInsuredAmount, voidExcess, constructionInsuranceWithinChapter, contractFormed,
   policyIssuanceDuty, disclosureDuty, insurerMayDemandAdditionalPremium,
   premiumRefundableOnRescission, insurerLiableBeforeRescission, rescissionRightAlive,
   clausePromptDutyTriggered, clauseExplanationDutyTriggered, clausePromptDutyBreached,
   clauseExplanationDutyBreached, clauseDisclosureBreached, insuredMayAssertClauseNotPart,
   insurerLiableWhenSubjectAlreadyLost,
   insurerMayKeepPremiumOnKnownLoss, insurerKnewSubjectImpossibleToLose, highestInsurableValue,
   statutoryDenominator, statutoryShares, maritimeDoubleInsurance, maritimeAggregateIndemnity, excessPaidOverShare,
   maritimeDoubleCompensationValue, beforeCoverageRescissionRefund, beforeCoverageHandlingFee,
   afterCoverageRescissionPermitted, premiumForPeriod,
   cargoAndVoyageInsuranceNoRescissionAfterStart, cargoInsuranceTransferEffect,
   unpaidPremiumJointLiability, shipInsuranceTransferRequiresConsent, shipInsuranceRescissionTime,
   openCoverWrittenFormRequired, separatePolicyControlsOnInconsistency,
   openCoverUndeclaredShipmentLiability, openCoverPremiumKeptOnIntentionalNonDeclaration,
   openCoverSupplementAllowed, openCoverUsesStatutoryValueOnNegligentMisdeclaration,
   openCoverDefaultRuleApplies, immediatePremiumPayment, mayRefusePolicyBeforePremium,
   insurerLiableForWarrantyBreach, warrantyRescissionEffective, warrantyBreachRemedyAvailable,
   immediateNoticeAndMitigationDuty, followInsurerSpecialNotice, insurerLiableForExpandedLoss)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。模型值是
    `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块核验海商法第十三章前半海上保险合同（第二百四十至二百六十二条）：第二百四十条海上保险事故包括与海上航行有关的内河、陆上事故；第二百四十一条八项合同内容封闭列举；第二百四十二条七类可保标的封闭列举，再保险时原被保险人原则上不享有再保险利益；第二百四十三条保险价值约定优先，未约定时船舶、货物、运费、其他标的各按法定公式计算且均含保险费；第二百四十四条保险金额不得超过保险价值，超过部分无效，有效保险金额取保险金额与保险价值的较小者；第二百四十六条合同成立的三个要件；第二百四十七条订立前对被保险人知道或者应当知道的重要情况的如实告知义务，保险人已知且未询问的无需告知；第二百四十八条故意不告知的保险人可解除合同、不退保费、解除前损失不赔，非故意不告知的可解除合同或者要求相应增加保险费，责任开始前解除退全部保费、开始后解除退未到期保费但航次保险可不退，解除前损失原则赔偿但未告知情况对事故发生有影响的除外，解除权超过三十日不行使消灭；第二百四十九条格式条款提示义务以与被保险人有重大利害关系为判据（免除、减轻保险人责任为法定例示而非穷尽），被保险人要求说明的另负明确说明义务；未履行提示或者说明义务致被保险人没有注意或者理解重大利害条款的，被保险人可以主张该条款不成为合同内容，但被保险人知道或者应当知道的除外（仅建模主张资格）；第二百五十条订约时已知标的损失或者不可能损失的双向后果；第二百五十一条重复保险按最高保险价值认定、赔偿总和以受损价值为限、各保险人按保险金额比例分摊、超付保险人有追偿权；第二百五十二至二百五十八条保险责任开始前后的解除规则、货运保险单转让与未付保费连带责任、船舶保险合同转让须保险人同意、预约保险书面形式与分批保险单证优先；第二百五十九至二百六十条预约保险申报义务及保险费支付；第二百六十一条保证条款违反的时间切分责任与书面解除通知；第二百六十二条通知、减损义务与扩大损失不赔"
      scopeNote := "覆盖第二百四十至二百六十二条共 23 条。金额以分为单位的 Nat 整数记录，不引入舍入；第二百五十一条重复保险沿用与《保险法》第五十六条相同的 Cover、isDoubleInsurance、statutoryShares 等判据与比例分摊守恒（判据层内联于本模块，不依赖其它法律模块），并以 highestInsurableValue 承载海商法第二百五十一条特有的最高保险价值口径（第三款）。保险合同当事人的主观状态（故意、知道或者应当知道、重要情况是否影响事故发生）、保险责任是否开始、是否属于航次保险、是否书面约定保险价值、是否同意转让、是否约定不同规则等属外部事实，只以 Bool 输入承载。保险合同的变更、解除与转让只建法定后果结构，不展开保险单证签发、背书转让与追偿权的行使程序"
      supporting :=
        [⟨statuteText240, .relatedProvision, "第二百四十条提供海上保险合同与海上保险事故的定义"⟩,
         ⟨statuteText241, .relatedProvision, "第二百四十一条提供八项合同内容"⟩,
         ⟨statuteText242, .relatedProvision, "第二百四十二条提供七类可保标的与再保险规则"⟩,
         ⟨statuteText244, .relatedProvision, "第二百四十四条提供保险金额上限与超过部分无效"⟩,
         ⟨statuteText245, .relatedProvision, "第二百四十五条提供建造中船舶保险合同适用本章"⟩,
         ⟨statuteText246, .relatedProvision, "第二百四十六条提供合同成立与签发保险单证义务"⟩,
         ⟨statuteText247, .relatedProvision, "第二百四十七条提供如实告知义务与保险人未询问的例外"⟩,
         ⟨statuteText248, .relatedProvision, "第二百四十八条提供告知义务违反的分层后果与三十日除斥期间"⟩,
         ⟨statuteText249, .relatedProvision, "第二百四十九条提供格式条款的提示说明义务与条款不成为合同内容"⟩,
         ⟨statuteText250, .relatedProvision, "第二百五十条提供订约时已知标的损失或者不可能损失的双向后果"⟩,
         ⟨statuteText251, .relatedProvision, "第二百五十一条提供重复保险的分摊、受损价值上限与追偿"⟩,
         ⟨statuteText252, .relatedProvision, "第二百五十二条提供保险责任开始前被保险人解除合同"⟩,
         ⟨statuteText253, .relatedProvision, "第二百五十三条提供保险责任开始后的解除与保费切分"⟩,
         ⟨statuteText254, .relatedProvision, "第二百五十四条提供货运与航次保险不得解除"⟩,
         ⟨statuteText255, .relatedProvision, "第二百五十五条提供货运保险单转让与未付保费连带责任"⟩,
         ⟨statuteText256, .relatedProvision, "第二百五十六条提供船舶转让时保险合同的同意、解除与退费"⟩,
         ⟨statuteText257, .relatedProvision, "第二百五十七条提供预约保险合同的定义与书面形式"⟩,
         ⟨statuteText258, .relatedProvision, "第二百五十八条提供分批保险单证及其优先效力"⟩,
         ⟨statuteText259, .relatedProvision, "第二百五十九条提供预约保险的如实申报义务与后果"⟩,
         ⟨statuteText260, .relatedProvision, "第二百六十条提供保险费立即支付与拒绝签发保险单证"⟩,
         ⟨statuteText261, .relatedProvision, "第二百六十一条提供保证条款违反的时间切分责任"⟩,
         ⟨statuteText262, .relatedProvision, "第二百六十二条提供通知、减损义务与扩大损失不赔"⟩]
      assumptions := ["金额与保险价值、保险费、受损额以「分」为单位的 Nat 整数记录，不设舍入", "第249条第一款提示与说明义务均涵盖免除、减轻保险人责任及其他与被保险人有重大利害关系的条款；依被保险人请求的明确说明义务另算；第二款只建模被保险人可以主张该条款不成为合同内容的主体资格，不直接断言条款最终不成为合同内容；违反义务与未注意、未理解之间的因果以致未注意或者未理解的布尔结果承载", "第二百五十九条第三款「保险人有权依据本法第二百四十三条第二款规定的保险价值为赔偿计算标准」以 openCoverUsesStatutoryValueOnNegligentMisdeclaration 记录为真，不具体展开保险价值的数值换算", "第二百六十一条的时间切分以 WarrantyStage 的三种阶段承载；解除通知到达后的责任按合同解除的后果记为不承担保险责任，条文未单独明示该阶段", "第251条重复保险构成要件沿用与《保险法》第五十六条相同的 isDoubleInsurance 判据（本地判据层，不依赖其它法律模块），但保险价值改按各合同最高保险价值认定", "第243条第一款「书面约定」不作形式效力上的展开，只以 Option Nat 的有无约定区分"]
      externalFacts := ["保险合同是否就海上保险事故的范围作出约定，事故是否发生于内河或者陆上且与海上航行有关", "被保险人是否知道或者应当知道影响保险费率或者承保决定的重要情况", "保险人是否知道或者应当知道有关情况且未询问", "未如实告知是否出于故意，以及未告知情况是否对保险事故发生有影响", "保险人知道或者应当知道解除事由的时点与是否超过三十日", "格式条款是否免除或者减轻保险人责任、是否与被保险人有重大利害关系、是否作出足以引起注意的提示、被保险人是否要求说明以及保险人是否明确说明、被保险人是否因未履行义务而没有注意或者理解该条款、被保险人是否知道或者应当知道条款内容", "订立合同时保险标的是否已经损失或者是否已经不可能损失", "是否存在两个以上保险人对同一保险标的、同一保险利益、同一海上保险事故重复订立合同", "各保险合同的最高保险价值、保险金额总和与受损价值", "保险责任是否已经开始、是否为航次保险、合同是否另有约定或者法律另有规定", "船舶转让是否取得保险人同意、转让是否发生在航次之中", "被保险人是否故意未申报或者错误申报运输货物", "被保险人是否违反保证条款、违反是否对事故发生有影响、是否已经纠正违反行为", "保险事故发生后被保险人是否立即通知、是否采取合理措施、是否按照保险人的特别通知处理", "责任人之间各自的承保保险金额与已支付赔偿金额"]
      }
    MaritimeInsuranceContract.moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeInsuranceContract
