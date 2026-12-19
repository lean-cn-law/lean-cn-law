import Init.Omega
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国资源税法》第3至6条、第8条、第16条 · 计征、免减征门控与定义阈值
2019-08-26 通过，2020-09-01 施行（第17条）。全国目录按施行日定位 cn_05_056。
原文逐字核对仓库固定镜像的逐条规范层（CnLawNational.N.Economic.S056）。

本专题只核正面规则：从价/从量计税额公式、未分别核算时「从高适用税率」的
同计征方式可比部分、自用应税产品的纳税与连续生产例外、免征与四档减征比例、
免减税项目未单独核算时不予免减税的门控，以及第16条七项定义中六项数值阈值的
含本数/不含本数边界。税目税率表中的具体税率、省级幅度税率与计征方式选择
（第2条第2款、第3条第2款）作为外部参数输入，不在本专题内确定。

与既有发现的分工：`CnLaw/Findings/NationalAudit/Economic.lean` 已证跨从价/从量
不存在独立于单价的税率高低全序，并指出第16条第（五）项粘度单位字面量纲问题。
本专题不重证该两项结论；跨计征方式时「从高」在本模型中显式返回 `none`
（待有权解释或配套规则给出换算口径，暂按待补解释空白线索登记，待法学复核），
不擅自添设换算前提把冲突藏起来。
-/

namespace CnLaw.Semantics.ResourceTaxRelief
open CnLaw CnLaw.Organization

/-- 法定计征方式（第3条第1款）。 -/
@[legal_model, legal_non_action] inductive Method where
  | adValorem
  | specific
  deriving DecidableEq

@[legal_model] def methods : LegalModel (List Method) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 3 "1"
        "资源税按照《税目税率表》实行从价计征或者从量计征。"
     methods := [.literal]
     conclusion := "计征方式只有从价、从量两种，由税目税率表确定。"
     scopeNote := "具体税目适用何种方式及可选择时的省级决定另核。" },
   [.adValorem, .specific]⟩

@[legal_model] def methodsMapping : LegalModel.EnumerationMapping methods where
  entries := [("从价计征", [.adValorem]), ("从量计征", [.specific])]

/-- 应纳税额分子：计税依据（从价为销售额、从量为销售数量）乘以适用税率分子。
税率以分数 `rateNum / rateDen` 外部输入，本函数返回精确分子
`base * rateNum`，实际税额为该值除以 `rateDen`，不作舍入。 -/
@[legal_model] def assessment : LegalModel (Method → Nat → Nat → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 3 "3"
        "实行从价计征的，应纳税额按照应税资源产品（以下称应税产品）的销售额乘以具体适用税率计算。实行从量计征的，应纳税额按照应税产品的销售数量乘以具体适用税率计算。"
     methods := [.literal]
     conclusion := "两种计征方式同为计税依据乘以具体适用税率，区别只在依据是销售额还是销售数量。"
     scopeNote := "销售额、销售数量与具体适用税率均须外部核定；税率分母与申报舍入另核。"
     externalFacts := ["应税产品的销售额或销售数量", "税目税率表及省级确定的具体适用税率"] },
   fun _ base rateNum => base * rateNum⟩

theorem assessment_zero (m : Method) (r : Nat) :
    assessment.expected m 0 r = 0 ∧ assessment.expected m r 0 = 0 := by
  simp [assessment]

theorem assessment_mono_base (m : Method) (b₁ b₂ r : Nat) (h : b₁ ≤ b₂) :
    assessment.expected m b₁ r ≤ assessment.expected m b₂ r :=
  Nat.mul_le_mul_right r h

theorem assessment_mono_rate (m : Method) (b r₁ r₂ : Nat) (h : r₁ ≤ r₂) :
    assessment.expected m b r₁ ≤ assessment.expected m b r₂ :=
  Nat.mul_le_mul_left b h

/-- 未分别核算时「从高适用税率」的可比部分：税率以规范化有理数 `Rat`
输入（分母已约分，不再裸比分子），并须同时满足计征方式相同、适用单位
标识相同（如从价的比例、从量的元每吨）才取高者；方式或单位任一不同，
量纲不可比、无单价结构不能比较，显式返回 `none`，不虚构换算。单位标识
须由调用方按税目税率表规范化填写，标识不同即按不可比处理。 -/
@[legal_model] def higherRate :
    LegalModel (Method → Method → String → String → Rat → Rat → Option Rat) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 4 "1"
        "未分别核算或者不能准确提供不同税目应税产品的销售额或者销售数量的，从高适用税率。"
     supporting :=
       [⟨.inEdition ⟨"cn_05_056", "2020-09-01"⟩ 4 "1"
          "纳税人开采或者生产不同税目应税产品的，应当分别核算不同税目应税产品的销售额或者销售数量；",
         .relatedProvision, "分别核算义务是触发从高的前提。"⟩]
     methods := [.literal, .systematic]
     conclusion := "未分别核算触发从高适用税率；同计征方式且同适用单位时以规范化有理税率取高者，跨方式或跨单位比较在本法内无换算口径，记为未定。"
     scopeNote := "只核税率选择，不核分别核算义务本身的处罚；跨方式从高的实务口径待法学复核。单位标识规范化由调用方负责。"
     externalFacts := ["是否分别核算或能否准确提供各税目销售额、销售数量", "各税目计征方式、适用单位与具体适用税率"] },
   fun m₁ m₂ u₁ u₂ r₁ r₂ =>
     if m₁ = m₂ ∧ u₁ = u₂ ∧ u₁ ≠ "" ∧ 0 ≤ r₁ ∧ 0 ≤ r₂
     then some (max r₁ r₂) else none⟩

theorem higherRate_same (m : Method) (u : String) (r₁ r₂ : Rat)
    (hu : u ≠ "") (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) :
    higherRate.expected m m u u r₁ r₂ = some (max r₁ r₂) ∧
    r₁ ≤ max r₁ r₂ ∧ r₂ ≤ max r₁ r₂ := by
  have key : r₁ ≤ max r₁ r₂ ∧ r₂ ≤ max r₁ r₂ := by
    rcases Rat.le_total (a := r₁) (b := r₂) with h | h
    · have hm : max r₁ r₂ = r₂ := by
        by_cases h' : r₁ ≤ r₂
        · simp [max, h']
        · exact absurd h h'
      rw [hm]; exact ⟨h, Rat.le_refl⟩
    · have hm : max r₁ r₂ = r₁ := by
        by_cases h' : r₁ ≤ r₂
        · simp [max, h']
          exact Rat.le_antisymm h h'
        · simp [max, h']
      rw [hm]; exact ⟨Rat.le_refl, h⟩
  exact ⟨by simp [higherRate, hu, h₁, h₂], key⟩

theorem higherRate_cross (u₁ u₂ : String) (r₁ r₂ : Rat) :
    higherRate.expected .adValorem .specific u₁ u₂ r₁ r₂ = none ∧
    higherRate.expected .specific .adValorem u₁ u₂ r₁ r₂ = none ∧
    (u₁ ≠ u₂ →
      higherRate.expected .adValorem .adValorem u₁ u₂ r₁ r₂ = none ∧
      higherRate.expected .specific .specific u₁ u₂ r₁ r₂ = none) := by
  refine ⟨by simp [higherRate], by simp [higherRate], fun h => ⟨?_, ?_⟩⟩ <;>
    simp [higherRate, h]

theorem higherRate_invalid (m₁ m₂ : Method) (u₁ u₂ : String) (r₁ r₂ : Rat)
    (h : u₁ = "" ∨ u₂ = "" ∨ r₁ < 0 ∨ r₂ < 0) :
    higherRate.expected m₁ m₂ u₁ u₂ r₁ r₂ = none := by
  simp only [higherRate]
  split
  · rename_i hc
    rcases h with rfl | rfl | hn | hn
    · exact absurd rfl hc.2.2.1
    · exact False.elim (hc.2.2.1 (hc.2.1 ▸ rfl))
    · exact absurd hn (Rat.not_lt.mpr hc.2.2.2.1)
    · exact absurd hn (Rat.not_lt.mpr hc.2.2.2.2)
  · rfl

/-- 自用应税产品纳税，连续生产应税产品除外（第5条）。 -/
@[legal_model] def selfUseTaxable : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 5 "1"
        "纳税人开采或者生产应税产品自用的，应当依照本法规定缴纳资源税；但是，自用于连续生产应税产品的，不缴纳资源税。"
     methods := [.literal]
     conclusion := "自用且非连续生产应税产品时纳税；连续生产例外只免该自用环节。"
     scopeNote := "连续生产的认定与移送时点（第10条）另核。"
     externalFacts := ["是否自用", "是否自用于连续生产应税产品"] },
   fun selfUse continuous => selfUse.and continuous.not⟩

theorem selfUse_iff (s c : FactStatus) :
    selfUseTaxable.expected s c = .established ↔
      s = .established ∧ c = .negated := by
  cases s <;> cases c <;> decide

theorem continuous_production_exempt (s : FactStatus) :
    selfUseTaxable.expected s .established = .negated := by
  cases s <;> decide

/-- 法定免征情形（第6条第1款两项）。 -/
@[legal_model, legal_non_action] inductive ExemptionCase where
  | heatingOilGas
  | coalbedMethaneSafety
  deriving DecidableEq

@[legal_model] def exemptions : LegalModel (List ExemptionCase) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 6 "1"
        "有下列情形之一的，免征资源税：（一）开采原油以及在油田范围内运输原油过程中用于加热的原油、天然气；（二）煤炭开采企业因安全生产需要抽采的煤成（层）气。"
     methods := [.literal]
     conclusion := "免征情形共两项，命中任一即免征。"
     scopeNote := "国务院依第6条第3款另行规定的免征不在本列，另核。" },
   [.heatingOilGas, .coalbedMethaneSafety]⟩

@[legal_model] def exemptionsMapping : LegalModel.EnumerationMapping exemptions where
  entries := [("开采原油以及在油田范围内运输原油过程中用于加热的原油、天然气",
                [.heatingOilGas]),
              ("煤炭开采企业因安全生产需要抽采的煤成（层）气",
                [.coalbedMethaneSafety])]

/-- 法定减征情形（第6条第2款四项）。 -/
@[legal_model, legal_non_action] inductive ReductionCase where
  | lowAbundance
  | highSulfurTertiaryDeepwater
  | heavyHighPour
  | depletedMine
  deriving DecidableEq

/-- 四项减征情形及各自减征百分点。 -/
@[legal_model] def reductions : LegalModel (List (ReductionCase × Nat)) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 6 "2"
        "有下列情形之一的，减征资源税：（一）从低丰度油气田开采的原油、天然气，减征百分之二十资源税；（二）高含硫天然气、三次采油和从深水油气田开采的原油、天然气，减征百分之三十资源税；（三）稠油、高凝油减征百分之四十资源税；（四）从衰竭期矿山开采的矿产品，减征百分之三十资源税。"
     methods := [.literal]
     conclusion := "减征共四项，比例依次为百分之二十、三十、四十、三十。"
     scopeNote := "各情形的定义阈值见第16条；多项同时命中时能否叠加本法未明示；配套规范《财政部 税务总局关于资源税有关问题执行口径的公告》（财政部 税务总局公告2020年第34号）第9条规定不得叠加、择一执行，其第6条另定同税目不同税率从高，本模型只取单项减征，配套口径待法学复核。" },
   [(.lowAbundance, 20), (.highSulfurTertiaryDeepwater, 30),
    (.heavyHighPour, 40), (.depletedMine, 30)]⟩

@[legal_model] def reductionsMapping : LegalModel.EnumerationMapping reductions where
  entries :=
    [("从低丰度油气田开采的原油、天然气，减征百分之二十资源税",
       [(.lowAbundance, 20)]),
     ("高含硫天然气、三次采油和从深水油气田开采的原油、天然气，减征百分之三十资源税",
       [(.highSulfurTertiaryDeepwater, 30)]),
     ("稠油、高凝油减征百分之四十资源税", [(.heavyHighPour, 40)]),
     ("从衰竭期矿山开采的矿产品，减征百分之三十资源税",
       [(.depletedMine, 30)])]

/-- 减征百分点查表，与 `reductions` 明列一致。 -/
@[legal_model] def reductionPercent : LegalModel (ReductionCase → Nat) :=
  ⟨{ source := reductions.reading.source
     methods := [.literal]
     conclusion := "每项减征情形对应唯一减征百分点。"
     scopeNote := "只查比例，不判断情形是否成立。" },
   fun
     | .lowAbundance => 20
     | .highSulfurTertiaryDeepwater => 30
     | .heavyHighPour => 40
     | .depletedMine => 30⟩

theorem reductionPercent_mem (c : ReductionCase) :
    (c, reductionPercent.expected c) ∈ reductions.expected := by
  cases c <;> decide

/-- 免减税后的应纳比例（百分点）：免征成立且单独核算为 0；减征成立且
单独核算为 `100 - 减征百分点`；免减税项目未单独核算或不能准确提供的，
依第8条不予免税或者减税，回到 100（此时免征是否成立不影响结果）；
单独核算状态未定且主张免减税时返回 `none`，不推定享受优惠。免征状态
未定时，只要单独核算未被否定，免征可能把比例降为 0，结果未定返回
`none`，不把未定当作不成立。无免减税主张时恒为 100。减征以状态与情形配对三态表达，资格待核定且免征未成立、单独核算未被否定时返回 `none`。 -/
@[legal_model] def payablePercent :
    LegalModel (FactStatus → FactStatus → Option ReductionCase → FactStatus → Option Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 8 "1"
        "未单独核算或者不能准确提供销售额或者销售数量的，不予免税或者减税。"
     supporting :=
       [⟨.inEdition ⟨"cn_05_056", "2020-09-01"⟩ 8 "1"
          "纳税人的免税、减税项目，应当单独核算销售额或者销售数量；",
         .relatedProvision, "单独核算义务是享受免减税的前提。"⟩,
        ⟨exemptions.reading.source, .relatedProvision, "免征情形与比例零。"⟩,
        ⟨reductions.reading.source, .relatedProvision, "减征情形与四档比例。"⟩]
     methods := [.literal, .systematic]
     conclusion := "单独核算是享受免减税的门控条件，未单独核算时优惠整体不予适用而非按比例扣减。"
     scopeNote := "只核比例门控；免征与减征同时主张时的优先顺序本法未明示，本模型免征优先，待法学复核。"
     externalFacts := ["是否命中免征情形", "是否命中减征情形", "免减税项目是否单独核算且能准确提供"] },
   fun exempt reductionStatus reductionCase accounted =>
     match accounted with
     | .negated => some 100
     | .undetermined =>
         if exempt = .negated ∧ reductionStatus = .negated
         then some 100 else none
     | .established =>
         match exempt with
         | .established => some 0
         | .undetermined => none
         | .negated =>
             match reductionStatus, reductionCase with
             | .established, some c =>
                 some (100 - reductionPercent.expected c)
             | .negated, _ => some 100
             | _, _ => none⟩

theorem payable_exempt (rs : FactStatus) (rc : Option ReductionCase) :
    payablePercent.expected .established rs rc .established = some 0 := by
  simp [payablePercent]

theorem payable_reduction (c : ReductionCase) :
    payablePercent.expected .negated .established (some c) .established =
      some (100 - reductionPercent.expected c) := by
  simp [payablePercent]

theorem payable_reduction_values :
    payablePercent.expected .negated .established (some .lowAbundance)
        .established = some 80 ∧
    payablePercent.expected .negated .established
        (some .highSulfurTertiaryDeepwater) .established = some 70 ∧
    payablePercent.expected .negated .established (some .heavyHighPour)
        .established = some 60 ∧
    payablePercent.expected .negated .established (some .depletedMine)
        .established = some 70 := by
  decide

theorem payable_not_accounted (e rs : FactStatus) (rc : Option ReductionCase) :
    payablePercent.expected e rs rc .negated = some 100 := by
  simp [payablePercent]

theorem payable_undetermined_accounting (c : ReductionCase) :
    payablePercent.expected .established .negated none .undetermined = none ∧
    payablePercent.expected .negated .established (some c) .undetermined =
      none ∧
    payablePercent.expected .negated .negated none .undetermined = some 100 ∧
    payablePercent.expected .undetermined .negated none .established = none ∧
    payablePercent.expected .undetermined .established (some c) .established =
      none ∧
    payablePercent.expected .undetermined .negated none .undetermined = none ∧
    payablePercent.expected .undetermined .established (some c) .negated =
      some 100 := by
  simp [payablePercent]

theorem payable_no_relief (a : FactStatus) (rc : Option ReductionCase) :
    payablePercent.expected .negated .negated rc a = some 100 := by
  cases a <;> simp [payablePercent]

theorem payable_reduction_undetermined (e a : FactStatus)
    (rc : Option ReductionCase) (he : e ≠ .established) (ha : a ≠ .negated) :
    payablePercent.expected e .undetermined rc a = none := by
  cases e <;> cases a <;> simp_all [payablePercent]

/-- 低丰度油气田的四类（第16条第（一）项）。 -/
@[legal_model, legal_non_action] inductive LowAbundanceKind where
  | onshoreOil
  | onshoreGas
  | offshoreOil
  | offshoreGas
  deriving DecidableEq

@[legal_model] def lowAbundanceKinds : LegalModel (List LowAbundanceKind) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 16 "1.1"
        "（一）低丰度油气田，包括陆上低丰度油田、陆上低丰度气田、海上低丰度油田、海上低丰度气田。"
     methods := [.literal]
     conclusion := "低丰度油气田共四类，陆上、海上与油、气交叉。"
     scopeNote := "各类丰度阈值见同项后句，另行建模。" },
   [.onshoreOil, .onshoreGas, .offshoreOil, .offshoreGas]⟩

@[legal_model] def lowAbundanceKindsMapping :
    LegalModel.EnumerationMapping lowAbundanceKinds where
  entries := [("陆上低丰度油田", [.onshoreOil]),
              ("陆上低丰度气田", [.onshoreGas]),
              ("海上低丰度油田", [.offshoreOil]),
              ("海上低丰度气田", [.offshoreGas])]

/-- 四类低丰度阈值（每平方公里可开采储量丰度，立方米），均为严格低于。 -/
@[legal_model] def lowAbundanceThreshold : LegalModel (LowAbundanceKind → Nat) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 16 "1.1"
        "陆上低丰度油田是指每平方公里原油可开采储量丰度低于二十五万立方米的油田；陆上低丰度气田是指每平方公里天然气可开采储量丰度低于二亿五千万立方米的气田；海上低丰度油田是指每平方公里原油可开采储量丰度低于六十万立方米的油田；海上低丰度气田是指每平方公里天然气可开采储量丰度低于六亿立方米的气田。"
     methods := [.literal]
     conclusion := "四类阈值依次为二十五万、二亿五千万、六十万、六亿立方米每平方公里，均为严格低于。"
     scopeNote := "丰度测定口径另核；恰等于阈值不属于低丰度。" },
   fun
     | .onshoreOil => 250000
     | .onshoreGas => 250000000
     | .offshoreOil => 600000
     | .offshoreGas => 600000000⟩

@[legal_model] def isLowAbundance : LegalModel (LowAbundanceKind → Rat → Bool) :=
  ⟨{ source := lowAbundanceThreshold.reading.source
     methods := [.literal]
     conclusion := "丰度严格低于对应阈值才属于低丰度。"
     scopeNote := "只核数值边界，不核储量测定。" },
   fun k abundance => decide (abundance < lowAbundanceThreshold.expected k)⟩

theorem lowAbundance_boundary (k : LowAbundanceKind) :
    isLowAbundance.expected k (lowAbundanceThreshold.expected k) = false ∧
    isLowAbundance.expected k (lowAbundanceThreshold.expected k - 1) = true := by
  cases k <;> decide +kernel

theorem lowAbundance_iff (k : LowAbundanceKind) (a : Rat) :
    isLowAbundance.expected k a = true ↔
      a < lowAbundanceThreshold.expected k := by
  simp [isLowAbundance]

/-- 高含硫天然气：硫化氢含量每立方米三十克以上，含本数（第16条第（二）项）。
输入为克每立方米的精确有理数计量，可表示三十克上下小数含量。 -/
@[legal_model] def isHighSulfur : LegalModel (Rat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 16 "1.2"
        "（二）高含硫天然气，是指硫化氢含量在每立方米三十克以上的天然气。"
     methods := [.literal]
     conclusion := "三十克每立方米含本数，恰为三十克即属于高含硫。"
     scopeNote := "含量测定与小数计量另核。" },
   fun gramsPerCubicMeter => decide (30 ≤ gramsPerCubicMeter)⟩

theorem highSulfur_boundary :
    isHighSulfur.expected 29 = false ∧ isHighSulfur.expected 30 = true ∧
    isHighSulfur.expected (601 / 20) = true := by
  decide +kernel

theorem highSulfur_iff (g : Rat) :
    isHighSulfur.expected g = true ↔ 30 ≤ g := by
  simp [isHighSulfur]

/-- 深水油气田：水深超过三百米，不含本数（第16条第（四）项）。
水深以精确有理数米输入，可表示三百米与三百零一米之间的小数水深。 -/
@[legal_model] def isDeepwater : LegalModel (Rat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 16 "1.4"
        "（四）深水油气田，是指水深超过三百米的油气田。"
     methods := [.literal]
     conclusion := "水深严格超过三百米，恰为三百米不属于深水，三百点五米属于深水。"
     scopeNote := "水深起算面与测定另核。" },
   fun depthMeters => decide (300 < depthMeters)⟩

theorem deepwater_boundary :
    isDeepwater.expected 300 = false ∧
    isDeepwater.expected (601 / 2) = true ∧
    isDeepwater.expected 301 = true := by
  decide +kernel

theorem deepwater_iff (d : Rat) :
    isDeepwater.expected d = true ↔ 300 < d := by
  simp [isDeepwater]

/-- 稠油：地层原油粘度大于或等于每秒五十毫帕，或原油密度大于或等于
每立方厘米零点九二克（第16条第（五）项）。粘度与密度均以精确有理数输入，
密度单位为克每立方厘米。
粘度单位字面量纲问题已有既有发现登记，本模型只核数值边界。 -/
@[legal_model] def isHeavyOil : LegalModel (Rat → Rat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 16 "1.5"
        "（五）稠油，是指地层原油粘度大于或等于每秒五十毫帕或原油密度大于或等于每立方厘米零点九二克的原油。"
     methods := [.literal]
     conclusion := "粘度、密度两项任一达到下限（含本数）即属于稠油。"
     scopeNote := "粘度单位原文量纲另见既有发现；测定条件另核。" },
   fun viscosity density => decide (50 ≤ viscosity ∨ 23 / 25 ≤ density)⟩

theorem heavyOil_boundary :
    isHeavyOil.expected 49 (91 / 100) = false ∧
    isHeavyOil.expected 50 0 = true ∧
    isHeavyOil.expected 0 (23 / 25) = true := by
  decide +kernel

theorem heavyOil_iff (v d : Rat) :
    isHeavyOil.expected v d = true ↔ 50 ≤ v ∨ 23 / 25 ≤ d := by
  simp [isHeavyOil]

/-- 高凝油：凝固点高于四十摄氏度，不含本数（第16条第（六）项）。
凝固点以精确有理数摄氏度输入，可表示四十度与四十一度之间的小数凝固点。 -/
@[legal_model] def isHighPourPoint : LegalModel (Rat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 16 "1.6"
        "（六）高凝油，是指凝固点高于四十摄氏度的原油。"
     methods := [.literal]
     conclusion := "凝固点严格高于四十摄氏度，恰为四十度不属于高凝油，四十点一度属于高凝油。"
     scopeNote := "凝固点测定另核。" },
   fun pourPointCelsius => decide (40 < pourPointCelsius)⟩

theorem highPourPoint_boundary :
    isHighPourPoint.expected 40 = false ∧
    isHighPourPoint.expected (401 / 10) = true ∧
    isHighPourPoint.expected 41 = true := by
  decide +kernel

theorem highPourPoint_iff (t : Rat) :
    isHighPourPoint.expected t = true ↔ 40 < t := by
  simp [isHighPourPoint]

/-- 衰竭期矿山（第16条第（七）项）：设计开采年限超过十五年，且剩余可开采
储量下降到原设计可开采储量的百分之二十以下（交叉相乘精确比较，
原设计储量须为正），或者剩余开采年限不超过五年。 -/
@[legal_model] def isDepletedMine :
    LegalModel (Rat → Rat → Rat → Rat → Bool) :=
  ⟨{ source := .inEdition ⟨"cn_05_056", "2020-09-01"⟩ 16 "1.7"
        "（七）衰竭期矿山，是指设计开采年限超过十五年，且剩余可开采储量下降到原设计可开采储量的百分之二十以下或者剩余开采年限不超过五年的矿山。衰竭期矿山以开采企业下属的单个矿山为单位确定。"
     methods := [.literal]
     conclusion := "设计年限严格超过十五年为共同前提；储量降至百分之二十以下含本数，或剩余年限不超过五年含本数，任一成立即可。"
     scopeNote := "以单个矿山为单位；储量与年限的核定另核。原设计储量为零时不作比例判断。"
     externalFacts := ["设计开采年限", "剩余与原设计可开采储量", "剩余开采年限"] },
   fun designYears remaining original remainingYears =>
     decide (15 < designYears ∧
       ((0 < original ∧ remaining * 100 ≤ original * 20) ∨
         remainingYears ≤ 5))⟩

theorem depletedMine_design_years_boundary (rem orig left : Rat) :
    isDepletedMine.expected 15 rem orig left = false ∧
    isDepletedMine.expected (31 / 2) 20 100 6 = true := by
  constructor
  · simp [isDepletedMine]
  · decide +kernel

theorem depletedMine_reserve_boundary :
    isDepletedMine.expected 16 20 100 6 = true ∧
    isDepletedMine.expected 16 21 100 6 = false ∧
    isDepletedMine.expected 16 21 100 5 = true ∧
    isDepletedMine.expected 16 0 0 6 = false := by
  decide +kernel

theorem depletedMine_iff (d rem orig left : Rat) :
    isDepletedMine.expected d rem orig left = true ↔
      15 < d ∧ ((0 < orig ∧ rem * 100 ≤ orig * 20) ∨ left ≤ 5) := by
  simp [isDepletedMine]

/- 对照逐条正文的定位回归：条号或款项路径改变不会改变计算结果，须单独核对。 -/
example :
    let refs := [methods.reading.source, assessment.reading.source,
      higherRate.reading.source, selfUseTaxable.reading.source,
      exemptions.reading.source, reductions.reading.source,
      payablePercent.reading.source, lowAbundanceKinds.reading.source,
      lowAbundanceThreshold.reading.source, isHighSulfur.reading.source,
      isDeepwater.reading.source, isHeavyOil.reading.source,
      isHighPourPoint.reading.source, isDepletedMine.reading.source]
    refs.map (fun x => (x.provision.article, x.provision.paragraph)) =
      [(3, "1"), (3, "3"), (4, "1"), (5, "1"), (6, "1"), (6, "2"),
       (8, "1"), (16, "1.1"), (16, "1.1"), (16, "1.2"), (16, "1.4"),
       (16, "1.5"), (16, "1.6"), (16, "1.7")] := by decide

end CnLaw.Semantics.ResourceTaxRelief
