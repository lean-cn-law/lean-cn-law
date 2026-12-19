import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国环境保护税法》第3条、第6条第2款、第8条、第9条、
第13条减按百分之七十五档、第18条、第19条第1款 ·
应税污染物、具体适用税额程序、污染当量数、排序征收项目数、
低浓度减征（逐次合规前提）与申报期限

2025-10-28 第二次修正版（全国目录 cn_05_049）。原文逐字核对仓库
固定镜像的逐条规范层（CnLawNational.N.Economic.S049）。

本专题只核应税污染物的类别与附表限定、大气与水污染物具体适用
税额的提出决定备案程序、污染当量数等于排放量除以污染当量值、
每一排放口按污染当量数排序征收的项目数上限及省级增加项目数的
程序、逐次监测均不超标且浓度值低于排放标准百分之三十时
减按百分之七十五征收（月均不代替逐次合规），以及按季与
已适用按次申报的十五日期限及其起算锚点。第2条纳税人、
第4条不属于直接排放、第5条集中处理场所与固体废物、第12条
暂予免征、第20条数据比对复核、第26条损害责任已有既有模块
登记（EnvironmentalTaxDischarge），本专题不重证。第13条法定
两档：低于排放标准百分之三十减按百分之七十五、低于百分之
五十减按百分之五十；仓库镜像 S049 只载第一句（语料缺陷，
另开 issue 报告），本专题只建模减按百分之七十五一档，浓度
严格低于标准值百分之五十（法定减按百分之五十区间）返回
none 待定，不在未建模区间输出百分之七十五档金额。情形是否
符合、程序是否履行均作为外部核定事实三态输入；未定只在可能
影响结果时传播，不把未定当作不成立，也不无条件污染已成立结果。
-/

namespace CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxBaseAndFiling
open CnLaw CnLaw.Organization

/-- 应税污染物（第3条）：须属于大气污染物、水污染物、固体废物
或者噪声，且为附表《环境保护税税目税额表》《应税污染物和
当量值表》所规定。类别或附表归属任一被否定即不属于应税
污染物；无被否定而有未定时未定。 -/
@[legal_model] def taxablePollutant :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 3, "1"⟩,
        "本法所称应税污染物，是指本法所附《环境保护税税目税额表》、《应税污染物和当量值表》规定的大气污染物、水污染物、固体废物和噪声。"⟩
     methods := [.literal]
     conclusion := "应税污染物须同时属于大气污染物、水污染物、固体废物或者噪声之一，并为两附表所规定。"
     scopeNote := "具体污染物是否列入附表、类别归属由外部核定；未定只在可能影响结果时传播，任一要件被否定时恒不属于应税污染物。"
     externalFacts := ["是否属于大气污染物、水污染物、固体废物或者噪声",
       "是否为《环境保护税税目税额表》《应税污染物和当量值表》所规定"] },
   fun category listed => category.and listed⟩

theorem taxablePollutant_iff (category listed : FactStatus) :
    taxablePollutant.expected category listed = .established ↔
      category = .established ∧ listed = .established := by
  cases category <;> cases listed <;> decide

theorem taxablePollutant_unlisted_negated (category : FactStatus) :
    taxablePollutant.expected category .negated = .negated := by
  cases category <;> rfl

theorem taxablePollutant_undetermined_propagates :
    taxablePollutant.expected .established .undetermined =
        .undetermined ∧
      taxablePollutant.expected .undetermined .established =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 程序结果：事项是否已经提出并决定，以及决定后是否欠缺向
全国人大常委会或国务院的备案（第6条第2款、第9条第3款共用）。 -/
@[legal_model] structure ProcedureResult where
  decided : FactStatus
  filingGap : FactStatus

/-- 具体适用税额确定程序（第6条第2款）：应税大气污染物和
水污染物的具体适用税额，由省级人民政府统筹考虑本地区环境
承载能力等因素，在附表税额幅度内提出，报同级人大常委会
决定，并报全国人大常委会和国务院备案。提出与决定均成立才算
税额已确定；已决定而任一备案被否定时存在备案缺口。备案缺口
不推定税额决定无效，其效力后果不在本款内。 -/
@[legal_model] def rateDetermination :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      ProcedureResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 6, "2"⟩,
        "应税大气污染物和水污染物的具体适用税额的确定和调整，由省、自治区、直辖市人民政府统筹考虑本地区环境承载能力、污染物排放现状和经济社会生态发展目标要求，在本法所附《环境保护税税目税额表》规定的税额幅度内提出，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"⟩
     methods := [.literal]
     conclusion := "具体适用税额经省级人民政府在附表幅度内提出、同级人大常委会决定后确定，并须报全国人大常委会和国务院备案。"
     scopeNote := "所提税额是否落在附表幅度内、统筹考虑因素是否满足由外部核定；欠缺备案的效力后果不在本款内，不推定决定无效。"
     externalFacts := ["省级人民政府是否已统筹考虑法定因素并在附表幅度内提出具体适用税额",
       "同级人大常委会是否已决定", "是否已报全国人大常委会备案",
       "是否已报国务院备案"] },
   fun proposed decided filedN filedS =>
     ⟨proposed.and decided,
       decided.and (filedN.and filedS).not⟩⟩

theorem rateDetermination_decided_iff
    (proposed decided filedN filedS : FactStatus) :
    (rateDetermination.expected proposed decided filedN
        filedS).decided = .established ↔
      proposed = .established ∧ decided = .established := by
  cases proposed <;> cases decided <;> cases filedN <;> cases filedS <;>
    decide

theorem rateDetermination_filingGap_iff
    (proposed decided filedN filedS : FactStatus) :
    (rateDetermination.expected proposed decided filedN
        filedS).filingGap = .established ↔
      decided = .established ∧
        (filedN = .negated ∨ filedS = .negated) := by
  cases proposed <;> cases decided <;> cases filedN <;> cases filedS <;>
    decide

theorem rateDetermination_undetermined_propagates :
    (rateDetermination.expected .established .undetermined
        .established .established).decided = .undetermined ∧
      (rateDetermination.expected .established .established
        .undetermined .established).filingGap = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 污染当量数（第8条）：应税大气污染物、水污染物的污染当量数，
以该污染物的排放量除以该污染物的污染当量值计算。排放量与
污染当量值均以精确有理数输入；排放量为负或污染当量值非正的
非法输入返回 none，不进入计算。 -/
@[legal_model] def pollutionEquivalent :
    LegalModel (Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 8, "1"⟩,
        "应税大气污染物、水污染物的污染当量数，以该污染物的排放量除以该污染物的污染当量值计算。"⟩
     methods := [.literal]
     conclusion := "污染当量数恒等于排放量除以污染当量值；排放量非负且污染当量值为正时才给出当量数。"
     scopeNote := "排放量与污染当量值的单位须同属该污染物的法定计量口径，由外部核定，本模型不虚构单位换算；固体废物与噪声的计税依据不在本条内。"
     externalFacts := ["该污染物的排放量（精确有理数）",
       "该污染物的污染当量值（精确有理数）"] },
   fun emission equivalentValue =>
     if 0 ≤ emission ∧ 0 < equivalentValue then
       some (emission / equivalentValue)
     else none⟩

theorem pollutionEquivalent_formula (emission equivalentValue : Rat)
    (h₁ : 0 ≤ emission) (h₂ : 0 < equivalentValue) :
    pollutionEquivalent.expected emission equivalentValue =
      some (emission / equivalentValue) := by
  simp [pollutionEquivalent, h₁, h₂]

theorem pollutionEquivalent_invalid (emission equivalentValue : Rat)
    (h : emission < 0 ∨ equivalentValue ≤ 0) :
    pollutionEquivalent.expected emission equivalentValue = none := by
  simp only [pollutionEquivalent]
  split
  · rename_i hc
    rcases h with h | h
    · exact absurd hc.1 (Rat.not_le.mpr h)
    · exact absurd hc.2 (Rat.not_lt.mpr h)
  · rfl

theorem pollutionEquivalent_zero (equivalentValue : Rat)
    (h : 0 < equivalentValue) :
    pollutionEquivalent.expected 0 equivalentValue = some 0 := by
  rw [pollutionEquivalent_formula 0 equivalentValue (Rat.le_refl) h]
  simp [Rat.div_def]

theorem pollutionEquivalent_monotone
    (emission₁ emission₂ equivalentValue : Rat)
    (h : emission₁ ≤ emission₂) (h₁ : 0 ≤ emission₁)
    (h₂ : 0 < equivalentValue) :
    ∃ q₁ q₂ : Rat,
      pollutionEquivalent.expected emission₁ equivalentValue = some q₁ ∧
        pollutionEquivalent.expected emission₂ equivalentValue =
          some q₂ ∧ q₁ ≤ q₂ := by
  refine ⟨emission₁ / equivalentValue, emission₂ / equivalentValue,
    pollutionEquivalent_formula emission₁ equivalentValue h₁ h₂,
    pollutionEquivalent_formula emission₂ equivalentValue
      (Rat.le_trans h₁ h) h₂, ?_⟩
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h
    (Rat.le_of_lt (Rat.inv_pos.mpr h₂))

theorem pollutionEquivalent_eq_one_iff
    (emission equivalentValue : Rat)
    (h₁ : 0 ≤ emission) (h₂ : 0 < equivalentValue) :
    pollutionEquivalent.expected emission equivalentValue = some 1 ↔
      emission = equivalentValue := by
  rw [pollutionEquivalent_formula emission equivalentValue h₁ h₂]
  constructor
  · intro h
    have h' : emission / equivalentValue = 1 := Option.some.inj h
    rw [Rat.div_def] at h'
    have := congrArg (· * equivalentValue) h'
    simp only [Rat.mul_assoc] at this
    rw [Rat.inv_mul_cancel _ (Rat.ne_of_gt h₂), Rat.mul_one,
      Rat.one_mul] at this
    exact this
  · intro h
    rw [h, Rat.div_def, Rat.mul_inv_cancel _ (Rat.ne_of_gt h₂)]

/-- 排序征收项目数上限（第9条第1、2款）：每一排放口或者没有
排放口的应税大气污染物，按污染当量数从大到小排序对前三项
征收；每一排放口的应税水污染物，第一类水污染物对前五项
征收，其他类水污染物对前三项征收。输入为「是否属于第一类
水污染物」：成立时上限五项，被否定时（大气污染物、没有
排放口的大气污染物或者其他类水污染物）上限三项，未定时
不给出上限。 -/
@[legal_model] def rankedItemLimit :
    LegalModel (FactStatus → Option Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 9, "1"⟩,
        "每一排放口或者没有排放口的应税大气污染物，按照污染当量数从大到小排序，对前三项污染物征收环境保护税。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_049", "2025-10-28", 9, "2"⟩,
          "每一排放口的应税水污染物，按照本法所附《应税污染物和当量值表》，区分第一类水污染物和其他类水污染物，按照污染当量数从大到小排序，对第一类水污染物按照前五项征收环境保护税，对其他类水污染物按照前三项征收环境保护税。"⟩,
         .relatedProvision, "第一类水污染物前五项、其他类水污染物前三项。"⟩]
     methods := [.literal]
     conclusion := "第一类水污染物排序征收项目数上限为五项，大气污染物与其他类水污染物上限为三项。"
     scopeNote := "污染当量数排序与并列名次处理由外部核定；省级依第9条第3款增加项目数时上限另按该程序核定，本模型只给法定默认上限。"
     externalFacts := ["是否属于第一类水污染物（被否定即大气污染物、没有排放口的大气污染物或者其他类水污染物）"] },
   fun firstClassWater =>
     match firstClassWater with
     | .established => some 5
     | .negated => some 3
     | .undetermined => none⟩

theorem rankedItemLimit_firstClass :
    rankedItemLimit.expected .established = some 5 := rfl

theorem rankedItemLimit_other :
    rankedItemLimit.expected .negated = some 3 := rfl

theorem rankedItemLimit_undetermined :
    rankedItemLimit.expected .undetermined = none := rfl

theorem rankedItemLimit_values (firstClassWater : FactStatus)
    (limit : Nat)
    (h : rankedItemLimit.expected firstClassWater = some limit) :
    limit = 3 ∨ limit = 5 := by
  cases firstClassWater <;> simp [rankedItemLimit] at h ⊢ <;> omega

theorem rankedItemLimit_rank_four :
    (4 ≤ 5 ∧ ¬ 4 ≤ 3) ∧
      rankedItemLimit.expected .established = some 5 ∧
      rankedItemLimit.expected .negated = some 3 := by
  exact ⟨⟨by omega, by omega⟩, rfl, rfl⟩

/-- 省级增加征收项目数程序（第9条第3款）：省级人民政府根据
本地区污染物减排的特殊需要，可以增加同一排放口征收环境
保护税的应税污染物项目数，报同级人大常委会决定，并报全国
人大常委会和国务院备案。特殊需要与决定均成立才算增加已
确定；已决定而任一备案被否定时存在备案缺口。 -/
@[legal_model] def increaseItemsProcedure :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      ProcedureResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 9, "3"⟩,
        "省、自治区、直辖市人民政府根据本地区污染物减排的特殊需要，可以增加同一排放口征收环境保护税的应税污染物项目数，报同级人民代表大会常务委员会决定，并报全国人民代表大会常务委员会和国务院备案。"⟩
     methods := [.literal]
     conclusion := "省级增加同一排放口征收项目数须有本地区污染物减排的特殊需要并经同级人大常委会决定，并须报全国人大常委会和国务院备案。"
     scopeNote := "增加后的具体项目数由省级决定内容另核，本模型只核增加的程序地位；欠缺备案的效力后果不在本款内。"
     externalFacts := ["是否有本地区污染物减排的特殊需要",
       "同级人大常委会是否已决定增加项目数",
       "是否已报全国人大常委会备案", "是否已报国务院备案"] },
   fun specialNeed decided filedN filedS =>
     ⟨specialNeed.and decided,
       decided.and (filedN.and filedS).not⟩⟩

theorem increaseItemsProcedure_decided_iff
    (specialNeed decided filedN filedS : FactStatus) :
    (increaseItemsProcedure.expected specialNeed decided filedN
        filedS).decided = .established ↔
      specialNeed = .established ∧ decided = .established := by
  cases specialNeed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

theorem increaseItemsProcedure_filingGap_iff
    (specialNeed decided filedN filedS : FactStatus) :
    (increaseItemsProcedure.expected specialNeed decided filedN
        filedS).filingGap = .established ↔
      decided = .established ∧
        (filedN = .negated ∨ filedS = .negated) := by
  cases specialNeed <;> cases decided <;> cases filedN <;>
    cases filedS <;> decide

/-- 低浓度减按百分之七十五征收（第13条减按百分之七十五档）：
纳税人排放应税大气污染物或者水污染物的浓度值低于国家和
地方规定的污染物排放标准百分之三十的，减按百分之七十五
征收。浓度值与排放标准均以精确有理数输入（同单位），
「低于标准百分之三十」按浓度值严格小于排放标准的百分之
七十核定，恰为百分之七十不减征。减征适用另以逐次合规为
前提（实施条例第10、11条：按排放口、污染物分别核定，
监测机构当月每次监测浓度均不得超过排放标准）：月均浓度
不能代替逐次不超标，如标准100时两次监测60、60与10、110
月均同为60，后者有一次超标不得减征。故逐次合规作为独立
三态入参：成立才进入减征计算；被否定（任一次超标）退出
优惠、按减征前税额征收；待查时在减征可能成立的区间返回
none 待定，已达不减档（浓度不低于标准值百分之七十）时
结果恒为减征前税额、不受待查污染。法定第二档为低于排放
标准百分之五十减按百分之五十（浓度严格小于标准值的百分
之五十），镜像 S049 缺该句、本专题不建模该档，故逐次合规
成立且浓度在该区间时返回 none 待定，不输出百分之七十五
档金额；恰为标准值百分之五十未低于百分之五十，仍属百分
之七十五档。浓度为负、标准非正或减征前税额为负的非法
输入先行拦截返回 none，不因逐次合规分支短路。 -/
@[legal_model] def reducedRateAmount :
    LegalModel (FactStatus → Rat → Rat → Rat → Option Rat) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 13, "1"⟩,
        "纳税人排放应税大气污染物或者水污染物的浓度值低于国家和地方规定的污染物排放标准百分之三十的，减按百分之七十五征收环境保护税。"⟩
     methods := [.literal]
     conclusion := "逐次监测浓度均不超标成立、浓度值严格低于排放标准的百分之七十且不严格低于标准值百分之五十时，应纳税额减按百分之七十五；任一次监测超标时不减征、按减征前税额征收；逐次合规待查且浓度在减征可能区间时不给出金额（none）；浓度不低于标准值百分之七十时按减征前税额征收；逐次合规成立且浓度严格低于标准值百分之五十属法定减按百分之五十档，本模型不给出金额（none）。"
     scopeNote := "第13条法定两档：低于排放标准百分之三十（浓度严格小于标准值百分之七十）减按百分之七十五，低于百分之五十（浓度严格小于标准值百分之五十）减按百分之五十。仓库镜像 S049 只载第一句、缺第二句，属语料缺陷已另开 issue #2704；本专题只建模百分之七十五档，逐次合规成立且严格低于标准值百分之五十的区间返回 none 待定，不输出百分之七十五档金额，恰为标准值百分之五十仍属百分之七十五档。减征适用前提含实施条例第10、11条逐次不超标要求：按排放口、污染物分别核定，当月每次监测浓度均不得超过排放标准，月均浓度不代替逐次合规；逐次合规被否定时按减征前税额征收，待查时减征可能区间返回 none。浓度值与排放标准须同单位且属同一污染物、同一排放口，由外部核定；减征前税额的计算另核。"
     externalFacts := ["当月每次监测浓度是否均不超过排放标准（逐次合规，按排放口、污染物分别核定）",
       "应税大气污染物或者水污染物的浓度值（精确有理数）",
       "国家和地方规定的污染物排放标准（精确有理数，与浓度值同单位）",
       "减征前应纳税额（精确有理数）"] },
   fun eachCompliant concentration standard taxBefore =>
     if 0 ≤ concentration ∧ 0 < standard ∧ 0 ≤ taxBefore then
       match eachCompliant with
       | .negated => some taxBefore
       | .undetermined =>
           if concentration * 10 < standard * 7 then none
           else some taxBefore
       | .established =>
           if concentration * 2 < standard then none
           else some (if concentration * 10 < standard * 7 then
             taxBefore * (75 / 100) else taxBefore)
     else none⟩

theorem reducedRateAmount_reduced_iff
    (concentration standard taxBefore : Rat)
    (h₁ : 0 ≤ concentration) (h₂ : 0 < standard)
    (h₃ : 0 ≤ taxBefore) :
    reducedRateAmount.expected .established concentration standard taxBefore =
        some (taxBefore * (75 / 100)) ↔
      standard ≤ concentration * 2 ∧
        (concentration * 10 < standard * 7 ∨
          taxBefore * (75 / 100) = taxBefore) := by
  have hcond : 0 ≤ concentration ∧ 0 < standard ∧ 0 ≤ taxBefore :=
    ⟨h₁, h₂, h₃⟩
  simp only [reducedRateAmount, hcond]
  by_cases hlow : concentration * 2 < standard
  · simp [hlow, Rat.not_le.mpr hlow]
  · have hle : standard ≤ concentration * 2 := by grind
    by_cases hc : concentration * 10 < standard * 7
    · simp [hlow, hc, hle]
    · simp [hlow, hc, hle, eq_comm]

theorem reducedRateAmount_below_half_none
    (concentration standard taxBefore : Rat)
    (h₁ : 0 ≤ concentration) (h₂ : 0 < standard)
    (h₃ : 0 ≤ taxBefore) (hlow : concentration * 2 < standard) :
    reducedRateAmount.expected .established concentration standard taxBefore =
      none := by
  have hcond : 0 ≤ concentration ∧ 0 < standard ∧ 0 ≤ taxBefore :=
    ⟨h₁, h₂, h₃⟩
  simp only [reducedRateAmount, hcond]
  simp [hlow]

theorem reducedRateAmount_half_boundary (standard taxBefore : Rat)
    (h₂ : 0 < standard) (h₃ : 0 ≤ taxBefore) :
    reducedRateAmount.expected .established (standard / 2) standard taxBefore =
      some (taxBefore * (75 / 100)) := by
  have h₁ : 0 ≤ standard / 2 := by grind
  have hcond : 0 ≤ standard / 2 ∧ 0 < standard ∧ 0 ≤ taxBefore :=
    ⟨h₁, h₂, h₃⟩
  simp only [reducedRateAmount, hcond]
  have hlow : ¬ (standard / 2) * 2 < standard := by grind
  have hc : (standard / 2) * 10 < standard * 7 := by grind
  simp [hlow, hc]

theorem reducedRateAmount_boundary (standard taxBefore : Rat)
    (h₂ : 0 < standard) (h₃ : 0 ≤ taxBefore) :
    reducedRateAmount.expected .established (standard * (7 / 10))
        standard taxBefore = some taxBefore := by
  have h₁ : 0 ≤ standard * (7 / 10) :=
    Rat.mul_nonneg (Rat.le_of_lt h₂) (by decide +kernel)
  have hcond : 0 ≤ standard * (7 / 10) ∧ 0 < standard ∧ 0 ≤ taxBefore :=
    ⟨h₁, h₂, h₃⟩
  simp only [reducedRateAmount, hcond]
  have hc : ¬ (standard * (7 / 10)) * 10 < standard * 7 := by
    have heq : (standard * (7 / 10)) * 10 = standard * 7 := by
      rw [Rat.mul_assoc, show (7 / 10 : Rat) * 10 = 7 by decide +kernel]
    rw [heq]
    exact Rat.not_lt.mpr (Rat.le_refl)
  have hlow : ¬ (standard * (7 / 10)) * 2 < standard := by grind
  simp [hlow, hc]

theorem reducedRateAmount_invalid (eachCompliant : FactStatus)
    (concentration standard taxBefore : Rat)
    (h : concentration < 0 ∨ standard ≤ 0 ∨ taxBefore < 0) :
    reducedRateAmount.expected eachCompliant concentration standard
        taxBefore = none := by
  simp only [reducedRateAmount]
  split
  · rename_i hc
    rcases h with h | h | h
    · exact absurd hc.1 (Rat.not_le.mpr h)
    · exact absurd hc.2.1 (Rat.not_lt.mpr h)
    · exact absurd hc.2.2 (Rat.not_le.mpr h)
  · rfl

theorem reducedRateAmount_not_above_taxBefore
    (eachCompliant : FactStatus)
    (concentration standard taxBefore : Rat)
    (h₁ : 0 ≤ concentration) (h₂ : 0 < standard)
    (h₃ : 0 ≤ taxBefore) (h₄ : standard ≤ concentration * 2)
    (h₅ : eachCompliant = .established ∨
      ¬ concentration * 10 < standard * 7) :
    ∃ amount : Rat,
      reducedRateAmount.expected eachCompliant concentration standard
          taxBefore = some amount ∧ amount ≤ taxBefore := by
  have hcond : 0 ≤ concentration ∧ 0 < standard ∧ 0 ≤ taxBefore :=
    ⟨h₁, h₂, h₃⟩
  cases eachCompliant with
  | negated =>
      exact ⟨taxBefore, by simp [reducedRateAmount, hcond], Rat.le_refl⟩
  | undetermined =>
      have hc : ¬ concentration * 10 < standard * 7 := by
        rcases h₅ with h | h
        · cases h
        · exact h
      exact ⟨taxBefore, by simp [reducedRateAmount, hcond, hc],
        Rat.le_refl⟩
  | established =>
      simp only [reducedRateAmount, hcond]
      have hlow : ¬ concentration * 2 < standard := Rat.not_lt.mpr h₄
      by_cases hc : concentration * 10 < standard * 7
      · refine ⟨taxBefore * (75 / 100), by simp [hlow, hc], ?_⟩
        have h75 : (75 / 100 : Rat) ≤ 1 := by decide +kernel
        calc taxBefore * (75 / 100) ≤ taxBefore * 1 :=
              Rat.mul_le_mul_of_nonneg_left h75 h₃
          _ = taxBefore := Rat.mul_one _
      · exact ⟨taxBefore, by simp [hlow, hc], Rat.le_refl⟩

theorem reducedRateAmount_noncompliant_full
    (concentration standard taxBefore : Rat)
    (h₁ : 0 ≤ concentration) (h₂ : 0 < standard)
    (h₃ : 0 ≤ taxBefore) :
    reducedRateAmount.expected .negated concentration standard
        taxBefore = some taxBefore := by
  have hcond : 0 ≤ concentration ∧ 0 < standard ∧ 0 ≤ taxBefore :=
    ⟨h₁, h₂, h₃⟩
  simp [reducedRateAmount, hcond]

theorem reducedRateAmount_undetermined_in_band_none
    (concentration standard taxBefore : Rat)
    (h₁ : 0 ≤ concentration) (h₂ : 0 < standard)
    (h₃ : 0 ≤ taxBefore) (hc : concentration * 10 < standard * 7) :
    reducedRateAmount.expected .undetermined concentration standard
        taxBefore = none := by
  have hcond : 0 ≤ concentration ∧ 0 < standard ∧ 0 ≤ taxBefore :=
    ⟨h₁, h₂, h₃⟩
  simp [reducedRateAmount, hcond, hc]

theorem reducedRateAmount_undetermined_above_band_full
    (concentration standard taxBefore : Rat)
    (h₁ : 0 ≤ concentration) (h₂ : 0 < standard)
    (h₃ : 0 ≤ taxBefore) (hc : ¬ concentration * 10 < standard * 7) :
    reducedRateAmount.expected .undetermined concentration standard
        taxBefore = some taxBefore := by
  have hcond : 0 ≤ concentration ∧ 0 < standard ∧ 0 ≤ taxBefore :=
    ⟨h₁, h₂, h₃⟩
  simp [reducedRateAmount, hcond, hc]

/-- 同一月均浓度、仅切换逐次合规的对照：标准100、浓度60、
减征前税额200 时，逐次合规成立减按百分之七十五为150，
任一次超标（逐次合规被否定）按全额200，待查不给出金额。 -/
theorem reducedRateAmount_same_average_examples :
    reducedRateAmount.expected .established 60 100 200 = some 150 ∧
      reducedRateAmount.expected .negated 60 100 200 = some 200 ∧
      reducedRateAmount.expected .undetermined 60 100 200 = none := by
  decide +kernel

/-- 申报期限结果（第18条、第19条第1款）：期限天数与起算锚点
分开返回。按季申报自季度终了之日起十五日内，已适用按次
申报自纳税义务发生之日起十五日内；路径未定时锚点未定，
但两条路径的期限天数均为十五日，不因路径未定而消失。 -/
@[legal_model] structure FilingDeadlineResult where
  days : Nat
  anchorQuarterEnd : FactStatus
  anchorObligationDay : FactStatus

/-- 申报缴纳方式与期限（第18条、第19条第1款）：环境保护税
按月计算、按季申报缴纳；不能按固定期限计算缴纳的，可以
按次申报缴纳。「可以按次」是许可而非无条件义务：不能按
固定期限只打开按次路径，须另有「已适用按次申报」成立，
第19条按次期限（自纳税义务发生之日起十五日内）才适用。
故两入参分列：能否按固定期限计算缴纳、是否已适用按次
申报。能按固定期限时按季锚点成立、按次锚点被否定；不能
按固定期限且已适用按次时按次锚点成立；不能按固定期限但
尚未适用按次时按次锚点未定或被否定，不径推按次义务。 -/
@[legal_model] def filingDeadline :
    LegalModel (FactStatus → FactStatus → FilingDeadlineResult) :=
  ⟨{ source := ⟨⟨.registered "cn_05_049", "2025-10-28", 18, "1"⟩,
        "环境保护税按月计算，按季申报缴纳。不能按固定期限计算缴纳的，可以按次申报缴纳。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_05_049", "2025-10-28", 19, "1"⟩,
          "纳税人按季申报缴纳的，应当自季度终了之日起十五日内，向税务机关办理纳税申报并缴纳税款。纳税人按次申报缴纳的，应当自纳税义务发生之日起十五日内，向税务机关办理纳税申报并缴纳税款。"⟩,
         .relatedProvision, "按季与已适用按次申报均为十五日期限，起算锚点不同。"⟩]
     methods := [.literal]
     conclusion := "能按固定期限计算缴纳的按季申报、自季度终了之日起十五日内申报缴纳；不能按固定期限且已适用按次申报的，自纳税义务发生之日起十五日内申报缴纳；仅不能按固定期限而未适用按次申报的，不径推按次申报义务与起算锚点。"
     scopeNote := "能否按固定期限计算缴纳、是否已适用按次申报均由外部核定；「可以按次申报缴纳」为许可路径，触发条件与已适用状态分列。十五日的具体到期日历计算（含节假日顺延）不在本条内，另按税收征收管理法核定。"
     externalFacts := ["能否按固定期限计算缴纳",
       "是否已适用按次申报缴纳"] },
   fun fixedPeriod perOccurrenceApplicable =>
     ⟨15, fixedPeriod,
       fixedPeriod.not.and perOccurrenceApplicable⟩⟩

theorem filingDeadline_days_always (fixedPeriod
    perOccurrenceApplicable : FactStatus) :
    (filingDeadline.expected fixedPeriod
      perOccurrenceApplicable).days = 15 := by
  cases fixedPeriod <;> cases perOccurrenceApplicable <;> rfl

theorem filingDeadline_quarterly_anchor
    (perOccurrenceApplicable : FactStatus) :
    (filingDeadline.expected .established
        perOccurrenceApplicable).anchorQuarterEnd = .established ∧
      (filingDeadline.expected .established
        perOccurrenceApplicable).anchorObligationDay = .negated := by
  cases perOccurrenceApplicable <;> exact ⟨rfl, rfl⟩

theorem filingDeadline_perOccurrence_anchor :
    (filingDeadline.expected .negated .established).anchorQuarterEnd =
        .negated ∧
      (filingDeadline.expected .negated
        .established).anchorObligationDay = .established := by
  exact ⟨rfl, rfl⟩

theorem filingDeadline_cannot_fixed_alone_not_perOccurrence :
    (filingDeadline.expected .negated
        .undetermined).anchorObligationDay = .undetermined ∧
      (filingDeadline.expected .negated
        .negated).anchorObligationDay = .negated ∧
      (filingDeadline.expected .negated .undetermined).days = 15 := by
  exact ⟨rfl, rfl, rfl⟩

theorem filingDeadline_undetermined_route
    (perOccurrenceApplicable : FactStatus) :
    (filingDeadline.expected .undetermined
        perOccurrenceApplicable).anchorQuarterEnd = .undetermined ∧
      (filingDeadline.expected .undetermined
        perOccurrenceApplicable).days = 15 := by
  cases perOccurrenceApplicable <;> exact ⟨rfl, rfl⟩

/-! ## 回归断言 -/

example : pollutionEquivalent.expected 10 4 = some (5 / 2) := by
  decide +kernel
example : pollutionEquivalent.expected 10 0 = none := by decide +kernel
example : reducedRateAmount.expected .established 69 100 200 = some 150 := by
  decide +kernel
example : reducedRateAmount.expected .established 70 100 200 = some 200 := by
  decide +kernel
example : reducedRateAmount.expected .established 49 100 200 = none := by
  decide +kernel
example : reducedRateAmount.expected .established 50 100 200 = some 150 := by
  decide +kernel
example : rankedItemLimit.expected .established = some 5 := rfl

end CnLaw.Semantics.Economic.Taxation.EnvironmentalTaxBaseAndFiling
