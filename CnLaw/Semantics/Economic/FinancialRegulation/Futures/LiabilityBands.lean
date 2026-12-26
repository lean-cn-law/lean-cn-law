import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《中华人民共和国期货和衍生品法》法律责任：罚款区间与民事赔偿优先

本文件核验第 125、126、127、128、129、132、135、144 条的罚款区间与第 154 条的
民事赔偿责任优先。金额以人民币元为整数输入，违法所得作“收入”项输入。

统一口径：
* “违法所得一倍以上十倍以下”在违法所得达到门槛时给出区间 (income, 10·income)；
* “没有违法所得或者违法所得不足 X 万元”按原文采用“不足”（严格小于）门槛，
  此时改用固定区间；
* 固定区间含端点；
* 各条对“直接负责的主管人员和其他直接责任人员”的罚款另列固定区间。

本文件不判断违法行为是否成立、违法所得如何计算、是否“情节严重”以及是否
并处罚款与没收；这些事实由执法与司法程序核定后代入。
-/

namespace CnLaw.Semantics.FuturesDerivatives.LiabilityBands

open CnLaw

@[legal_auxiliary "法定罚款区间的共用计算：所得低于门槛时用固定区间，达到门槛时用一倍至十倍区间"]
def bandCore (threshold lo hi income : Nat) : Nat × Nat :=
  if income < threshold then (lo, hi) else (income, 10 * income)

@[legal_auxiliary "一倍至十倍区间在门槛处连续：固定区间的上限等于门槛的十倍"]
theorem band_continuous (threshold : Nat) (income : Nat) :
    bandCore threshold threshold (10 * threshold) threshold = (threshold, 10 * threshold) ∧
      bandCore threshold threshold (10 * threshold) (threshold + 1) =
        (threshold + 1, 10 * (threshold + 1)) := by
  simp [bandCore]

/-- 责任人员固定罚款区间的资格门槛：`true` 表示外部已认定该人属于直接负责的
主管人员或其他直接责任人员，返回法定固定区间；`false` 表示该身份资格尚未认定，
本项罚款不适用，返回 `none`。 -/
@[legal_auxiliary "责任人员固定罚款区间只在身份资格已认定时适用；未认定时不适用"]
def personnelBand (qualified : Bool) (lo hi : Nat) : Option (Nat × Nat) :=
  if qualified then some (lo, hi) else none

/-- 拟罚金额是否落在模型给出的罚款区间内；`none` 表示该罚款不适用，因而任何金额都不被涵盖。 -/
@[legal_auxiliary "核对拟罚金额是否被法定罚款区间涵盖；Option 表示责任人员罚款是否适用"]
def fineCovers : Option (Nat × Nat) → Nat → Prop
  | some band, amount => band.1 ≤ amount ∧ amount ≤ band.2
  | none, _ => False

@[legal_source] def art125p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 125, "1"⟩
  quotation := "违反本法第十二条的规定，操纵期货市场或者衍生品市场的，责令改正，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足一百万元的，处以一百万元以上一千万元以下的罚款。单位操纵市场的，还应当对直接负责的主管人员和其他直接责任人员给予警告，并处以五十万元以上五百万元以下的罚款。"

@[legal_model] def moduleJudgments (income : Nat) : Nat × Nat :=
  bandCore 1000000 1000000 10000000 income

@[legal_model] def statuteModel : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art125p1, methods := [.literal],
     conclusion := "操纵市场：违法所得达到一百万元的，处一倍以上十倍以下罚款；没有违法所得或者不足一百万元的，处一百万元以上一千万元以下罚款。",
     scopeNote := "只计算单位操纵市场的公司罚款区间；不判断操纵行为是否成立，也不计单位责任人员五十万元至五百万元区间（另项核验）。",
     externalFacts := ["违法所得数额（元）与是否构成操纵市场。"] },
   moduleJudgments⟩

/-- 单位操纵市场时直接负责的主管人员和其他直接责任人员的固定罚款区间。
布尔输入表示其责任人员身份资格是否已认定。 -/
@[legal_model] def art125PersonnelModel : LegalModel (Bool → Option (Nat × Nat)) :=
  ⟨{ source := art125p1, methods := [.literal],
     conclusion := "单位操纵市场的，对直接负责的主管人员和其他直接责任人员并处五十万元以上五百万元以下罚款。",
     scopeNote := "只记录责任人员固定罚款区间（不含警告）。Bool 表示身份资格是否已认定：true（已认定属于直接负责的主管人员或其他直接责任人员）时返回 some (500000, 5000000)，false（未认定）时返回 none，本项罚款不适用；不判断身份认定是否成立。",
     externalFacts := ["单位操纵市场且相关人员属于直接负责的主管人员或其他直接责任人员。"] },
   fun qualified => personnelBand qualified 500000 5000000⟩

theorem art125_below_threshold (income : Nat) (h : income < 1000000) :
    statuteModel.expected income = (1000000, 10000000) := by
  simp [statuteModel, moduleJudgments, bandCore, h]

theorem art125_at_threshold :
    statuteModel.expected 1000000 = (1000000, 10000000) := by
  simp [statuteModel, moduleJudgments, bandCore]

theorem art125_above_threshold (income : Nat) (h : 1000000 ≤ income) :
    statuteModel.expected income = (income, 10 * income) := by
  simp [statuteModel, moduleJudgments, bandCore]
  omega

theorem art125_no_income_floor :
    statuteModel.expected 0 = (1000000, 10000000) := by
  simp [statuteModel, moduleJudgments, bandCore]

theorem art125_ordered (income : Nat) :
    (statuteModel.expected income).1 ≤ (statuteModel.expected income).2 := by
  simp only [statuteModel, moduleJudgments, bandCore]
  split <;> omega

theorem art125_personnel_band :
    art125PersonnelModel.expected true = some (500000, 5000000) := by
  simp [art125PersonnelModel, personnelBand]

theorem art125_personnel_not_established :
    art125PersonnelModel.expected false = none := by
  simp [art125PersonnelModel, personnelBand]

@[legal_source] def art126p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 126, "1"⟩
  quotation := "违反本法第十三条的规定从事内幕交易的，责令改正，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足五十万元的，处以五十万元以上五百万元以下的罚款。单位从事内幕交易的，还应当对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款。"

@[legal_model] def art126Judgments (income : Nat) : Nat × Nat :=
  bandCore 500000 500000 5000000 income

@[legal_model] def art126Model : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art126p1, methods := [.literal],
     conclusion := "内幕交易：违法所得达到五十万元的，处一倍以上十倍以下罚款；没有违法所得或者不足五十万元的，处五十万元以上五百万元以下罚款。",
     scopeNote := "只计算公司罚款区间，不判断内幕交易是否成立，也不计第二款、第三款关于从重与民事赔偿的规定。",
     externalFacts := ["违法所得数额（元）与是否构成内幕交易。"] },
   art126Judgments⟩

@[legal_model] def art126PersonnelModel : LegalModel (Bool → Option (Nat × Nat)) :=
  ⟨{ source := art126p1, methods := [.literal],
     conclusion := "单位从事内幕交易的，对直接负责的主管人员和其他直接责任人员并处二十万元以上二百万元以下罚款。",
     scopeNote := "只记录责任人员固定罚款区间（不含警告）。Bool 表示身份资格是否已认定：true（已认定属于直接负责的主管人员或其他直接责任人员）时返回 some (200000, 2000000)，false（未认定）时返回 none，本项罚款不适用；不判断身份认定是否成立。",
     externalFacts := ["单位内幕交易且相关人员属于直接负责的主管人员或其他直接责任人员。"] },
   fun qualified => personnelBand qualified 200000 2000000⟩

theorem art126_below_threshold (income : Nat) (h : income < 500000) :
    art126Model.expected income = (500000, 5000000) := by
  simp [art126Model, art126Judgments, bandCore, h]

theorem art126_at_threshold :
    art126Model.expected 500000 = (500000, 5000000) := by
  simp [art126Model, art126Judgments, bandCore]

theorem art126_above_threshold (income : Nat) (h : 500000 ≤ income) :
    art126Model.expected income = (income, 10 * income) := by
  simp [art126Model, art126Judgments, bandCore]
  omega

theorem art126_no_income_floor :
    art126Model.expected 0 = (500000, 5000000) := by
  simp [art126Model, art126Judgments, bandCore]

theorem art126_ordered (income : Nat) :
    (art126Model.expected income).1 ≤ (art126Model.expected income).2 := by
  simp only [art126Model, art126Judgments, bandCore]
  split <;> omega

theorem art126_personnel_band :
    art126PersonnelModel.expected true = some (200000, 2000000) := by
  simp [art126PersonnelModel, personnelBand]

theorem art126_personnel_not_established :
    art126PersonnelModel.expected false = none := by
  simp [art126PersonnelModel, personnelBand]

@[legal_source] def art127p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 127, "1"⟩
  quotation := "违反本法第十六条第一款、第三款的规定，编造、传播虚假信息或者误导性信息，扰乱期货市场、衍生品市场的，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足二十万元的，处以二十万元以上二百万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款。"

@[legal_model] def art127Judgments (income : Nat) : Nat × Nat :=
  bandCore 200000 200000 2000000 income

@[legal_model] def art127Model : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art127p1, methods := [.literal],
     conclusion := "编造、传播虚假信息或者误导性信息：违法所得达到二十万元的，处一倍以上十倍以下罚款；没有违法所得或者不足二十万元的，处二十万元以上二百万元以下罚款。",
     scopeNote := "只计算本条第一款公司的罚款区间，不读取也不涵盖直接负责的主管人员和其他直接责任人员的罚款区间（责任人员罚幅由 art127PersonnelModel 单独核验）；不判断信息是否虚假、是否扰乱市场。",
     externalFacts := ["违法所得数额（元）与违法行为是否成立。"] },
   art127Judgments⟩

@[legal_model] def art127PersonnelModel : LegalModel (Bool → Option (Nat × Nat)) :=
  ⟨{ source := art127p1, methods := [.literal],
     conclusion := "对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下罚款。",
     scopeNote := "只记录责任人员固定罚款区间（不含警告）。Bool 表示身份资格是否已认定：true（已认定属于直接负责的主管人员或其他直接责任人员）时返回 some (100000, 1000000)，false（未认定）时返回 none，本项罚款不适用；不判断身份认定是否成立。",
     externalFacts := ["相关人员属于直接负责的主管人员或其他直接责任人员。"] },
   fun qualified => personnelBand qualified 100000 1000000⟩

theorem art127_below_threshold (income : Nat) (h : income < 200000) :
    art127Model.expected income = (200000, 2000000) := by
  simp [art127Model, art127Judgments, bandCore, h]

theorem art127_at_threshold :
    art127Model.expected 200000 = (200000, 2000000) := by
  simp [art127Model, art127Judgments, bandCore]

theorem art127_above_threshold (income : Nat) (h : 200000 ≤ income) :
    art127Model.expected income = (income, 10 * income) := by
  simp [art127Model, art127Judgments, bandCore]
  omega

theorem art127_no_income_floor :
    art127Model.expected 0 = (200000, 2000000) := by
  simp [art127Model, art127Judgments, bandCore]

theorem art127_ordered (income : Nat) :
    (art127Model.expected income).1 ≤ (art127Model.expected income).2 := by
  simp only [art127Model, art127Judgments, bandCore]
  split <;> omega

/-- 第 127 条第 1 款个人罚款入口：责任人员身份资格已认定时，两端精确为
100000 元与 1000000 元。 -/
theorem art127_personnel_band :
    art127PersonnelModel.expected true = some (100000, 1000000) := by
  simp [art127PersonnelModel, personnelBand]

theorem art127_personnel_lower_endpoint :
    (art127PersonnelModel.expected true).map Prod.fst = some 100000 := by
  simp [art127PersonnelModel, personnelBand]

theorem art127_personnel_upper_endpoint :
    (art127PersonnelModel.expected true).map Prod.snd = some 1000000 := by
  simp [art127PersonnelModel, personnelBand]

theorem art127_personnel_not_established :
    art127PersonnelModel.expected false = none := by
  simp [art127PersonnelModel, personnelBand]

/-- 同一事件：单位违法所得 300000 元，责任人员身份已认定。单位罚款为
(300000, 3000000)，个人罚款为 some (100000, 1000000)，两项后果分别读取各自模型。 -/
theorem art127_same_event_both_subjects :
    art127Model.expected 300000 = (300000, 3000000) ∧
      art127PersonnelModel.expected true = some (100000, 1000000) := by
  exact ⟨by simp [art127Model, art127Judgments, bandCore], art127_personnel_band⟩

/-- 交叉复验之一：拟罚 150000 元只落入责任人员区间，不落入同一事件单位区间。 -/
theorem art127_same_event_150000 :
    fineCovers (art127PersonnelModel.expected true) 150000 ∧
      ¬ fineCovers (some (art127Model.expected 300000)) 150000 := by
  simp [fineCovers, art127PersonnelModel, art127Judgments, art127Model, personnelBand, bandCore]

/-- 交叉复验之二：拟罚 1500000 元只落入同一事件单位区间，不落入责任人员区间。 -/
theorem art127_same_event_1500000 :
    fineCovers (some (art127Model.expected 300000)) 1500000 ∧
      ¬ fineCovers (art127PersonnelModel.expected true) 1500000 := by
  simp [fineCovers, art127PersonnelModel, art127Judgments, art127Model, personnelBand, bandCore]

/-- 反误接复验：若把个人罚款误接到同款单位低档 (200000, 2000000)，150000 元会被
错排、1500000 元会被错收；实际个人入口的区间恰好给出相反结论。 -/
theorem art127_personnel_not_low_tier_band :
    art127PersonnelModel.expected true = some (100000, 1000000) ∧
      fineCovers (art127PersonnelModel.expected true) 150000 ∧
      ¬ fineCovers (art127PersonnelModel.expected true) 1500000 ∧
      ¬ fineCovers (some (200000, 2000000)) 150000 ∧
      fineCovers (some (200000, 2000000)) 1500000 := by
  simp [fineCovers, art127PersonnelModel, personnelBand]

@[legal_source] def art127p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 127, "2"⟩
  quotation := "违反本法第十六条第二款的规定，在期货交易、衍生品交易活动中作出虚假陈述或者信息误导的，责令改正，处以二十万元以上二百万元以下的罚款；属于国家工作人员的，还应当依法给予处分。"

@[legal_model] def art127p2Model : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art127p2, methods := [.literal],
     conclusion := "在期货交易、衍生品交易活动中作出虚假陈述或者信息误导的，处二十万元以上二百万元以下罚款，不按违法所得倍数计算。",
     scopeNote := "只记录固定罚款区间，不判断虚假陈述或信息误导是否成立，也不判断国家工作人员处分。",
     externalFacts := ["违法行为是否属于本条第二款情形。"] },
   fun _ => (200000, 2000000)⟩

theorem art127p2_fixed_band (income : Nat) :
    art127p2Model.expected income = (200000, 2000000) := by
  simp [art127p2Model]

theorem art127p2_income_irrelevant (income other : Nat) :
    art127p2Model.expected income = art127p2Model.expected other := by
  simp [art127p2Model]

@[legal_source] def art127p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 127, "3"⟩
  quotation := "传播媒介及其从事期货市场、衍生品市场信息报道的工作人员违反本法第十六条第三款的规定，从事与其工作职责发生利益冲突的期货交易、衍生品交易的，没收违法所得，并处以违法所得一倍以下的罚款，没有违法所得或者违法所得不足十万元的，处以十万元以下的罚款。"

@[legal_model] def art127p3Judgments (income : Nat) : Nat × Nat :=
  if income < 100000 then (0, 100000) else (0, income)

@[legal_model] def art127p3Model : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art127p3, methods := [.literal],
     conclusion := "传播媒介及其信息报道工作人员从事利益冲突交易的，处违法所得一倍以下罚款；没有违法所得或者不足十万元的，处十万元以下罚款，罚款下限为零而非十万元。",
     scopeNote := "只记录罚款上限区间；不判断利益冲突是否成立，也不计没收违法所得。",
     externalFacts := ["违法所得数额（元）。"] },
   art127p3Judgments⟩

theorem art127p3_below_tenwan (income : Nat) (h : income < 100000) :
    art127p3Model.expected income = (0, 100000) := by
  simp [art127p3Model, art127p3Judgments, h]

theorem art127p3_above_tenwan (income : Nat) (h : 100000 ≤ income) :
    art127p3Model.expected income = (0, income) := by
  have hn : ¬ income < 100000 := by omega
  simp [art127p3Model, art127p3Judgments, hn]

theorem art127p3_zero_income_max_tenwan :
    art127p3Model.expected 0 = (0, 100000) := by
  simp [art127p3Model, art127p3Judgments]

theorem art127p3_upper_not_below_income (income : Nat) :
    (art127p3Model.expected income).2 ≤ max income 100000 := by
  simp only [art127p3Model, art127p3Judgments]
  split <;> omega

@[legal_source] def art128 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 128, "1"⟩
  quotation := "违反本法第十八条第二款的规定，出借自己的期货账户或者借用他人的期货账户从事期货交易的，责令改正，给予警告，可以处五十万元以下的罚款。"

@[legal_model] def art128Judgments (impose : Bool) : Option (Nat × Nat) :=
  if impose then some (0, 500000) else none

@[legal_model] def art128Model : LegalModel (Bool → Option (Nat × Nat)) :=
  ⟨{ source := art128, methods := [.literal],
     conclusion := "出借或者借用期货账户从事期货交易的，责令改正、给予警告，可以处五十万元以下罚款；罚款为裁量事项，罚款区间下限为零。",
     scopeNote := "只记录裁量罚款的区间与是否罚款的选择，不判断出借、借用行为是否成立，也不判断警告与责令改正。",
     externalFacts := ["是否决定并处罚款。"] },
   art128Judgments⟩

theorem art128_fine_optional (impose : Bool) :
    art128Model.expected impose = (if impose then some (0, 500000) else none) := by
  simp [art128Model, art128Judgments]

theorem art128_no_fine_choice : art128Model.expected false = none := by
  simp [art128Model, art128Judgments]

theorem art128_fine_range : art128Model.expected true = some (0, 500000) := by
  simp [art128Model, art128Judgments]

@[legal_source] def art129 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 129, "1"⟩
  quotation := "违反本法第二十一条的规定，采取程序化交易影响期货交易场所系统安全或者正常交易秩序的，责令改正，并处以五十万元以上五百万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款。"

@[legal_model] def art129Model : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art129, methods := [.literal],
     conclusion := "程序化交易影响期货交易场所系统安全或者正常交易秩序的，处五十万元以上五百万元以下罚款；直接负责的主管人员和其他直接责任人员处十万元以上一百万元以下罚款。",
     scopeNote := "只记录固定罚款区间，不判断程序化交易是否影响系统安全或正常交易秩序。",
     externalFacts := ["违法行为是否成立及责任人员身份。"] },
   fun _ => (500000, 5000000)⟩

@[legal_model] def art129PersonnelModel : LegalModel (Bool → Option (Nat × Nat)) :=
  ⟨{ source := art129, methods := [.literal],
     conclusion := "对直接负责的主管人员和其他直接责任人员并处十万元以上一百万元以下罚款。",
     scopeNote := "只记录责任人员固定罚款区间（不含警告）。Bool 表示身份资格是否已认定：true（已认定属于直接负责的主管人员或其他直接责任人员）时返回 some (100000, 1000000)，false（未认定）时返回 none，本项罚款不适用；不判断身份认定是否成立。",
     externalFacts := ["相关人员属于直接负责的主管人员或其他直接责任人员。"] },
   fun qualified => personnelBand qualified 100000 1000000⟩

theorem art129_fixed_band (x : Nat) : art129Model.expected x = (500000, 5000000) := by
  simp [art129Model]

theorem art129_ordered : (art129Model.expected 0).1 ≤ (art129Model.expected 0).2 := by
  simp [art129Model]

theorem art129_personnel_band :
    art129PersonnelModel.expected true = some (100000, 1000000) := by
  simp [art129PersonnelModel, personnelBand]

theorem art129_personnel_not_established :
    art129PersonnelModel.expected false = none := by
  simp [art129PersonnelModel, personnelBand]

@[legal_source] def art132 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 132, "1"⟩
  quotation := "非法设立期货公司，或者未经核准从事相关期货业务的，予以取缔，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足一百万元的，处以一百万元以上一千万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款。"

@[legal_model] def art132Judgments (income : Nat) : Nat × Nat :=
  bandCore 1000000 1000000 10000000 income

@[legal_model] def art132Model : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art132, methods := [.literal],
     conclusion := "非法设立期货公司或者未经核准从事相关期货业务的：违法所得达到一百万元的，处一倍以上十倍以下罚款；没有违法所得或者不足一百万元的，处一百万元以上一千万元以下罚款。",
     scopeNote := "只计算罚款区间，不判断非法设立或未经核准经营行为是否成立，也不判断取缔与责任人员罚款。",
     externalFacts := ["违法所得数额（元）与违法行为是否成立。"] },
   art132Judgments⟩

@[legal_model] def art132PersonnelModel : LegalModel (Bool → Option (Nat × Nat)) :=
  ⟨{ source := art132, methods := [.literal],
     conclusion := "对直接负责的主管人员和其他直接责任人员并处二十万元以上二百万元以下罚款。",
     scopeNote := "只记录责任人员固定罚款区间（不含警告）。Bool 表示身份资格是否已认定：true（已认定属于直接负责的主管人员或其他直接责任人员）时返回 some (200000, 2000000)，false（未认定）时返回 none，本项罚款不适用；不判断身份认定是否成立。",
     externalFacts := ["相关人员属于直接负责的主管人员或其他直接责任人员。"] },
   fun qualified => personnelBand qualified 200000 2000000⟩

theorem art132_below_threshold (income : Nat) (h : income < 1000000) :
    art132Model.expected income = (1000000, 10000000) := by
  simp [art132Model, art132Judgments, bandCore, h]

theorem art132_at_threshold :
    art132Model.expected 1000000 = (1000000, 10000000) := by
  simp [art132Model, art132Judgments, bandCore]

theorem art132_above_threshold (income : Nat) (h : 1000000 ≤ income) :
    art132Model.expected income = (income, 10 * income) := by
  simp [art132Model, art132Judgments, bandCore]
  omega

theorem art132_no_income_floor :
    art132Model.expected 0 = (1000000, 10000000) := by
  simp [art132Model, art132Judgments, bandCore]

theorem art132_ordered (income : Nat) :
    (art132Model.expected income).1 ≤ (art132Model.expected income).2 := by
  simp only [art132Model, art132Judgments, bandCore]
  split <;> omega

theorem art132_personnel_band :
    art132PersonnelModel.expected true = some (200000, 2000000) := by
  simp [art132PersonnelModel, personnelBand]

theorem art132_personnel_not_established :
    art132PersonnelModel.expected false = none := by
  simp [art132PersonnelModel, personnelBand]

@[legal_source] def art135 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 135, "1"⟩
  quotation := "期货经营机构违反本法第五十条交易者适当性管理规定，或者违反本法第六十六条规定从事经纪业务接受交易者全权委托，或者有第七十八条损害交易者利益行为的，责令改正，给予警告，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足五十万元的，处以五十万元以上五百万元以下的罚款；情节严重的，吊销相关业务许可。对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款。"

@[legal_model] def art135Judgments (income : Nat) : Nat × Nat :=
  bandCore 500000 500000 5000000 income

@[legal_model] def art135Model : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art135, methods := [.literal],
     conclusion := "违反适当性管理、接受全权委托或者有第七十八条行为：违法所得达到五十万元的，处一倍以上十倍以下罚款；没有违法所得或者不足五十万元的，处五十万元以上五百万元以下罚款。",
     scopeNote := "只计算罚款区间，不判断违反的是哪一项以及是否情节严重吊销许可，也不判断民事责任。",
     externalFacts := ["违法所得数额（元）与违法行为是否成立。"] },
   art135Judgments⟩

@[legal_model] def art135PersonnelModel : LegalModel (Bool → Option (Nat × Nat)) :=
  ⟨{ source := art135, methods := [.literal],
     conclusion := "对直接负责的主管人员和其他直接责任人员并处二十万元以上二百万元以下罚款。",
     scopeNote := "只记录责任人员固定罚款区间（不含警告）。Bool 表示身份资格是否已认定：true（已认定属于直接负责的主管人员或其他直接责任人员）时返回 some (200000, 2000000)，false（未认定）时返回 none，本项罚款不适用；不判断身份认定是否成立。",
     externalFacts := ["相关人员属于直接负责的主管人员或其他直接责任人员。"] },
   fun qualified => personnelBand qualified 200000 2000000⟩

theorem art135_below_threshold (income : Nat) (h : income < 500000) :
    art135Model.expected income = (500000, 5000000) := by
  simp [art135Model, art135Judgments, bandCore, h]

theorem art135_at_threshold :
    art135Model.expected 500000 = (500000, 5000000) := by
  simp [art135Model, art135Judgments, bandCore]

theorem art135_above_threshold (income : Nat) (h : 500000 ≤ income) :
    art135Model.expected income = (income, 10 * income) := by
  simp [art135Model, art135Judgments, bandCore]
  omega

theorem art135_no_income_floor :
    art135Model.expected 0 = (500000, 5000000) := by
  simp [art135Model, art135Judgments, bandCore]

theorem art135_ordered (income : Nat) :
    (art135Model.expected income).1 ≤ (art135Model.expected income).2 := by
  simp only [art135Model, art135Judgments, bandCore]
  split <;> omega

theorem art135_personnel_band :
    art135PersonnelModel.expected true = some (200000, 2000000) := by
  simp [art135PersonnelModel, personnelBand]

theorem art135_personnel_not_established :
    art135PersonnelModel.expected false = none := by
  simp [art135PersonnelModel, personnelBand]

@[legal_source] def art144 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 144, "1"⟩
  quotation := "违反本法第一百一十七条的规定，期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等未按照规定妥善保存与业务经营相关的资料和信息的，责令改正，给予警告，并处以十万元以上一百万元以下的罚款；泄露、隐匿、伪造、篡改或者毁损有关文件资料的，责令改正，给予警告，并处以二十万元以上二百万元以下的罚款；情节严重的，处以五十万元以上五百万元以下的罚款，并暂停、吊销相关业务许可或者禁止从事相关业务。对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款。"

/-- 第 144 条三档：0 = 未妥善保存，1 = 泄露、隐匿、伪造、篡改、毁损，2 = 情节严重。 -/
@[legal_model] def art144Judgments (tier : Nat) : Nat × Nat :=
  if tier = 0 then (100000, 1000000)
  else if tier = 1 then (200000, 2000000)
  else if tier = 2 then (500000, 5000000)
  else (0, 0)

@[legal_model] def art144Model : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art144, methods := [.literal],
     conclusion := "未按规定妥善保存资料的，处十万元以上一百万元以下罚款；泄露、隐匿、伪造、篡改、毁损的，处二十万元以上二百万元以下罚款；情节严重的，处五十万元以上五百万元以下罚款。三档区间逐档提高。",
     scopeNote := "只按三档记录罚款区间，不判断行为属于哪一档、是否情节严重及暂停、吊销、禁止从业。",
     assumptions := ["档位 0、1、2 分别对应本段前三个分号层次，其他输入不在模型适用域。"],
     externalFacts := ["行为所属档次。"] },
   art144Judgments⟩

theorem art144_tier0_band : art144Model.expected 0 = (100000, 1000000) := by
  simp [art144Model, art144Judgments]

theorem art144_tier1_band : art144Model.expected 1 = (200000, 2000000) := by
  simp [art144Model, art144Judgments]

theorem art144_tier2_band : art144Model.expected 2 = (500000, 5000000) := by
  simp [art144Model, art144Judgments]

theorem art144_bands_ascending :
    (art144Model.expected 0).1 ≤ (art144Model.expected 1).1 ∧
      (art144Model.expected 1).1 ≤ (art144Model.expected 2).1 ∧
      (art144Model.expected 0).2 ≤ (art144Model.expected 1).2 ∧
      (art144Model.expected 1).2 ≤ (art144Model.expected 2).2 := by
  simp [art144Model, art144Judgments]

@[legal_source] def art154 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_023", "2022-04-20", 154, "1"⟩
  quotation := "违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金、违法所得，违法行为人的财产不足以支付的，优先用于承担民事赔偿责任。"

/-- 用不足的财产先承担民事赔偿，再支付罚款、罚金、违法所得等。 -/
@[legal_auxiliary "先用财产承担民事赔偿的截断计算"]
def civilFirst (assets civil : Nat) : Nat :=
  if assets ≤ civil then assets else civil

@[legal_model] structure LiabilityFacts where
  assets : Nat
  civilCompensation : Nat
  finesAndConfiscation : Nat
  deriving DecidableEq

/-- 返回（民事赔偿实付，罚款罚金等实付，剩余财产）。 -/
@[legal_model] def priorityJudgments (l : LiabilityFacts) : Nat × Nat × Nat :=
  let a := civilFirst l.assets l.civilCompensation
  let remaining := l.assets - a
  let b := civilFirst remaining l.finesAndConfiscation
  (a, b, remaining - b)

@[legal_model] def priorityModel : LegalModel (LiabilityFacts → Nat × Nat × Nat) :=
  ⟨{ source := art154, methods := [.literal],
     conclusion := "违法行为人的财产不足以同时支付民事赔偿与罚款、罚金、违法所得的，财产优先用于承担民事赔偿责任，其余再用于其他支付。",
     scopeNote := "只刻画民事赔偿相对于罚款、罚金、违法所得的受偿顺位；不判断各类债权金额如何确定与其他债权人的顺位。",
     externalFacts := ["可供执行财产、民事赔偿数额、罚款罚金及违法所得数额。"] },
   priorityJudgments⟩

theorem civil_priority_when_insufficient (l : LiabilityFacts)
    (h : l.assets ≤ l.civilCompensation) :
    (priorityModel.expected l).1 = l.assets ∧ (priorityModel.expected l).2.1 = 0 := by
  simp [priorityModel, priorityJudgments, civilFirst, h]

theorem civil_paid_in_full_when_sufficient (l : LiabilityFacts)
    (h : l.civilCompensation ≤ l.assets) :
    (priorityModel.expected l).1 = l.civilCompensation := by
  simp [priorityModel, priorityJudgments, civilFirst]
  omega

theorem fines_zero_when_assets_exhausted (l : LiabilityFacts)
    (h : l.assets ≤ l.civilCompensation) :
    (priorityModel.expected l).2.1 = 0 := by
  simp [priorityModel, priorityJudgments, civilFirst, h]

theorem payment_conservation (l : LiabilityFacts) :
    let x := priorityModel.expected l
    x.1 + x.2.1 + x.2.2 = l.assets := by
  simp only [priorityModel, priorityJudgments, civilFirst]
  split <;> split <;> omega

theorem no_overpayment (l : LiabilityFacts) :
    (priorityModel.expected l).1 ≤ l.civilCompensation ∧
      (priorityModel.expected l).2.1 ≤ l.finesAndConfiscation := by
  simp only [priorityModel, priorityJudgments, civilFirst]
  split <;> split <;> omega

end CnLaw.Semantics.FuturesDerivatives.LiabilityBands
