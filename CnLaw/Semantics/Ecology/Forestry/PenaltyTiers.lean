import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国森林法》第73条、第74条、第75条、第76条、第78条、第79条、第80条、第81条、第82条 · 罚款倍数、补种倍数与处罚触发

2019年12月28日修订、2020年7月1日施行（版本键2020-07-01），
全法共84条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Ecology.S002）。

本专题只核九条：第73条擅自改变林地用途的恢复费用
三倍以下罚款、经审核同意未办建设用地审批的土地管理法
转致与临时林地两情形依照第73条第1款处罚；第74条
毁坏林木价值五倍以下罚款、毁坏林地恢复费用三倍以下
罚款、幼林地毁坏补种一倍以上三倍以下与林地污染
土壤污染防治法转致；第75条擅自移动或者毁坏森林
保护标志的恢复费用承担触发；第76条盗伐林木价值
五倍以上十倍以下罚款与补种一倍以上五倍以下、滥伐
林木价值三倍以上五倍以下罚款与补种一倍以上三倍
以下；第78条收购、加工、运输明知是非法来源林木的
价款三倍以下罚款；第79条未完成更新造林逾期未完成
的费用二倍以下罚款与处分触发；第80条拒绝、阻碍
监督检查的五万元以下罚款与情节严重停产停业整顿
裁量触发；第81条拒不恢复或者拒不补种的代为履行
费用承担触发；第82条公安机关行使列明条款行政处罚权
与治安管理处罚、刑事责任转致触发。

既有登记第77条不重证，故本专题不含该条；第70条
处分与上级处罚权、第71条侵权责任、第72条国有林业
企业事业单位处分、第83条定义、第84条施行日期不在
本专题内。第81条第1款冒号后列举情形镜像规范层未
逐项给出原文，以单一外部事实入参，待复核补齐列举项
后逐项拆分，未编造项文；第81条第2款标准制定不在
本专题结论内。

金额约定：罚款区间、林木价值、价款与恢复费用以
整数分计，档次含本数；价值、价款或者费用为负时
区间无结果，不编码为零罚款。补种株数以自然数计，
区间含本数。「可以处……以下」为裁量罚款，区间
下限为零只表示可以不处或者处至上限，不表示必然
罚款；「可以处三倍以上五倍以下」另以裁量触发字段
明示。责令停止违法行为、责令限期恢复、没收不在
本专题结论内；转致、费用承担、处分、停产停业整顿
只核触发结论。并列行为逐项独立入参，明知、逾期、
情节严重等附加事实未定时相应结论保留未定，且
不污染不依赖该事实的区间。
-/

namespace CnLaw.Semantics.Ecology.Forestry.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 补种株数区间：下限与上限，含本数。 -/
@[legal_model] structure CountRange where
  floor : Nat
  ceiling : Nat
  deriving DecidableEq, Repr

/-- 罚款区间与补种株数区间。 -/
@[legal_model] structure FineCountResult where
  fine : Option FineRange
  replant : Option CountRange
  deriving DecidableEq, Repr

/-- 罚款区间、补种株数区间与裁量触发结论。 -/
@[legal_model] structure FineCountTriggerResult where
  fine : Option FineRange
  replant : Option CountRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项罚款区间。 -/
@[legal_model] structure TwoFineResult where
  firstFine : Option FineRange
  secondFine : Option FineRange
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项转致触发结论。 -/
@[legal_model] structure TwoTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article73Paragraph1 :
    LegalModel (FactStatus → Int → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 73 "1"
        "违反本法规定，未经县级以上人民政府林业主管部门审核同意，擅自改变林地用途的，由县级以上人民政府林业主管部门责令限期恢复植被和林业生产条件，可以处恢复植被和林业生产条件所需费用三倍以下的罚款。"
     methods := [.literal]
     conclusion := "未经县级以上人民政府林业主管部门审核同意擅自改变林地用途的，可以处恢复植被和林业生产条件所需费用三倍以下的罚款，区间下限为零表示裁量可以不处。"
     scopeNote := "只核第73条第1款罚款区间；责令限期恢复植被和林业生产条件不在本结论内；恢复费用以整数分计，为负时区间无结果。"
     externalFacts := ["是否未经县级以上人民政府林业主管部门审核同意擅自改变林地用途",
       "恢复植被和林业生产条件所需费用（整数分）"] },
   fun act cost => match act with | .established => if 0 ≤ cost then some ⟨0, 3 * cost⟩ else none | _ => none⟩
theorem article73Paragraph1_established :
    article73Paragraph1.expected .established 100 = some ⟨0, 300⟩ ∧
      article73Paragraph1.expected .established 0 = some ⟨0, 0⟩ := by
  decide
theorem article73Paragraph1_gates :
    article73Paragraph1.expected .negated 100 = none ∧
      article73Paragraph1.expected .undetermined 100 = none ∧
      article73Paragraph1.expected .established (-1) = none := by
  decide
theorem article73Paragraph1_fine_characterization (act : FactStatus) (cost : Int) (range : FineRange) :
    article73Paragraph1.expected act cost = some range ↔
      act = .established ∧ 0 ≤ cost ∧ range = ⟨0, 3 * cost⟩ := by
  cases act with
  | established =>
      by_cases h : 0 ≤ cost <;> simp [article73Paragraph1, h, eq_comm]
  | negated => simp [article73Paragraph1]
  | undetermined => simp [article73Paragraph1]
theorem article73Paragraph1_fine_bounds (act : FactStatus) (cost : Int) (range : FineRange) :
    article73Paragraph1.expected act cost = some range →
      range.floor = 0 ∧ range.ceiling = 3 * cost ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article73Paragraph1_fine_characterization] at h
  obtain ⟨-, hcost, rfl⟩ := h
  exact ⟨rfl, rfl, by show (0 : Int) ≤ 3 * cost; omega⟩
@[legal_model] def article73Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 73 "2"
        "虽经县级以上人民政府林业主管部门审核同意，但未办理建设用地审批手续擅自占用林地的，依照《中华人民共和国土地管理法》的有关规定处罚。"
     methods := [.literal]
     conclusion := "虽经县级以上人民政府林业主管部门审核同意但未办理建设用地审批手续擅自占用林地的，触发依照土地管理法有关规定处罚。"
     scopeNote := "只核第73条第2款转致土地管理法触发；经审核同意、未办理建设用地审批手续、擅自占用林地为合取要件，土地管理法处罚的具体内容不在本结论内。"
     externalFacts := ["是否已经县级以上人民政府林业主管部门审核同意",
       "是否未办理建设用地审批手续",
       "是否擅自占用林地"] },
   fun approved unprocessed occupy => (approved.and unprocessed).and occupy⟩
theorem article73Paragraph2_established :
    article73Paragraph2.expected .established .established .established = .established := by
  decide
theorem article73Paragraph2_gates :
    article73Paragraph2.expected .negated .established .established = .negated ∧
      article73Paragraph2.expected .established .established .undetermined = .undetermined := by
  decide
theorem article73Paragraph2_established_iff (approved unprocessed occupy : FactStatus) :
    article73Paragraph2.expected approved unprocessed occupy = .established ↔
      approved = .established ∧ unprocessed = .established ∧ occupy = .established := by
  cases approved <;> cases unprocessed <;> cases occupy <;>
    simp [article73Paragraph2, FactStatus.and]
theorem article73Paragraph2_negated_iff (approved unprocessed occupy : FactStatus) :
    article73Paragraph2.expected approved unprocessed occupy = .negated ↔
      approved = .negated ∨ unprocessed = .negated ∨ occupy = .negated := by
  cases approved <;> cases unprocessed <;> cases occupy <;>
    simp [article73Paragraph2, FactStatus.and]
@[legal_model] def article73Paragraph3 :
    LegalModel (FactStatus → FactStatus → Int → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 73 "3"
        "在临时使用的林地上修建永久性建筑物，或者临时使用林地期满后一年内未恢复植被或者林业生产条件的，依照本条第一款规定处罚。"
     methods := [.literal]
     conclusion := "在临时使用的林地上修建永久性建筑物，或者临时使用林地期满后一年内未恢复植被或者林业生产条件的，依照第73条第1款处恢复费用三倍以下罚款。"
     scopeNote := "只核第73条第3款依照第1款的罚款区间；两类情形逐项独立入参，恢复费用以整数分计，为负时区间无结果；一年期间的起算不在本结论内。"
     externalFacts := ["是否在临时使用的林地上修建永久性建筑物",
       "是否临时使用林地期满后一年内未恢复植被或者林业生产条件",
       "恢复植被和林业生产条件所需费用（整数分）"] },
   fun building unrestored cost => match building.or unrestored with | .established => if 0 ≤ cost then some ⟨0, 3 * cost⟩ else none | _ => none⟩
theorem article73Paragraph3_established :
    article73Paragraph3.expected .established .negated 100 = some ⟨0, 300⟩ ∧
      article73Paragraph3.expected .negated .established 100 = some ⟨0, 300⟩ := by
  decide
theorem article73Paragraph3_gates :
    article73Paragraph3.expected .negated .negated 100 = none ∧
      article73Paragraph3.expected .undetermined .negated 100 = none ∧
      article73Paragraph3.expected .established .negated (-1) = none := by
  decide
theorem article73Paragraph3_fine_characterization
    (building unrestored : FactStatus) (cost : Int) (range : FineRange) :
    article73Paragraph3.expected building unrestored cost = some range ↔
      (building = .established ∨ unrestored = .established) ∧ 0 ≤ cost ∧
        range = ⟨0, 3 * cost⟩ := by
  cases building <;> cases unrestored <;> by_cases h : 0 ≤ cost <;>
    simp [article73Paragraph3, FactStatus.or, h, eq_comm]
theorem article73Paragraph3_same_as_paragraph1 (cost : Int) :
    article73Paragraph3.expected .established .negated cost =
      article73Paragraph1.expected .established cost := by
  simp [article73Paragraph3, article73Paragraph1, FactStatus.or]
@[legal_model] def article74Paragraph1 :
    LegalModel (FactStatus → Int → FactStatus → Int → TwoFineResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 74 "1"
        "违反本法规定，进行开垦、采石、采砂、采土或者其他活动，造成林木毁坏的，由县级以上人民政府林业主管部门责令停止违法行为，限期在原地或者异地补种毁坏株数一倍以上三倍以下的树木，可以处毁坏林木价值五倍以下的罚款；造成林地毁坏的，由县级以上人民政府林业主管部门责令停止违法行为，限期恢复植被和林业生产条件，可以处恢复植被和林业生产条件所需费用三倍以下的罚款。"
     methods := [.literal]
     conclusion := "进行开垦、采石、采砂、采土或者其他活动造成林木毁坏的，可以处毁坏林木价值五倍以下罚款；造成林地毁坏的，可以处恢复植被和林业生产条件所需费用三倍以下罚款，两项区间下限为零表示裁量可以不处。"
     scopeNote := "只核第74条第1款两项罚款区间；责令停止违法行为、限期补种与限期恢复不在本结论内；林木毁坏与林地毁坏逐项独立入参，价值与费用以整数分计，为负时相应区间无结果且不污染另一区间。"
     externalFacts := ["是否进行开垦、采石、采砂、采土或者其他活动造成林木毁坏",
       "毁坏林木价值（整数分）",
       "是否进行开垦、采石、采砂、采土或者其他活动造成林地毁坏",
       "恢复植被和林业生产条件所需费用（整数分）"] },
   fun tree value land cost => ⟨match tree with | .established => if 0 ≤ value then some ⟨0, 5 * value⟩ else none | _ => none, match land with | .established => if 0 ≤ cost then some ⟨0, 3 * cost⟩ else none | _ => none⟩⟩
theorem article74Paragraph1_established :
    (article74Paragraph1.expected .established 100 .established 100).firstFine = some ⟨0, 500⟩ ∧
      (article74Paragraph1.expected .established 100 .established 100).secondFine = some ⟨0, 300⟩ := by
  decide
theorem article74Paragraph1_gates :
    (article74Paragraph1.expected .negated 100 .established 100).firstFine = none ∧
      (article74Paragraph1.expected .negated 100 .established 100).secondFine = some ⟨0, 300⟩ ∧
      (article74Paragraph1.expected .established (-1) .established 100).secondFine = some ⟨0, 300⟩ := by
  decide
theorem article74Paragraph1_firstFine_characterization
    (tree : FactStatus) (value : Int) (land : FactStatus) (cost : Int) (range : FineRange) :
    (article74Paragraph1.expected tree value land cost).firstFine = some range ↔
      tree = .established ∧ 0 ≤ value ∧ range = ⟨0, 5 * value⟩ := by
  cases tree with
  | established => by_cases h : 0 ≤ value <;> simp [article74Paragraph1, h, eq_comm]
  | negated => simp [article74Paragraph1]
  | undetermined => simp [article74Paragraph1]
theorem article74Paragraph1_secondFine_characterization
    (tree : FactStatus) (value : Int) (land : FactStatus) (cost : Int) (range : FineRange) :
    (article74Paragraph1.expected tree value land cost).secondFine = some range ↔
      land = .established ∧ 0 ≤ cost ∧ range = ⟨0, 3 * cost⟩ := by
  cases land with
  | established => by_cases h : 0 ≤ cost <;> simp [article74Paragraph1, h, eq_comm]
  | negated => simp [article74Paragraph1]
  | undetermined => simp [article74Paragraph1]
@[legal_model] def article74Paragraph2 :
    LegalModel (FactStatus → Nat → Option CountRange) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 74 "2"
        "违反本法规定，在幼林地砍柴、毁苗、放牧造成林木毁坏的，由县级以上人民政府林业主管部门责令停止违法行为，限期在原地或者异地补种毁坏株数一倍以上三倍以下的树木。"
     methods := [.literal]
     conclusion := "在幼林地砍柴、毁苗、放牧造成林木毁坏的，限期在原地或者异地补种毁坏株数一倍以上三倍以下的树木。"
     scopeNote := "只核第74条第2款补种株数区间；责令停止违法行为不在本结论内；毁坏株数以自然数计。"
     externalFacts := ["是否在幼林地砍柴、毁苗、放牧造成林木毁坏",
       "毁坏株数"] },
   fun act count => match act with | .established => some ⟨count, 3 * count⟩ | _ => none⟩
theorem article74Paragraph2_established :
    article74Paragraph2.expected .established 10 = some ⟨10, 30⟩ ∧
      article74Paragraph2.expected .established 0 = some ⟨0, 0⟩ := by
  decide
theorem article74Paragraph2_gates :
    article74Paragraph2.expected .negated 10 = none ∧
      article74Paragraph2.expected .undetermined 10 = none := by
  decide
theorem article74Paragraph2_replant_characterization
    (act : FactStatus) (count : Nat) (range : CountRange) :
    article74Paragraph2.expected act count = some range ↔
      act = .established ∧ range = ⟨count, 3 * count⟩ := by
  cases act <;> simp [article74Paragraph2, eq_comm]
theorem article74Paragraph2_replant_bounds
    (act : FactStatus) (count : Nat) (range : CountRange) :
    article74Paragraph2.expected act count = some range →
      range.floor = count ∧ range.ceiling = 3 * count ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article74Paragraph2_replant_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by show count ≤ 3 * count; omega⟩
@[legal_model] def article74Paragraph3 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 74 "3"
        "向林地排放重金属或者其他有毒有害物质含量超标的污水、污泥，以及可能造成林地污染的清淤底泥、尾矿、矿渣等的，依照《中华人民共和国土壤污染防治法》的有关规定处罚。"
     methods := [.literal]
     conclusion := "向林地排放重金属或者其他有毒有害物质含量超标的污水、污泥，以及可能造成林地污染的清淤底泥、尾矿、矿渣等的，触发依照土壤污染防治法有关规定处罚。"
     scopeNote := "只核第74条第3款转致土壤污染防治法触发；土壤污染防治法处罚的具体内容不在本结论内。"
     externalFacts := ["是否向林地排放重金属或者其他有毒有害物质含量超标的污水、污泥，以及可能造成林地污染的清淤底泥、尾矿、矿渣等"] },
   fun discharge => discharge⟩
theorem article74Paragraph3_established :
    article74Paragraph3.expected .established = .established := by
  decide
theorem article74Paragraph3_gates :
    article74Paragraph3.expected .negated = .negated ∧
      article74Paragraph3.expected .undetermined = .undetermined := by
  decide
theorem article74Paragraph3_established_iff (discharge : FactStatus) :
    article74Paragraph3.expected discharge = .established ↔ discharge = .established := by
  cases discharge <;> simp [article74Paragraph3]
theorem article74Paragraph3_negated_iff (discharge : FactStatus) :
    article74Paragraph3.expected discharge = .negated ↔ discharge = .negated := by
  cases discharge <;> simp [article74Paragraph3]
@[legal_model] def article75 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 75 "1"
        "违反本法规定，擅自移动或者毁坏森林保护标志的，由县级以上人民政府林业主管部门恢复森林保护标志，所需费用由违法者承担。"
     methods := [.literal]
     conclusion := "擅自移动或者毁坏森林保护标志的，触发恢复森林保护标志所需费用由违法者承担。"
     scopeNote := "只核第75条恢复费用承担触发；恢复费用的数额核定不在本结论内。"
     externalFacts := ["是否擅自移动或者毁坏森林保护标志"] },
   fun act => act⟩
theorem article75_established :
    article75.expected .established = .established := by
  decide
theorem article75_gates :
    article75.expected .negated = .negated ∧
      article75.expected .undetermined = .undetermined := by
  decide
theorem article75_established_iff (act : FactStatus) :
    article75.expected act = .established ↔ act = .established := by
  cases act <;> simp [article75]
theorem article75_negated_iff (act : FactStatus) :
    article75.expected act = .negated ↔ act = .negated := by
  cases act <;> simp [article75]
@[legal_model] def article76Paragraph1 :
    LegalModel (FactStatus → Int → Nat → FineCountResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 76 "1"
        "盗伐林木的，由县级以上人民政府林业主管部门责令限期在原地或者异地补种盗伐株数一倍以上五倍以下的树木，并处盗伐林木价值五倍以上十倍以下的罚款。"
     methods := [.literal]
     conclusion := "盗伐林木的，并处盗伐林木价值五倍以上十倍以下罚款，限期补种盗伐株数一倍以上五倍以下的树木。"
     scopeNote := "只核第76条第1款罚款区间与补种株数区间；林木价值以整数分计，为负时罚款区间无结果且不污染补种区间；盗伐株数以自然数计。"
     externalFacts := ["是否盗伐林木",
       "盗伐林木价值（整数分）",
       "盗伐株数"] },
   fun act value count => ⟨match act with | .established => if 0 ≤ value then some ⟨5 * value, 10 * value⟩ else none | _ => none, match act with | .established => some ⟨count, 5 * count⟩ | _ => none⟩⟩
theorem article76Paragraph1_established :
    (article76Paragraph1.expected .established 100 10).fine = some ⟨500, 1000⟩ ∧
      (article76Paragraph1.expected .established 100 10).replant = some ⟨10, 50⟩ := by
  decide
theorem article76Paragraph1_gates :
    (article76Paragraph1.expected .negated 100 10).fine = none ∧
      (article76Paragraph1.expected .undetermined 100 10).replant = none ∧
      (article76Paragraph1.expected .established (-1) 10).fine = none ∧
      (article76Paragraph1.expected .established (-1) 10).replant = some ⟨10, 50⟩ := by
  decide
theorem article76Paragraph1_fine_characterization
    (act : FactStatus) (value : Int) (count : Nat) (range : FineRange) :
    (article76Paragraph1.expected act value count).fine = some range ↔
      act = .established ∧ 0 ≤ value ∧ range = ⟨5 * value, 10 * value⟩ := by
  cases act with
  | established => by_cases h : 0 ≤ value <;> simp [article76Paragraph1, h, eq_comm]
  | negated => simp [article76Paragraph1]
  | undetermined => simp [article76Paragraph1]
theorem article76Paragraph1_replant_characterization
    (act : FactStatus) (value : Int) (count : Nat) (range : CountRange) :
    (article76Paragraph1.expected act value count).replant = some range ↔
      act = .established ∧ range = ⟨count, 5 * count⟩ := by
  cases act <;> simp [article76Paragraph1, eq_comm]
@[legal_model] def article76Paragraph2 :
    LegalModel (FactStatus → Int → Nat → FineCountTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 76 "2"
        "滥伐林木的，由县级以上人民政府林业主管部门责令限期在原地或者异地补种滥伐株数一倍以上三倍以下的树木，可以处滥伐林木价值三倍以上五倍以下的罚款。"
     methods := [.literal]
     conclusion := "滥伐林木的，限期补种滥伐株数一倍以上三倍以下的树木，可以处滥伐林木价值三倍以上五倍以下罚款的裁量触发成立。"
     scopeNote := "只核第76条第2款罚款区间、补种株数区间与可以罚款的裁量触发；林木价值以整数分计，为负时罚款区间无结果且不污染补种区间；滥伐株数以自然数计。"
     externalFacts := ["是否滥伐林木",
       "滥伐林木价值（整数分）",
       "滥伐株数"] },
   fun act value count => ⟨match act with | .established => if 0 ≤ value then some ⟨3 * value, 5 * value⟩ else none | _ => none, match act with | .established => some ⟨count, 3 * count⟩ | _ => none, act⟩⟩
theorem article76Paragraph2_established :
    (article76Paragraph2.expected .established 100 10).fine = some ⟨300, 500⟩ ∧
      (article76Paragraph2.expected .established 100 10).replant = some ⟨10, 30⟩ ∧
      (article76Paragraph2.expected .established 100 10).trigger = .established := by
  decide
theorem article76Paragraph2_gates :
    (article76Paragraph2.expected .negated 100 10).fine = none ∧
      (article76Paragraph2.expected .undetermined 100 10).trigger = .undetermined ∧
      (article76Paragraph2.expected .established (-1) 10).replant = some ⟨10, 30⟩ := by
  decide
theorem article76Paragraph2_fine_characterization
    (act : FactStatus) (value : Int) (count : Nat) (range : FineRange) :
    (article76Paragraph2.expected act value count).fine = some range ↔
      act = .established ∧ 0 ≤ value ∧ range = ⟨3 * value, 5 * value⟩ := by
  cases act with
  | established => by_cases h : 0 ≤ value <;> simp [article76Paragraph2, h, eq_comm]
  | negated => simp [article76Paragraph2]
  | undetermined => simp [article76Paragraph2]
theorem article76Paragraph2_trigger_iff (act : FactStatus) (value : Int) (count : Nat) :
    (article76Paragraph2.expected act value count).trigger = .established ↔
      act = .established := by
  cases act <;> simp [article76Paragraph2]
theorem article76_theft_fine_above_excessive (value : Int) (hvalue : 0 < value) :
    (article76Paragraph1.expected .established value 0).fine = some ⟨5 * value, 10 * value⟩ ∧
      (article76Paragraph2.expected .established value 0).fine = some ⟨3 * value, 5 * value⟩ ∧
      5 * value = 5 * value ∧ 3 * value < 5 * value := by
  refine ⟨?_, ?_, rfl, by omega⟩ <;> simp [article76Paragraph1, article76Paragraph2, (by omega : (0 : Int) ≤ value)]
@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Int → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 78 "1"
        "违反本法规定，收购、加工、运输明知是盗伐、滥伐等非法来源的林木的，由县级以上人民政府林业主管部门责令停止违法行为，没收违法收购、加工、运输的林木或者变卖所得，可以处违法收购、加工、运输林木价款三倍以下的罚款。"
     methods := [.literal]
     conclusion := "收购、加工、运输明知是盗伐、滥伐等非法来源的林木的，可以处违法收购、加工、运输林木价款三倍以下罚款，区间下限为零表示裁量可以不处。"
     scopeNote := "只核第78条罚款区间；责令停止违法行为、没收林木或者变卖所得不在本结论内；明知与收购、加工、运输逐项独立入参，林木价款以整数分计，为负时区间无结果。"
     externalFacts := ["是否明知是盗伐、滥伐等非法来源的林木",
       "是否收购明知是盗伐、滥伐等非法来源的林木",
       "是否加工明知是盗伐、滥伐等非法来源的林木",
       "是否运输明知是盗伐、滥伐等非法来源的林木",
       "违法收购、加工、运输林木价款（整数分）"] },
   fun knowing acquire process transport price => match knowing.and ((acquire.or process).or transport) with | .established => if 0 ≤ price then some ⟨0, 3 * price⟩ else none | _ => none⟩
theorem article78_established :
    article78.expected .established .established .negated .negated 100 = some ⟨0, 300⟩ ∧
      article78.expected .established .negated .negated .established 100 = some ⟨0, 300⟩ := by
  decide
theorem article78_gates :
    article78.expected .negated .established .negated .negated 100 = none ∧
      article78.expected .undetermined .established .negated .negated 100 = none ∧
      article78.expected .established .negated .negated .negated 100 = none ∧
      article78.expected .established .established .negated .negated (-1) = none := by
  decide
theorem article78_fine_characterization
    (knowing acquire process transport : FactStatus) (price : Int) (range : FineRange) :
    article78.expected knowing acquire process transport price = some range ↔
      knowing = .established ∧
        (acquire = .established ∨ process = .established ∨ transport = .established) ∧
        0 ≤ price ∧ range = ⟨0, 3 * price⟩ := by
  cases knowing <;> cases acquire <;> cases process <;> cases transport <;>
    by_cases h : 0 ≤ price <;> simp [article78, FactStatus.and, FactStatus.or, h, eq_comm]
theorem article78_fine_bounds
    (knowing acquire process transport : FactStatus) (price : Int) (range : FineRange) :
    article78.expected knowing acquire process transport price = some range →
      range.floor = 0 ∧ range.ceiling = 3 * price ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article78_fine_characterization] at h
  obtain ⟨-, -, hprice, rfl⟩ := h
  exact ⟨rfl, rfl, by show (0 : Int) ≤ 3 * price; omega⟩
@[legal_model] def article79 :
    LegalModel (FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 79 "1"
        "违反本法规定，未完成更新造林任务的，由县级以上人民政府林业主管部门责令限期完成；逾期未完成的，可以处未完成造林任务所需费用二倍以下的罚款；对直接负责的主管人员和其他直接责任人员，依法给予处分。"
     methods := [.literal]
     conclusion := "未完成更新造林任务且逾期未完成的，可以处未完成造林任务所需费用二倍以下罚款，区间下限为零表示裁量可以不处；对直接负责的主管人员和其他直接责任人员依法给予处分的触发随未完成更新造林任务成立。"
     scopeNote := "只核第79条罚款区间与处分触发；责令限期完成不在本结论内；未完成更新造林任务与逾期未完成为合取要件，所需费用以整数分计，为负时区间无结果。"
     externalFacts := ["是否未完成更新造林任务",
       "是否逾期未完成更新造林任务",
       "未完成造林任务所需费用（整数分）"] },
   fun act overdue cost => ⟨match act.and overdue with | .established => if 0 ≤ cost then some ⟨0, 2 * cost⟩ else none | _ => none, act⟩⟩
theorem article79_established :
    (article79.expected .established .established 100).fine = some ⟨0, 200⟩ ∧
      (article79.expected .established .negated 100).trigger = .established := by
  decide
theorem article79_gates :
    (article79.expected .established .negated 100).fine = none ∧
      (article79.expected .established .undetermined 100).fine = none ∧
      (article79.expected .negated .established 100).trigger = .negated ∧
      (article79.expected .established .established (-1)).fine = none := by
  decide
theorem article79_fine_characterization
    (act overdue : FactStatus) (cost : Int) (range : FineRange) :
    (article79.expected act overdue cost).fine = some range ↔
      act = .established ∧ overdue = .established ∧ 0 ≤ cost ∧ range = ⟨0, 2 * cost⟩ := by
  cases act <;> cases overdue <;>
    by_cases h : 0 ≤ cost <;> simp [article79, FactStatus.and, h, eq_comm]
theorem article79_trigger_iff (act overdue : FactStatus) (cost : Int) :
    (article79.expected act overdue cost).trigger = .established ↔ act = .established := by
  cases act <;> cases overdue <;> simp [article79]
@[legal_model] def article80 :
    LegalModel (FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 80 "1"
        "违反本法规定，拒绝、阻碍县级以上人民政府林业主管部门依法实施监督检查的，可以处五万元以下的罚款，情节严重的，可以责令停产停业整顿。"
     methods := [.literal]
     conclusion := "拒绝、阻碍县级以上人民政府林业主管部门依法实施监督检查的，可以处五万元以下罚款，区间下限为零表示裁量可以不处；情节严重的，可以责令停产停业整顿的裁量触发成立。"
     scopeNote := "只核第80条罚款区间与停产停业整顿裁量触发；拒绝阻碍与情节严重逐项独立入参，情节严重未定不污染罚款区间。"
     externalFacts := ["是否拒绝、阻碍县级以上人民政府林业主管部门依法实施监督检查",
       "是否情节严重"] },
   fun obstruct serious => ⟨match obstruct with | .established => some ⟨0, 5000000⟩ | _ => none, obstruct.and serious⟩⟩
theorem article80_established :
    (article80.expected .established .negated).fine = some ⟨0, 5000000⟩ ∧
      (article80.expected .established .established).trigger = .established := by
  decide
theorem article80_gates :
    (article80.expected .negated .established).fine = none ∧
      (article80.expected .undetermined .established).fine = none ∧
      (article80.expected .established .undetermined).trigger = .undetermined := by
  decide
theorem article80_fine_characterization
    (obstruct serious : FactStatus) (range : FineRange) :
    (article80.expected obstruct serious).fine = some range ↔
      obstruct = .established ∧ range = ⟨0, 5000000⟩ := by
  cases obstruct <;> cases serious <;> simp [article80, FactStatus.and, eq_comm]
theorem article80_trigger_iff (obstruct serious : FactStatus) :
    (article80.expected obstruct serious).trigger = .established ↔
      obstruct = .established ∧ serious = .established := by
  cases obstruct <;> cases serious <;> simp [article80, FactStatus.and]
@[legal_model] def article81Paragraph1 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 81 "1"
        "违反本法规定，有下列情形之一的，由县级以上人民政府林业主管部门依法组织代为履行，代为履行所需费用由违法者承担:"
     methods := [.literal]
     conclusion := "有列举情形之一的，触发依法组织代为履行且代为履行所需费用由违法者承担。"
     scopeNote := "只核第81条第1款代为履行费用承担触发；列举情形以单一外部事实入参，代为履行所需费用的数额核定不在本结论内。"
     externalFacts := ["是否有第81条第1款列举情形之一"] },
   fun act => act⟩
theorem article81Paragraph1_established :
    article81Paragraph1.expected .established = .established := by
  decide
theorem article81Paragraph1_gates :
    article81Paragraph1.expected .negated = .negated ∧
      article81Paragraph1.expected .undetermined = .undetermined := by
  decide
theorem article81Paragraph1_established_iff (act : FactStatus) :
    article81Paragraph1.expected act = .established ↔ act = .established := by
  cases act <;> simp [article81Paragraph1]
theorem article81Paragraph1_negated_iff (act : FactStatus) :
    article81Paragraph1.expected act = .negated ↔ act = .negated := by
  cases act <;> simp [article81Paragraph1]
@[legal_model] def article82Paragraph1 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 82 "1"
        "公安机关按照国家有关规定，可以依法行使本法第七十四条第一款、第七十六条、第七十七条、第七十八条规定的行政处罚权。"
     methods := [.literal]
     conclusion := "按照国家有关规定，公安机关可以依法行使第74条第1款、第76条、第77条、第78条规定的行政处罚权的裁量触发成立。"
     scopeNote := "只核第82条第1款公安机关行使列明条款行政处罚权的裁量触发；国家有关规定的具体内容不在本结论内。"
     externalFacts := ["是否按照国家有关规定"] },
   fun perRegulations => perRegulations⟩
theorem article82Paragraph1_established :
    article82Paragraph1.expected .established = .established := by
  decide
theorem article82Paragraph1_gates :
    article82Paragraph1.expected .negated = .negated ∧
      article82Paragraph1.expected .undetermined = .undetermined := by
  decide
theorem article82Paragraph1_established_iff (perRegulations : FactStatus) :
    article82Paragraph1.expected perRegulations = .established ↔
      perRegulations = .established := by
  cases perRegulations <;> simp [article82Paragraph1]
theorem article82Paragraph1_negated_iff (perRegulations : FactStatus) :
    article82Paragraph1.expected perRegulations = .negated ↔
      perRegulations = .negated := by
  cases perRegulations <;> simp [article82Paragraph1]
@[legal_model] def article82Paragraph2 :
    LegalModel (FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_002", "2020-07-01"⟩ 82 "2"
        "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "构成违反治安管理行为的触发依法给予治安管理处罚，构成犯罪的触发依法追究刑事责任。"
     scopeNote := "只核第82条第2款治安管理处罚与刑事责任转致触发；构成违反治安管理行为与构成犯罪逐项独立入参，两类责任的具体内容不在本结论内。"
     externalFacts := ["是否构成违反治安管理行为",
       "是否构成犯罪"] },
   fun security crime => ⟨security, crime⟩⟩
theorem article82Paragraph2_established :
    (article82Paragraph2.expected .established .negated).firstTrigger = .established ∧
      (article82Paragraph2.expected .negated .established).secondTrigger = .established := by
  decide
theorem article82Paragraph2_gates :
    (article82Paragraph2.expected .negated .negated).firstTrigger = .negated ∧
      (article82Paragraph2.expected .undetermined .negated).secondTrigger = .negated := by
  decide
theorem article82Paragraph2_firstTrigger_iff (security crime : FactStatus) :
    (article82Paragraph2.expected security crime).firstTrigger = .established ↔
      security = .established := by
  cases security <;> cases crime <;> simp [article82Paragraph2]
theorem article82Paragraph2_secondTrigger_iff (security crime : FactStatus) :
    (article82Paragraph2.expected security crime).secondTrigger = .established ↔
      crime = .established := by
  cases security <;> cases crime <;> simp [article82Paragraph2]
