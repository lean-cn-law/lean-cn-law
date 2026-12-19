import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电力法》第61条、第63条、第64条、第65条、第67条、第68条、第69条、第70条、第71条、第72条、第73条、第74条 · 罚款倍数、固定罚款与处罚触发

2018年12月29日修正施行（版本键2018-12-29），
全法共75条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S025）。

本专题只核十二条：第61条非法占用变电设施用地、
输电线路走廊或者电缆通道的限期改正与逾期强制清除
触发；第63条未经许可从事供电或者变更供电营业区的
违法所得五倍以下罚款；第64条拒绝供电或者中断供电
情节严重的行政处分触发；第65条危害供电、用电安全
或者扰乱供电、用电秩序，情节严重或者拒绝改正的
中止供电裁量触发与五万元以下罚款；第67条减少农业
和农村用电指标情节严重的行政处分触发与造成损失的
赔偿触发；第68条未经批准或者未采取安全措施在电力
设施周围或者保护区内作业危及电力设施安全的停止
作业触发；第69条在电力设施保护区内修建建筑物、
构筑物或者种植植物、堆放物品危及电力设施安全的
强制拆除、砍伐或者清除触发；第70条列举行为的治安
管理处罚与刑事责任转致触发；第71条盗窃电能的
应交电费五倍以下罚款与刑事责任转致触发；第72条
盗窃电力设施或者以其他方法破坏电力设施危害公共
安全的刑事责任转致触发；第73条电力管理部门工作
人员滥用职权、玩忽职守、徇私舞弊的刑事责任与
行政处分触发；第74条电力企业职工违章调度、不服从
调度指令造成重大事故、延误抢修造成严重后果的
刑事责任转致触发，与管理人员、查电人员、抄表收费
人员勒索用户、以电谋私的刑事责任与行政处分触发。

既有登记第59条、第60条民事赔偿、第62条、第66条
不重证，故本专题不含该四条；第75条施行日期不在
本专题内，不另写本地日期比较。第70条冒号后列举
行为镜像规范层未逐项给出原文，以单一外部事实
入参，待复核补齐列举项后逐项拆分，未编造项文；
第74条第1款、第2款镜像规范层引文止于刑事责任
句，尚不构成犯罪的行政处分不在本专题结论内，
待镜像补齐后另行建模。

金额约定：罚款区间、违法所得与应交电费以整数分
计，档次含本数；违法所得或者应交电费为负时区间
无结果，不编码为零罚款。「可以并处……以下」为
裁量罚款，区间下限为零只表示可以不处或者处至
上限，不表示必然罚款。责令改正、没收违法所得、
警告、追缴电费不在本专题结论内；强制清除、中止
供电、强制拆除、行政处分、赔偿与转致只核触发
结论。并列行为逐项独立入参，未经许可、情节严重、
拒绝改正、构成犯罪、尚不构成犯罪等附加事实未定
时相应结论保留未定，且不污染不依赖该事实的区间；
构成犯罪与尚不构成犯罪为两个外部事实入参，两者
同时确立的矛盾组合下两项触发均成立，待法学复核
其互斥口径。
-/

namespace CnLaw.Semantics.Economic.ElectricPower.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 罚款区间与一项触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项触发结论。 -/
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

@[legal_model] def article61 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 61 "1"
        "违反本法第十一条第二款的规定，非法占用变电设施用地、输电线路走廊或者电缆通道的，由县级以上地方人民政府责令限期改正；逾期不改正的，强制清除障碍。"
     methods := [.literal]
     conclusion := "非法占用变电设施用地、输电线路走廊或者电缆通道的，触发责令限期改正；逾期不改正的，触发强制清除障碍。"
     scopeNote := "只核第61条限期改正与强制清除障碍触发；三类非法占用逐项独立入参，强制清除以逾期不改正为合取要件。"
     externalFacts := ["是否非法占用变电设施用地",
       "是否非法占用输电线路走廊",
       "是否非法占用电缆通道",
       "是否逾期不改正"] },
   fun land corridor channel overdue => ⟨(land.or corridor).or channel, ((land.or corridor).or channel).and overdue⟩⟩
theorem article61_established :
    (article61.expected .established .negated .negated .negated).firstTrigger = .established ∧
      (article61.expected .negated .negated .established .established).secondTrigger = .established := by
  decide
theorem article61_gates :
    (article61.expected .negated .negated .negated .established).firstTrigger = .negated ∧
      (article61.expected .established .negated .negated .undetermined).secondTrigger = .undetermined ∧
      (article61.expected .undetermined .negated .negated .established).secondTrigger = .undetermined := by
  decide
theorem article61_firstTrigger_iff (land corridor channel overdue : FactStatus) :
    (article61.expected land corridor channel overdue).firstTrigger = .established ↔
      land = .established ∨ corridor = .established ∨ channel = .established := by
  cases land <;> cases corridor <;> cases channel <;> cases overdue <;>
    simp [article61, FactStatus.or]
theorem article61_secondTrigger_iff (land corridor channel overdue : FactStatus) :
    (article61.expected land corridor channel overdue).secondTrigger = .established ↔
      (land = .established ∨ corridor = .established ∨ channel = .established) ∧
        overdue = .established := by
  cases land <;> cases corridor <;> cases channel <;> cases overdue <;>
    simp [article61, FactStatus.or, FactStatus.and]

@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 63 "1"
        "违反本法第二十五条规定，未经许可，从事供电或者变更供电营业区的，由电力管理部门责令改正，没收违法所得，可以并处违法所得五倍以下的罚款。"
     methods := [.literal]
     conclusion := "未经许可从事供电或者变更供电营业区的，可以并处违法所得五倍以下罚款，区间下限为零表示裁量可以不处。"
     scopeNote := "只核第63条罚款区间；责令改正、没收违法所得不在本结论内；未经许可与从事供电、变更供电营业区逐项独立入参，违法所得以整数分计，为负时区间无结果。"
     externalFacts := ["是否未经许可",
       "是否从事供电",
       "是否变更供电营业区",
       "违法所得（整数分）"] },
   fun unpermitted supply change gain => match unpermitted.and (supply.or change) with | .established => if 0 ≤ gain then some ⟨0, 5 * gain⟩ else none | _ => none⟩
theorem article63_established :
    article63.expected .established .established .negated 100 = some ⟨0, 500⟩ ∧
      article63.expected .established .negated .established 0 = some ⟨0, 0⟩ := by
  decide
theorem article63_gates :
    article63.expected .negated .established .negated 100 = none ∧
      article63.expected .undetermined .established .negated 100 = none ∧
      article63.expected .established .negated .negated 100 = none ∧
      article63.expected .established .established .negated (-1) = none := by
  decide
theorem article63_fine_characterization
    (unpermitted supply change : FactStatus) (gain : Int) (range : FineRange) :
    article63.expected unpermitted supply change gain = some range ↔
      unpermitted = .established ∧
        (supply = .established ∨ change = .established) ∧
        0 ≤ gain ∧ range = ⟨0, 5 * gain⟩ := by
  cases unpermitted <;> cases supply <;> cases change <;>
    by_cases h : 0 ≤ gain <;> simp [article63, FactStatus.and, FactStatus.or, h, eq_comm]
theorem article63_fine_bounds
    (unpermitted supply change : FactStatus) (gain : Int) (range : FineRange) :
    article63.expected unpermitted supply change gain = some range →
      range.floor = 0 ∧ range.ceiling = 5 * gain ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article63_fine_characterization] at h
  obtain ⟨-, -, hgain, rfl⟩ := h
  exact ⟨rfl, rfl, by show (0 : Int) ≤ 5 * gain; omega⟩

@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 64 "1"
        "违反本法第二十六条、第二十九条规定，拒绝供电或者中断供电的，由电力管理部门责令改正，给予警告；情节严重的，对有关主管人员和直接责任人员给予行政处分。"
     methods := [.literal]
     conclusion := "拒绝供电或者中断供电且情节严重的，触发对有关主管人员和直接责任人员给予行政处分。"
     scopeNote := "只核第64条行政处分触发；责令改正、给予警告不在本结论内；拒绝供电与中断供电逐项独立入参，情节严重为合取要件。"
     externalFacts := ["是否拒绝供电",
       "是否中断供电",
       "是否情节严重"] },
   fun refuse interrupt serious => (refuse.or interrupt).and serious⟩
theorem article64_established :
    article64.expected .established .negated .established = .established ∧
      article64.expected .negated .established .established = .established := by
  decide
theorem article64_gates :
    article64.expected .established .negated .negated = .negated ∧
      article64.expected .established .negated .undetermined = .undetermined ∧
      article64.expected .negated .negated .established = .negated := by
  decide
theorem article64_established_iff (refuse interrupt serious : FactStatus) :
    article64.expected refuse interrupt serious = .established ↔
      (refuse = .established ∨ interrupt = .established) ∧ serious = .established := by
  cases refuse <;> cases interrupt <;> cases serious <;>
    simp [article64, FactStatus.or, FactStatus.and]
theorem article64_negated_iff (refuse interrupt serious : FactStatus) :
    article64.expected refuse interrupt serious = .negated ↔
      (refuse = .negated ∧ interrupt = .negated) ∨ serious = .negated := by
  cases refuse <;> cases interrupt <;> cases serious <;>
    simp [article64, FactStatus.or, FactStatus.and]

@[legal_model] def article65 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 65 "1"
        "违反本法第三十二条规定，危害供电、用电安全或者扰乱供电、用电秩序的，由电力管理部门责令改正，给予警告；情节严重或者拒绝改正的，可以中止供电，可以并处五万元以下的罚款。"
     methods := [.literal]
     conclusion := "危害供电、用电安全或者扰乱供电、用电秩序，情节严重或者拒绝改正的，可以中止供电的裁量触发成立，可以并处五万元以下罚款，区间下限为零表示裁量可以不处。"
     scopeNote := "只核第65条中止供电裁量触发与罚款区间；责令改正、给予警告不在本结论内；危害安全与扰乱秩序、情节严重与拒绝改正逐项独立入参，两组各任一确立且同时确立时触发与区间成立。"
     externalFacts := ["是否危害供电、用电安全",
       "是否扰乱供电、用电秩序",
       "是否情节严重",
       "是否拒绝改正"] },
   fun endanger disturb serious refuse => ⟨match (endanger.or disturb).and (serious.or refuse) with | .established => some ⟨0, 5000000⟩ | _ => none, (endanger.or disturb).and (serious.or refuse)⟩⟩
theorem article65_established :
    (article65.expected .established .negated .negated .established).fine = some ⟨0, 5000000⟩ ∧
      (article65.expected .negated .established .established .negated).trigger = .established := by
  decide
theorem article65_gates :
    (article65.expected .established .negated .negated .negated).fine = none ∧
      (article65.expected .established .negated .undetermined .negated).trigger = .undetermined ∧
      (article65.expected .negated .negated .established .established).fine = none := by
  decide
theorem article65_fine_characterization
    (endanger disturb serious refuse : FactStatus) (range : FineRange) :
    (article65.expected endanger disturb serious refuse).fine = some range ↔
      (endanger = .established ∨ disturb = .established) ∧
        (serious = .established ∨ refuse = .established) ∧
        range = ⟨0, 5000000⟩ := by
  cases endanger <;> cases disturb <;> cases serious <;> cases refuse <;>
    simp [article65, FactStatus.or, FactStatus.and, eq_comm]
theorem article65_trigger_iff (endanger disturb serious refuse : FactStatus) :
    (article65.expected endanger disturb serious refuse).trigger = .established ↔
      (endanger = .established ∨ disturb = .established) ∧
        (serious = .established ∨ refuse = .established) := by
  cases endanger <;> cases disturb <;> cases serious <;> cases refuse <;>
    simp [article65, FactStatus.or, FactStatus.and]

@[legal_model] def article67 :
    LegalModel (FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 67 "1"
        "违反本法第四十九条第二款规定，减少农业和农村用电指标的，由电力管理部门责令改正；情节严重的，对有关主管人员和直接责任人员给予行政处分；造成损失的，责令赔偿损失。"
     methods := [.literal]
     conclusion := "减少农业和农村用电指标且情节严重的，触发对有关主管人员和直接责任人员给予行政处分；减少农业和农村用电指标且造成损失的，触发责令赔偿损失。"
     scopeNote := "只核第67条行政处分与赔偿损失触发；责令改正不在本结论内；情节严重与造成损失逐项独立入参，一项未定不污染另一项触发。"
     externalFacts := ["是否减少农业和农村用电指标",
       "是否情节严重",
       "是否造成损失"] },
   fun reduce serious loss => ⟨reduce.and serious, reduce.and loss⟩⟩
theorem article67_established :
    (article67.expected .established .established .negated).firstTrigger = .established ∧
      (article67.expected .established .negated .established).secondTrigger = .established := by
  decide
theorem article67_gates :
    (article67.expected .established .undetermined .established).firstTrigger = .undetermined ∧
      (article67.expected .established .undetermined .established).secondTrigger = .established ∧
      (article67.expected .negated .established .established).secondTrigger = .negated := by
  decide
theorem article67_firstTrigger_iff (reduce serious loss : FactStatus) :
    (article67.expected reduce serious loss).firstTrigger = .established ↔
      reduce = .established ∧ serious = .established := by
  cases reduce <;> cases serious <;> cases loss <;> simp [article67, FactStatus.and]
theorem article67_secondTrigger_iff (reduce serious loss : FactStatus) :
    (article67.expected reduce serious loss).secondTrigger = .established ↔
      reduce = .established ∧ loss = .established := by
  cases reduce <;> cases serious <;> cases loss <;> simp [article67, FactStatus.and]

@[legal_model] def article68 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 68 "1"
        "违反本法第五十二条第二款和第五十四条规定，未经批准或者未采取安全措施在电力设施周围或者在依法划定的电力设施保护区内进行作业，危及电力设施安全的，由电力管理部门责令停止作业、恢复原状并赔偿损失。"
     methods := [.literal]
     conclusion := "未经批准或者未采取安全措施在电力设施周围或者在依法划定的电力设施保护区内进行作业，危及电力设施安全的，触发责令停止作业、恢复原状并赔偿损失。"
     scopeNote := "只核第68条停止作业、恢复原状并赔偿损失触发；未经批准与未采取安全措施逐项独立入参，危及电力设施安全为合取要件，赔偿损失的数额核定不在本结论内。"
     externalFacts := ["是否未经批准在电力设施周围或者在依法划定的电力设施保护区内进行作业",
       "是否未采取安全措施在电力设施周围或者在依法划定的电力设施保护区内进行作业",
       "是否危及电力设施安全"] },
   fun unapproved noSafety endanger => (unapproved.or noSafety).and endanger⟩
theorem article68_established :
    article68.expected .established .negated .established = .established ∧
      article68.expected .negated .established .established = .established := by
  decide
theorem article68_gates :
    article68.expected .established .negated .negated = .negated ∧
      article68.expected .undetermined .negated .established = .undetermined ∧
      article68.expected .negated .negated .established = .negated := by
  decide
theorem article68_established_iff (unapproved noSafety endanger : FactStatus) :
    article68.expected unapproved noSafety endanger = .established ↔
      (unapproved = .established ∨ noSafety = .established) ∧ endanger = .established := by
  cases unapproved <;> cases noSafety <;> cases endanger <;>
    simp [article68, FactStatus.or, FactStatus.and]
theorem article68_negated_iff (unapproved noSafety endanger : FactStatus) :
    article68.expected unapproved noSafety endanger = .negated ↔
      (unapproved = .negated ∧ noSafety = .negated) ∨ endanger = .negated := by
  cases unapproved <;> cases noSafety <;> cases endanger <;>
    simp [article68, FactStatus.or, FactStatus.and]

@[legal_model] def article69 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 69 "1"
        "违反本法第五十三条规定，在依法划定的电力设施保护区内修建建筑物、构筑物或者种植植物、堆放物品，危及电力设施安全的，由当地人民政府责令强制拆除、砍伐或者清除。"
     methods := [.literal]
     conclusion := "在依法划定的电力设施保护区内修建建筑物、构筑物或者种植植物、堆放物品，危及电力设施安全的，触发责令强制拆除、砍伐或者清除。"
     scopeNote := "只核第69条强制拆除、砍伐或者清除触发；修建建筑物构筑物、种植植物、堆放物品逐项独立入参，危及电力设施安全为合取要件。"
     externalFacts := ["是否在依法划定的电力设施保护区内修建建筑物、构筑物",
       "是否在依法划定的电力设施保护区内种植植物",
       "是否在依法划定的电力设施保护区内堆放物品",
       "是否危及电力设施安全"] },
   fun build plant pile endanger => ((build.or plant).or pile).and endanger⟩
theorem article69_established :
    article69.expected .established .negated .negated .established = .established ∧
      article69.expected .negated .negated .established .established = .established := by
  decide
theorem article69_gates :
    article69.expected .established .negated .negated .negated = .negated ∧
      article69.expected .undetermined .negated .negated .established = .undetermined ∧
      article69.expected .negated .negated .negated .established = .negated := by
  decide
theorem article69_established_iff (build plant pile endanger : FactStatus) :
    article69.expected build plant pile endanger = .established ↔
      (build = .established ∨ plant = .established ∨ pile = .established) ∧
        endanger = .established := by
  cases build <;> cases plant <;> cases pile <;> cases endanger <;>
    simp [article69, FactStatus.or, FactStatus.and]
theorem article69_negated_iff (build plant pile endanger : FactStatus) :
    article69.expected build plant pile endanger = .negated ↔
      (build = .negated ∧ plant = .negated ∧ pile = .negated) ∨ endanger = .negated := by
  cases build <;> cases plant <;> cases pile <;> cases endanger <;>
    simp [article69, FactStatus.or, FactStatus.and]

@[legal_model] def article70 :
    LegalModel (FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 70 "1"
        "有下列行为之一，应当给予治安管理处罚的，由公安机关依照治安管理处罚法的有关规定予以处罚；构成犯罪的，依法追究刑事责任："
     methods := [.literal]
     conclusion := "有列举行为之一且应当给予治安管理处罚的，触发由公安机关依照治安管理处罚法的有关规定予以处罚；有列举行为之一且构成犯罪的，触发依法追究刑事责任。"
     scopeNote := "只核第70条治安管理处罚与刑事责任转致触发；列举行为以单一外部事实入参，应当给予治安管理处罚与构成犯罪逐项独立入参，两类责任的具体内容不在本结论内。"
     externalFacts := ["是否有第70条列举行为之一",
       "是否应当给予治安管理处罚",
       "是否构成犯罪"] },
   fun listed security crime => ⟨listed.and security, listed.and crime⟩⟩
theorem article70_established :
    (article70.expected .established .established .negated).firstTrigger = .established ∧
      (article70.expected .established .negated .established).secondTrigger = .established := by
  decide
theorem article70_gates :
    (article70.expected .negated .established .established).firstTrigger = .negated ∧
      (article70.expected .established .undetermined .established).secondTrigger = .established ∧
      (article70.expected .undetermined .established .established).secondTrigger = .undetermined := by
  decide
theorem article70_firstTrigger_iff (listed security crime : FactStatus) :
    (article70.expected listed security crime).firstTrigger = .established ↔
      listed = .established ∧ security = .established := by
  cases listed <;> cases security <;> cases crime <;> simp [article70, FactStatus.and]
theorem article70_secondTrigger_iff (listed security crime : FactStatus) :
    (article70.expected listed security crime).secondTrigger = .established ↔
      listed = .established ∧ crime = .established := by
  cases listed <;> cases security <;> cases crime <;> simp [article70, FactStatus.and]

@[legal_model] def article71 :
    LegalModel (FactStatus → Int → FactStatus → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 71 "1"
        "盗窃电能的，由电力管理部门责令停止违法行为，追缴电费并处应交电费五倍以下的罚款；构成犯罪的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "盗窃电能的，并处应交电费五倍以下罚款，区间下限为零表示本条未设罚款下限；盗窃电能且构成犯罪的，触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第71条罚款区间与刑事责任转致触发；责令停止违法行为、追缴电费不在本结论内；应交电费以整数分计，为负时区间无结果且不污染刑事责任触发，构成犯罪未定不污染罚款区间。"
     externalFacts := ["是否盗窃电能",
       "应交电费（整数分）",
       "是否构成犯罪"] },
   fun steal dueFee crime => ⟨match steal with | .established => if 0 ≤ dueFee then some ⟨0, 5 * dueFee⟩ else none | _ => none, steal.and crime⟩⟩
theorem article71_established :
    (article71.expected .established 100 .negated).fine = some ⟨0, 500⟩ ∧
      (article71.expected .established 100 .established).trigger = .established := by
  decide
theorem article71_gates :
    (article71.expected .negated 100 .established).fine = none ∧
      (article71.expected .undetermined 100 .established).trigger = .undetermined ∧
      (article71.expected .established (-1) .established).fine = none ∧
      (article71.expected .established (-1) .established).trigger = .established := by
  decide
theorem article71_fine_characterization
    (steal : FactStatus) (dueFee : Int) (crime : FactStatus) (range : FineRange) :
    (article71.expected steal dueFee crime).fine = some range ↔
      steal = .established ∧ 0 ≤ dueFee ∧ range = ⟨0, 5 * dueFee⟩ := by
  cases steal with
  | established => by_cases h : 0 ≤ dueFee <;> simp [article71, h, eq_comm]
  | negated => simp [article71]
  | undetermined => simp [article71]
theorem article71_trigger_iff (steal : FactStatus) (dueFee : Int) (crime : FactStatus) :
    (article71.expected steal dueFee crime).trigger = .established ↔
      steal = .established ∧ crime = .established := by
  cases steal <;> cases crime <;> simp [article71, FactStatus.and]

@[legal_model] def article72 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 72 "1"
        "盗窃电力设施或者以其他方法破坏电力设施，危害公共安全的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "盗窃电力设施或者以其他方法破坏电力设施，危害公共安全的，触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第72条刑事责任转致触发；盗窃电力设施与以其他方法破坏电力设施逐项独立入参，危害公共安全为合取要件，刑事责任的具体内容不在本结论内。"
     externalFacts := ["是否盗窃电力设施",
       "是否以其他方法破坏电力设施",
       "是否危害公共安全"] },
   fun steal destroy endanger => (steal.or destroy).and endanger⟩
theorem article72_established :
    article72.expected .established .negated .established = .established ∧
      article72.expected .negated .established .established = .established := by
  decide
theorem article72_gates :
    article72.expected .established .negated .negated = .negated ∧
      article72.expected .undetermined .negated .established = .undetermined ∧
      article72.expected .negated .negated .established = .negated := by
  decide
theorem article72_established_iff (steal destroy endanger : FactStatus) :
    article72.expected steal destroy endanger = .established ↔
      (steal = .established ∨ destroy = .established) ∧ endanger = .established := by
  cases steal <;> cases destroy <;> cases endanger <;>
    simp [article72, FactStatus.or, FactStatus.and]
theorem article72_negated_iff (steal destroy endanger : FactStatus) :
    article72.expected steal destroy endanger = .negated ↔
      (steal = .negated ∧ destroy = .negated) ∨ endanger = .negated := by
  cases steal <;> cases destroy <;> cases endanger <;>
    simp [article72, FactStatus.or, FactStatus.and]

@[legal_model] def article73 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 73 "1"
        "电力管理部门的工作人员滥用职权、玩忽职守、徇私舞弊，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     methods := [.literal]
     conclusion := "电力管理部门的工作人员滥用职权、玩忽职守、徇私舞弊且构成犯罪的，触发依法追究刑事责任；尚不构成犯罪的，触发依法给予行政处分。"
     scopeNote := "只核第73条刑事责任与行政处分触发；滥用职权、玩忽职守、徇私舞弊逐项独立入参，构成犯罪与尚不构成犯罪逐项独立入参，两项触发的具体内容不在本结论内。"
     externalFacts := ["是否电力管理部门的工作人员滥用职权",
       "是否电力管理部门的工作人员玩忽职守",
       "是否电力管理部门的工作人员徇私舞弊",
       "是否构成犯罪",
       "是否尚不构成犯罪"] },
   fun abuse neglect favoritism crime notCrime => ⟨((abuse.or neglect).or favoritism).and crime, ((abuse.or neglect).or favoritism).and notCrime⟩⟩
theorem article73_established :
    (article73.expected .established .negated .negated .established .negated).firstTrigger = .established ∧
      (article73.expected .negated .negated .established .negated .established).secondTrigger = .established := by
  decide
theorem article73_gates :
    (article73.expected .negated .negated .negated .established .established).firstTrigger = .negated ∧
      (article73.expected .established .negated .negated .undetermined .established).secondTrigger = .established ∧
      (article73.expected .undetermined .negated .negated .established .negated).firstTrigger = .undetermined := by
  decide
theorem article73_firstTrigger_iff
    (abuse neglect favoritism crime notCrime : FactStatus) :
    (article73.expected abuse neglect favoritism crime notCrime).firstTrigger = .established ↔
      (abuse = .established ∨ neglect = .established ∨ favoritism = .established) ∧
        crime = .established := by
  cases abuse <;> cases neglect <;> cases favoritism <;> cases crime <;> cases notCrime <;>
    simp [article73, FactStatus.or, FactStatus.and]
theorem article73_secondTrigger_iff
    (abuse neglect favoritism crime notCrime : FactStatus) :
    (article73.expected abuse neglect favoritism crime notCrime).secondTrigger = .established ↔
      (abuse = .established ∨ neglect = .established ∨ favoritism = .established) ∧
        notCrime = .established := by
  cases abuse <;> cases neglect <;> cases favoritism <;> cases crime <;> cases notCrime <;>
    simp [article73, FactStatus.or, FactStatus.and]

@[legal_model] def article74Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 74 "1"
        "电力企业职工违反规章制度、违章调度或者不服从调度指令，造成重大事故的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "电力企业职工违反规章制度、违章调度或者不服从调度指令，造成重大事故的，触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第74条第1款刑事责任转致触发；违反规章制度、违章调度、不服从调度指令逐项独立入参，造成重大事故为合取要件；镜像规范层本款引文止于刑事责任句，尚不构成犯罪的行政处分不在本结论内。"
     externalFacts := ["是否电力企业职工违反规章制度",
       "是否电力企业职工违章调度",
       "是否电力企业职工不服从调度指令",
       "是否造成重大事故"] },
   fun violate dispatch disobey accident => ((violate.or dispatch).or disobey).and accident⟩
theorem article74Paragraph1_established :
    article74Paragraph1.expected .established .negated .negated .established = .established ∧
      article74Paragraph1.expected .negated .negated .established .established = .established := by
  decide
theorem article74Paragraph1_gates :
    article74Paragraph1.expected .established .negated .negated .negated = .negated ∧
      article74Paragraph1.expected .undetermined .negated .negated .established = .undetermined ∧
      article74Paragraph1.expected .negated .negated .negated .established = .negated := by
  decide
theorem article74Paragraph1_established_iff
    (violate dispatch disobey accident : FactStatus) :
    article74Paragraph1.expected violate dispatch disobey accident = .established ↔
      ((violate = .established ∨ dispatch = .established) ∨ disobey = .established) ∧
        accident = .established := by
  show (((violate.or dispatch).or disobey).and accident) = .established ↔ _
  rw [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_or_established_iff]
theorem article74Paragraph1_negated_iff
    (violate dispatch disobey accident : FactStatus) :
    article74Paragraph1.expected violate dispatch disobey accident = .negated ↔
      (violate = .negated ∧ dispatch = .negated ∧ disobey = .negated) ∨
        accident = .negated := by
  cases violate <;> cases dispatch <;> cases disobey <;> cases accident <;>
    simp [article74Paragraph1, FactStatus.or, FactStatus.and]
@[legal_model] def article74Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 74 "2"
        "电力企业职工故意延误电力设施抢修或者抢险救灾供电，造成严重后果的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "电力企业职工故意延误电力设施抢修或者抢险救灾供电，造成严重后果的，触发依照刑法有关规定追究刑事责任。"
     scopeNote := "只核第74条第2款刑事责任转致触发；故意延误电力设施抢修与故意延误抢险救灾供电逐项独立入参，造成严重后果为合取要件；镜像规范层本款引文止于刑事责任句，尚不构成犯罪的行政处分不在本结论内。"
     externalFacts := ["是否电力企业职工故意延误电力设施抢修",
       "是否电力企业职工故意延误抢险救灾供电",
       "是否造成严重后果"] },
   fun repair supply consequence => (repair.or supply).and consequence⟩
theorem article74Paragraph2_established :
    article74Paragraph2.expected .established .negated .established = .established ∧
      article74Paragraph2.expected .negated .established .established = .established := by
  decide
theorem article74Paragraph2_gates :
    article74Paragraph2.expected .established .negated .negated = .negated ∧
      article74Paragraph2.expected .undetermined .negated .established = .undetermined ∧
      article74Paragraph2.expected .negated .negated .established = .negated := by
  decide
theorem article74Paragraph2_established_iff
    (repair supply consequence : FactStatus) :
    article74Paragraph2.expected repair supply consequence = .established ↔
      (repair = .established ∨ supply = .established) ∧ consequence = .established := by
  cases repair <;> cases supply <;> cases consequence <;>
    simp [article74Paragraph2, FactStatus.or, FactStatus.and]
theorem article74Paragraph2_negated_iff
    (repair supply consequence : FactStatus) :
    article74Paragraph2.expected repair supply consequence = .negated ↔
      (repair = .negated ∧ supply = .negated) ∨ consequence = .negated := by
  cases repair <;> cases supply <;> cases consequence <;>
    simp [article74Paragraph2, FactStatus.or, FactStatus.and]
@[legal_model] def article74Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_025", "2018-12-29"⟩ 74 "3"
        "电力企业的管理人员和查电人员、抄表收费人员勒索用户、以电谋私，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     methods := [.literal]
     conclusion := "电力企业的管理人员和查电人员、抄表收费人员勒索用户、以电谋私且构成犯罪的，触发依照刑法有关规定追究刑事责任；尚不构成犯罪的，触发依法给予行政处分。"
     scopeNote := "只核第74条第3款刑事责任与行政处分触发；勒索用户与以电谋私逐项独立入参，主体限于电力企业的管理人员和查电人员、抄表收费人员，构成犯罪与尚不构成犯罪逐项独立入参。"
     externalFacts := ["是否电力企业的管理人员和查电人员、抄表收费人员勒索用户",
       "是否电力企业的管理人员和查电人员、抄表收费人员以电谋私",
       "是否构成犯罪",
       "是否尚不构成犯罪"] },
   fun extort privateGain crime notCrime => ⟨(extort.or privateGain).and crime, (extort.or privateGain).and notCrime⟩⟩
theorem article74Paragraph3_established :
    (article74Paragraph3.expected .established .negated .established .negated).firstTrigger = .established ∧
      (article74Paragraph3.expected .negated .established .negated .established).secondTrigger = .established := by
  decide
theorem article74Paragraph3_gates :
    (article74Paragraph3.expected .negated .negated .established .established).firstTrigger = .negated ∧
      (article74Paragraph3.expected .established .negated .undetermined .established).secondTrigger = .established ∧
      (article74Paragraph3.expected .undetermined .negated .established .negated).firstTrigger = .undetermined := by
  decide
theorem article74Paragraph3_firstTrigger_iff
    (extort privateGain crime notCrime : FactStatus) :
    (article74Paragraph3.expected extort privateGain crime notCrime).firstTrigger = .established ↔
      (extort = .established ∨ privateGain = .established) ∧ crime = .established := by
  cases extort <;> cases privateGain <;> cases crime <;> cases notCrime <;>
    simp [article74Paragraph3, FactStatus.or, FactStatus.and]
theorem article74Paragraph3_secondTrigger_iff
    (extort privateGain crime notCrime : FactStatus) :
    (article74Paragraph3.expected extort privateGain crime notCrime).secondTrigger = .established ↔
      (extort = .established ∨ privateGain = .established) ∧ notCrime = .established := by
  cases extort <;> cases privateGain <;> cases crime <;> cases notCrime <;>
    simp [article74Paragraph3, FactStatus.or, FactStatus.and]

theorem article63_article71_same_ceiling (amount : Int) (hamount : 0 ≤ amount) :
    article63.expected .established .established .negated amount = some ⟨0, 5 * amount⟩ ∧
      (article71.expected .established amount .negated).fine = some ⟨0, 5 * amount⟩ := by
  simp [article63, article71, FactStatus.and, FactStatus.or, hamount]
