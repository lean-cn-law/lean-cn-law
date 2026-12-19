import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国种子法》第76条、第77条、第78条、第79条、第80条、第81条、第83条、第84条、第85条、第86条 · 罚款档次与处罚触发

2021年12月24日修改、2022年3月1日施行（版本键2022-03-01），
全法共92条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S031）。

本专题只核十条：第76条违反第三十二条、第三十三条、
第三十四条规定的货值金额两档罚款、可以吊销许可证与
被吊销单位相关人员五年任职禁止触发；第77条违反
第二十一条、第二十二条、第二十三条规定的罚款与
品种广告转致广告法触发；第78条违反第五十七条、
第五十九条、第六十条规定的货值金额两档罚款与
情节严重吊销触发；第79条违反第三十六条、第三十八条、
第三十九条、第四十条规定的罚款；第80条侵占、破坏
种质资源等罚款与赔偿触发；第81条种质资源境外提供、
引进、合作研究罚款与无批准文件携带运输出境的扣留
移送触发；第83条种子企业造假罚款、不得再申请品种
审定与赔偿触发；第84条未按计划使用林木良种逾期
未改正罚款；第85条在种子生产基地进行检疫性有害
生物接种试验罚款；第86条拒绝、阻挠监督检查罚款、
可以责令停产停业整顿与治安管理处罚转致触发。

既有登记第71、72、74、75、82条不重证，故本专题
不含该五条；第73条权属争议诉讼、第87条私自交易
育种成果赔偿、第88条强迫购买使用种子赔偿、第89条
刑事责任不在本专题内。第76条第1款、第77条第1款、
第78条第1款、第79条冒号后列举项镜像规范层未逐项
给出原文，列举行为以单一外部事实入参，待复核补齐
列举项后逐项拆分，未编造项文。

金额约定：罚款区间与货值金额以整数分计，档次含本数；
货值金额为负时区间无结果，不编码为零罚款；区间
无结果只表示罚款触发未成立或者尚不能确定。责令
改正、责令停止违法行为、没收违法所得和种子不在
本专题结论内；吊销、任职禁止、赔偿、转致、停产
停业整顿只核触发结论，其中「可以吊销」「可以责令
停产停业整顿」为裁量触发，不表示必然作出。并列
行为逐项独立入参；情节严重、造成损失、逾期未改正
等附加事实未定时相应结论保留未定。
-/

namespace CnLaw.Semantics.Economic.SeedLaw.PenaltyTiers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 罚款区间与一项处罚触发结论。 -/
@[legal_model] structure FineTriggerResult where
  fine : Option FineRange
  trigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与赔偿触发结论。 -/
@[legal_model] structure FineCompResult where
  fine : Option FineRange
  compensationTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间、资格禁止触发与赔偿触发结论。 -/
@[legal_model] structure FineBarCompResult where
  fine : Option FineRange
  barTrigger : FactStatus
  compensationTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_model] def article76 :
    LegalModel (FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 76 "1"
        "违反本法第三十二条、第三十三条、第三十四条规定，有下列行为之一的，由县级以上人民政府农业农村、林业草原主管部门责令改正，没收违法所得和种子；违法生产经营的货值金额不足一万元的，并处三千元以上三万元以下罚款；货值金额一万元以上的，并处货值金额三倍以上五倍以下罚款；可以吊销种子生产经营许可证："
     methods := [.literal]
     conclusion := "违反第三十二条、第三十三条、第三十四条规定有列举行为之一的，货值金额不足一万元时并处三千元以上三万元以下罚款，货值金额一万元以上时并处货值金额三倍以上五倍以下罚款；可以吊销种子生产经营许可证的裁量触发随列举行为成立。"
     scopeNote := "只核第76条第1款罚款区间与可以吊销的裁量触发；责令改正、没收违法所得和种子不在本结论内；列举项以单一外部事实入参；货值金额以整数分计，为负时区间无结果。"
     externalFacts := ["是否违反第三十二条、第三十三条、第三十四条规定有列举行为之一",
       "违法生产经营的货值金额（整数分）"] },
   fun act value => ⟨match act with | .established => if 0 ≤ value ∧ value < 1000000 then some ⟨300000, 3000000⟩ else if 1000000 ≤ value then some ⟨3 * value, 5 * value⟩ else none | _ => none, act⟩⟩
theorem article76_established :
    (article76.expected .established 999999).fine = some ⟨300000, 3000000⟩ ∧
      (article76.expected .established 1000000).fine = some ⟨3000000, 5000000⟩ ∧
      (article76.expected .established 1000000).trigger = .established := by
  decide
theorem article76_gates :
    (article76.expected .negated 1000000).fine = none ∧
      (article76.expected .undetermined 1000000).fine = none ∧
      (article76.expected .established (-1)).fine = none := by
  decide
theorem article76_fine_characterization (act : FactStatus) (value : Int) (range : FineRange) :
    (article76.expected act value).fine = some range ↔
      act = .established ∧ ((0 ≤ value ∧ value < 1000000 ∧ range = ⟨300000, 3000000⟩) ∨
        (1000000 ≤ value ∧ range = ⟨3 * value, 5 * value⟩)) := by
  cases act with
  | established =>
      by_cases h1 : 0 ≤ value ∧ value < 1000000
      · simp [article76, h1, eq_comm]
        omega
      · by_cases h2 : 1000000 ≤ value
        · simp [article76, h1, h2, eq_comm]
          omega
        · simp [article76, h1, h2]
          omega
  | negated => simp [article76]
  | undetermined => simp [article76]
theorem article76_trigger_iff (act : FactStatus) (value : Int) :
    (article76.expected act value).trigger = .established ↔ act = .established := by
  cases act <;> simp [article76]
theorem article76_bands_meet :
    (3000000 : Int) = 3 * 1000000 ∧
      (article76.expected .established 999999).fine = some ⟨300000, 3000000⟩ := by
  decide
@[legal_model] def article76Paragraph2 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 76 "2"
        "被吊销种子生产经营许可证的单位，其法定代表人、直接负责的主管人员自处罚决定作出之日起五年内不得担任种子企业的法定代表人、高级管理人员。"
     methods := [.literal]
     conclusion := "种子生产经营许可证被吊销的，其法定代表人、直接负责的主管人员五年内不得担任种子企业的法定代表人、高级管理人员的禁止触发成立。"
     scopeNote := "只核第76条第2款任职禁止触发；五年期间的起算与届满不在本结论内。"
     externalFacts := ["种子生产经营许可证是否已被吊销"] },
   fun revoked => revoked⟩
theorem article76Paragraph2_established :
    article76Paragraph2.expected .established = .established := by
  decide
theorem article76Paragraph2_gates :
    article76Paragraph2.expected .negated = .negated ∧
      article76Paragraph2.expected .undetermined = .undetermined := by
  decide
theorem article76Paragraph2_established_iff (revoked : FactStatus) :
    article76Paragraph2.expected revoked = .established ↔ revoked = .established := by
  cases revoked <;> simp [article76Paragraph2]
theorem article76Paragraph2_negated_iff (revoked : FactStatus) :
    article76Paragraph2.expected revoked = .negated ↔ revoked = .negated := by
  cases revoked <;> simp [article76Paragraph2]
@[legal_model] def article77Paragraph1 :
    LegalModel (FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 77 "1"
        "违反本法第二十一条、第二十二条、第二十三条规定，有下列行为之一的，由县级以上人民政府农业农村、林业草原主管部门责令停止违法行为，没收违法所得和种子，并处二万元以上二十万元以下罚款："
     methods := [.literal]
     conclusion := "违反第二十一条、第二十二条、第二十三条规定有列举行为之一的，并处二万元以上二十万元以下罚款。"
     scopeNote := "只核第77条第1款罚款区间；责令停止违法行为、没收违法所得和种子不在本结论内；列举项以单一外部事实入参。"
     externalFacts := ["是否违反第二十一条、第二十二条、第二十三条规定有列举行为之一"] },
   fun x0 => match x0 with | .established => some ⟨2000000, 20000000⟩ | _ => none⟩
theorem article77Paragraph1_established :
    article77Paragraph1.expected .established = some ⟨2000000, 20000000⟩ ∧ (2000000 : Int) ≤ 20000000 := by
  decide
theorem article77Paragraph1_gates :
    article77Paragraph1.expected .negated = none ∧
      article77Paragraph1.expected .undetermined = none := by
  decide
theorem article77Paragraph1_fine_characterization (act : FactStatus) (range : FineRange) :
    article77Paragraph1.expected act = some range ↔
      act = .established ∧ range = ⟨2000000, 20000000⟩ := by
  cases act <;> simp [article77Paragraph1, eq_comm]
theorem article77Paragraph1_fine_bounds (act : FactStatus) (range : FineRange) :
    article77Paragraph1.expected act = some range →
      range.floor = 2000000 ∧ range.ceiling = 20000000 ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article77Paragraph1_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article77Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 77 "2"
        "违反本法第二十三条、第四十一条规定，对应当审定未经审定或者应当登记未经登记的农作物品种发布广告，或者广告中有关品种的主要性状描述的内容与审定、登记公告不一致的，依照《中华人民共和国广告法》的有关规定追究法律责任。"
     methods := [.literal]
     conclusion := "对应当审定未经审定或者应当登记未经登记的农作物品种发布广告，或者广告中有关品种的主要性状描述的内容与审定、登记公告不一致的，触发依照广告法有关规定追究法律责任。"
     scopeNote := "只核第77条第2款转致广告法触发；两类行为逐项独立入参，广告法责任的具体内容不在本结论内。"
     externalFacts := ["是否对应当审定未经审定或者应当登记未经登记的农作物品种发布广告",
       "广告中有关品种的主要性状描述的内容是否与审定、登记公告不一致"] },
   fun ad mismatch => ad.or mismatch⟩
theorem article77Paragraph2_established :
    article77Paragraph2.expected .established .negated = .established ∧
      article77Paragraph2.expected .negated .established = .established := by
  decide
theorem article77Paragraph2_gates :
    article77Paragraph2.expected .negated .negated = .negated ∧
      article77Paragraph2.expected .undetermined .negated = .undetermined := by
  decide
theorem article77Paragraph2_established_iff (ad mismatch : FactStatus) :
    article77Paragraph2.expected ad mismatch = .established ↔
      ad = .established ∨ mismatch = .established := by
  cases ad <;> cases mismatch <;> simp [article77Paragraph2, FactStatus.or]
theorem article77Paragraph2_negated_iff (ad mismatch : FactStatus) :
    article77Paragraph2.expected ad mismatch = .negated ↔
      ad = .negated ∧ mismatch = .negated := by
  cases ad <;> cases mismatch <;> simp [article77Paragraph2, FactStatus.or]
@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → Int → FineTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 78 "1"
        "违反本法第五十七条、第五十九条、第六十条规定，有下列行为之一的，由县级以上人民政府农业农村、林业草原主管部门责令改正，没收违法所得和种子；违法生产经营的货值金额不足一万元的，并处三千元以上三万元以下罚款；货值金额一万元以上的，并处货值金额三倍以上五倍以下罚款；情节严重的，吊销种子生产经营许可证："
     methods := [.literal]
     conclusion := "违反第五十七条、第五十九条、第六十条规定有列举行为之一的，货值金额不足一万元时并处三千元以上三万元以下罚款，货值金额一万元以上时并处货值金额三倍以上五倍以下罚款；情节严重的，吊销种子生产经营许可证触发成立。"
     scopeNote := "只核第78条罚款区间与情节严重吊销触发；责令改正、没收违法所得和种子不在本结论内；列举项以单一外部事实入参，情节严重独立入参且未定不污染罚款区间；货值金额以整数分计，为负时区间无结果。"
     externalFacts := ["是否违反第五十七条、第五十九条、第六十条规定有列举行为之一",
       "是否情节严重",
       "违法生产经营的货值金额（整数分）"] },
   fun act serious value => ⟨match act with | .established => if 0 ≤ value ∧ value < 1000000 then some ⟨300000, 3000000⟩ else if 1000000 ≤ value then some ⟨3 * value, 5 * value⟩ else none | _ => none, act.and serious⟩⟩
theorem article78_established :
    (article78.expected .established .established 999999).fine = some ⟨300000, 3000000⟩ ∧
      (article78.expected .established .negated 1000000).fine = some ⟨3000000, 5000000⟩ ∧
      (article78.expected .established .established 1000000).trigger = .established := by
  decide
theorem article78_gates :
    (article78.expected .negated .established 1000000).fine = none ∧
      (article78.expected .established .undetermined 1000000).trigger = .undetermined ∧
      (article78.expected .established .established (-1)).fine = none := by
  decide
theorem article78_fine_characterization (act serious : FactStatus) (value : Int) (range : FineRange) :
    (article78.expected act serious value).fine = some range ↔
      act = .established ∧ ((0 ≤ value ∧ value < 1000000 ∧ range = ⟨300000, 3000000⟩) ∨
        (1000000 ≤ value ∧ range = ⟨3 * value, 5 * value⟩)) := by
  cases act with
  | established =>
      by_cases h1 : 0 ≤ value ∧ value < 1000000
      · cases serious <;> simp [article78, h1, eq_comm] <;> omega
      · by_cases h2 : 1000000 ≤ value
        · cases serious <;> simp [article78, h1, h2, eq_comm] <;> omega
        · cases serious <;> simp [article78, h1, h2] <;> omega
  | negated => cases serious <;> simp [article78]
  | undetermined => cases serious <;> simp [article78]
theorem article78_trigger_iff (act serious : FactStatus) (value : Int) :
    (article78.expected act serious value).trigger = .established ↔
      act = .established ∧ serious = .established := by
  cases act <;> cases serious <;> simp [article78, FactStatus.and]
theorem article78_same_bands_as_article76 (value : Int) :
    (article78.expected .established .negated value).fine =
      (article76.expected .established value).fine := by
  simp [article78, article76]
@[legal_model] def article79 :
    LegalModel (FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 79 "1"
        "违反本法第三十六条、第三十八条、第三十九条、第四十条规定，有下列行为之一的，由县级以上人民政府农业农村、林业草原主管部门责令改正，处二千元以上二万元以下罚款："
     methods := [.literal]
     conclusion := "违反第三十六条、第三十八条、第三十九条、第四十条规定有列举行为之一的，处二千元以上二万元以下罚款。"
     scopeNote := "只核第79条罚款区间；责令改正不在本结论内；列举项以单一外部事实入参。"
     externalFacts := ["是否违反第三十六条、第三十八条、第三十九条、第四十条规定有列举行为之一"] },
   fun x0 => match x0 with | .established => some ⟨200000, 2000000⟩ | _ => none⟩
theorem article79_established :
    article79.expected .established = some ⟨200000, 2000000⟩ ∧ (200000 : Int) ≤ 2000000 := by
  decide
theorem article79_gates :
    article79.expected .negated = none ∧
      article79.expected .undetermined = none := by
  decide
theorem article79_fine_characterization (act : FactStatus) (range : FineRange) :
    article79.expected act = some range ↔
      act = .established ∧ range = ⟨200000, 2000000⟩ := by
  cases act <;> simp [article79, eq_comm]
theorem article79_fine_bounds (act : FactStatus) (range : FineRange) :
    article79.expected act = some range →
      range.floor = 200000 ∧ range.ceiling = 2000000 ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article79_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article80 :
    LegalModel (FactStatus → FactStatus → FactStatus → FineCompResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 80 "1"
        "违反本法第八条规定，侵占、破坏种质资源，私自采集或者采伐国家重点保护的天然种质资源的，由县级以上人民政府农业农村、林业草原主管部门责令停止违法行为，没收种质资源和违法所得，并处五千元以上五万元以下罚款；造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "侵占、破坏种质资源，或者私自采集或者采伐国家重点保护的天然种质资源的，并处五千元以上五万元以下罚款；造成损失的触发赔偿责任。"
     scopeNote := "只核第80条罚款区间与赔偿触发；责令停止违法行为、没收种质资源和违法所得不在本结论内；两类行为逐项独立入参，造成损失独立入参。"
     externalFacts := ["是否侵占、破坏种质资源",
       "是否私自采集或者采伐国家重点保护的天然种质资源",
       "是否造成损失"] },
   fun invade collect loss => ⟨match invade.or collect with | .established => some ⟨500000, 5000000⟩ | _ => none, (invade.or collect).and loss⟩⟩
theorem article80_established :
    (article80.expected .established .negated .established).fine = some ⟨500000, 5000000⟩ ∧
      (article80.expected .negated .established .established).compensationTrigger = .established := by
  decide
theorem article80_gates :
    (article80.expected .negated .negated .established).fine = none ∧
      (article80.expected .undetermined .negated .established).fine = none ∧
      (article80.expected .established .negated .undetermined).compensationTrigger = .undetermined := by
  decide
theorem article80_fine_characterization (invade collect loss : FactStatus) (range : FineRange) :
    (article80.expected invade collect loss).fine = some range ↔
      (invade = .established ∨ collect = .established) ∧ range = ⟨500000, 5000000⟩ := by
  cases invade <;> cases collect <;> cases loss <;> simp [article80, FactStatus.or, FactStatus.and, eq_comm]
theorem article80_compensationTrigger_iff (invade collect loss : FactStatus) :
    (article80.expected invade collect loss).compensationTrigger = .established ↔
      (invade = .established ∨ collect = .established) ∧ loss = .established := by
  cases invade <;> cases collect <;> cases loss <;> simp [article80, FactStatus.or, FactStatus.and, eq_comm]
@[legal_model] def article81Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 81 "1"
        "违反本法第十一条规定，向境外提供或者从境外引进种质资源，或者与境外机构、个人开展合作研究利用种质资源的，由国务院或者省、自治区、直辖市人民政府的农业农村、林业草原主管部门没收种质资源和违法所得，并处二万元以上二十万元以下罚款。"
     methods := [.literal]
     conclusion := "向境外提供种质资源、从境外引进种质资源，或者与境外机构、个人开展合作研究利用种质资源的，并处二万元以上二十万元以下罚款。"
     scopeNote := "只核第81条第1款罚款区间；没收种质资源和违法所得不在本结论内；三类行为逐项独立入参。"
     externalFacts := ["是否向境外提供种质资源",
       "是否从境外引进种质资源",
       "是否与境外机构、个人开展合作研究利用种质资源"] },
   fun provide introduce cooperate => match (provide.or introduce).or cooperate with | .established => some ⟨2000000, 20000000⟩ | _ => none⟩
theorem article81Paragraph1_established :
    article81Paragraph1.expected .established .negated .negated = some ⟨2000000, 20000000⟩ ∧
      article81Paragraph1.expected .negated .negated .established = some ⟨2000000, 20000000⟩ := by
  decide
theorem article81Paragraph1_gates :
    article81Paragraph1.expected .negated .negated .negated = none ∧
      article81Paragraph1.expected .undetermined .negated .negated = none := by
  decide
theorem article81Paragraph1_fine_characterization (provide introduce cooperate : FactStatus) (range : FineRange) :
    article81Paragraph1.expected provide introduce cooperate = some range ↔
      (provide = .established ∨ introduce = .established ∨ cooperate = .established) ∧
        range = ⟨2000000, 20000000⟩ := by
  cases provide <;> cases introduce <;> cases cooperate <;> simp [article81Paragraph1, FactStatus.or, eq_comm]
theorem article81Paragraph1_fine_bounds (provide introduce cooperate : FactStatus) (range : FineRange) :
    article81Paragraph1.expected provide introduce cooperate = some range →
      range.floor = 2000000 ∧ range.ceiling = 20000000 ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article81Paragraph1_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article81Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 81 "2"
        "未取得农业农村、林业草原主管部门的批准文件携带、运输种质资源出境的，海关应当将该种质资源扣留，并移送省、自治区、直辖市人民政府农业农村、林业草原主管部门处理。"
     methods := [.literal]
     conclusion := "未取得农业农村、林业草原主管部门的批准文件携带、运输种质资源出境的，触发海关扣留并移送处理。"
     scopeNote := "只核第81条第2款扣留移送触发；未取得批准文件与携带、运输出境为合取要件。"
     externalFacts := ["是否未取得农业农村、林业草原主管部门的批准文件",
       "是否携带、运输种质资源出境"] },
   fun unapproved carry => unapproved.and carry⟩
theorem article81Paragraph2_established :
    article81Paragraph2.expected .established .established = .established := by
  decide
theorem article81Paragraph2_gates :
    article81Paragraph2.expected .negated .established = .negated ∧
      article81Paragraph2.expected .established .undetermined = .undetermined := by
  decide
theorem article81Paragraph2_established_iff (unapproved carry : FactStatus) :
    article81Paragraph2.expected unapproved carry = .established ↔
      unapproved = .established ∧ carry = .established := by
  cases unapproved <;> cases carry <;> simp [article81Paragraph2, FactStatus.and]
theorem article81Paragraph2_negated_iff (unapproved carry : FactStatus) :
    article81Paragraph2.expected unapproved carry = .negated ↔
      unapproved = .negated ∨ carry = .negated := by
  cases unapproved <;> cases carry <;> simp [article81Paragraph2, FactStatus.and]
@[legal_model] def article83 :
    LegalModel (FactStatus → FactStatus → FineBarCompResult) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 83 "1"
        "违反本法第十七条规定，种子企业有造假行为的，由省级以上人民政府农业农村、林业草原主管部门处一百万元以上五百万元以下罚款；不得再依照本法第十七条的规定申请品种审定；给种子使用者和其他种子生产经营者造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "种子企业有造假行为的，处一百万元以上五百万元以下罚款，不得再依照第十七条的规定申请品种审定的禁止触发成立；给种子使用者和其他种子生产经营者造成损失的触发赔偿责任。"
     scopeNote := "只核第83条罚款区间、不得再申请品种审定禁止触发与赔偿触发；种子企业造假与造成损失逐项独立入参。"
     externalFacts := ["种子企业是否有造假行为",
       "是否给种子使用者和其他种子生产经营者造成损失"] },
   fun fraud loss => ⟨match fraud with | .established => some ⟨100000000, 500000000⟩ | _ => none, fraud, fraud.and loss⟩⟩
theorem article83_established :
    (article83.expected .established .established).fine = some ⟨100000000, 500000000⟩ ∧
      (article83.expected .established .negated).barTrigger = .established ∧
      (article83.expected .established .established).compensationTrigger = .established := by
  decide
theorem article83_gates :
    (article83.expected .negated .established).fine = none ∧
      (article83.expected .undetermined .established).fine = none ∧
      (article83.expected .established .undetermined).compensationTrigger = .undetermined := by
  decide
theorem article83_fine_characterization (fraud loss : FactStatus) (range : FineRange) :
    (article83.expected fraud loss).fine = some range ↔
      fraud = .established ∧ range = ⟨100000000, 500000000⟩ := by
  cases fraud <;> cases loss <;> simp [article83, FactStatus.and, eq_comm]
theorem article83_barTrigger_iff (fraud loss : FactStatus) :
    (article83.expected fraud loss).barTrigger = .established ↔ fraud = .established := by
  cases fraud <;> cases loss <;> simp [article83]
theorem article83_compensationTrigger_iff (fraud loss : FactStatus) :
    (article83.expected fraud loss).compensationTrigger = .established ↔
      fraud = .established ∧ loss = .established := by
  cases fraud <;> cases loss <;> simp [article83, FactStatus.and]
@[legal_model] def article84 :
    LegalModel (FactStatus → FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 84 "1"
        "违反本法第四十四条规定，未根据林业草原主管部门制定的计划使用林木良种的，由同级人民政府林业草原主管部门责令限期改正；逾期未改正的，处三千元以上三万元以下罚款。"
     methods := [.literal]
     conclusion := "未根据林业草原主管部门制定的计划使用林木良种且逾期未改正的，处三千元以上三万元以下罚款。"
     scopeNote := "只核第84条逾期未改正罚款区间；责令限期改正不在本结论内；未按计划使用与逾期未改正为合取要件，未逾期时区间无结果不编码为零。"
     externalFacts := ["是否未根据林业草原主管部门制定的计划使用林木良种",
       "是否逾期未改正"] },
   fun x0 x1 => match x0.and x1 with | .established => some ⟨300000, 3000000⟩ | _ => none⟩
theorem article84_established :
    article84.expected .established .established = some ⟨300000, 3000000⟩ ∧ (300000 : Int) ≤ 3000000 := by
  decide
theorem article84_gates :
    article84.expected .established .negated = none ∧
      article84.expected .established .undetermined = none ∧
      article84.expected .negated .established = none := by
  decide
theorem article84_fine_characterization (act overdue : FactStatus) (range : FineRange) :
    article84.expected act overdue = some range ↔
      (act = .established ∧ overdue = .established) ∧ range = ⟨300000, 3000000⟩ := by
  cases act <;> cases overdue <;> simp [article84, FactStatus.and, eq_comm]
theorem article84_fine_bounds (act overdue : FactStatus) (range : FineRange) :
    article84.expected act overdue = some range →
      range.floor = 300000 ∧ range.ceiling = 3000000 ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article84_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
@[legal_model] def article85 :
    LegalModel (FactStatus → Option FineRange) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 85 "1"
        "违反本法第五十三条规定，在种子生产基地进行检疫性有害生物接种试验的，由县级以上人民政府农业农村、林业草原主管部门责令停止试验，处五千元以上五万元以下罚款。"
     methods := [.literal]
     conclusion := "在种子生产基地进行检疫性有害生物接种试验的，处五千元以上五万元以下罚款。"
     scopeNote := "只核第85条罚款区间；责令停止试验不在本结论内。"
     externalFacts := ["是否在种子生产基地进行检疫性有害生物接种试验"] },
   fun x0 => match x0 with | .established => some ⟨500000, 5000000⟩ | _ => none⟩
theorem article85_established :
    article85.expected .established = some ⟨500000, 5000000⟩ ∧ (500000 : Int) ≤ 5000000 := by
  decide
theorem article85_gates :
    article85.expected .negated = none ∧
      article85.expected .undetermined = none := by
  decide
theorem article85_fine_characterization (act : FactStatus) (range : FineRange) :
    article85.expected act = some range ↔
      act = .established ∧ range = ⟨500000, 5000000⟩ := by
  cases act <;> simp [article85, eq_comm]
theorem article85_fine_bounds (act : FactStatus) (range : FineRange) :
    article85.expected act = some range →
      range.floor = 500000 ∧ range.ceiling = 5000000 ∧ range.floor ≤ range.ceiling := by
  intro h
  rw [article85_fine_characterization] at h
  obtain ⟨-, rfl⟩ := h
  exact ⟨rfl, rfl, by decide⟩
/-- 罚款区间、停产停业整顿裁量触发与治安管理处罚转致触发结论。 -/
@[legal_model] structure Article86Result where
  fine : Option FineRange
  suspensionTrigger : FactStatus
  referralTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def article86 :
    LegalModel (FactStatus → FactStatus → Article86Result) :=
  ⟨{ source := .inEdition ⟨"cn_05_031", "2022-03-01"⟩ 86 "1"
        "违反本法第四十九条规定，拒绝、阻挠农业农村、林业草原主管部门依法实施监督检查的，处二千元以上五万元以下罚款，可以责令停产停业整顿；构成违反治安管理行为的，由公安机关依法给予治安管理处罚。"
     methods := [.literal]
     conclusion := "拒绝、阻挠农业农村、林业草原主管部门依法实施监督检查的，处二千元以上五万元以下罚款，可以责令停产停业整顿的裁量触发成立；构成违反治安管理行为的，触发由公安机关依法给予治安管理处罚。"
     scopeNote := "只核第86条罚款区间、停产停业整顿裁量触发与治安管理处罚转致触发；拒绝阻挠与构成违反治安管理行为逐项独立入参。"
     externalFacts := ["是否拒绝、阻挠农业农村、林业草原主管部门依法实施监督检查",
       "是否构成违反治安管理行为"] },
   fun obstruct security => ⟨match obstruct with | .established => some ⟨200000, 5000000⟩ | _ => none, obstruct, obstruct.and security⟩⟩
theorem article86_established :
    (article86.expected .established .established).fine = some ⟨200000, 5000000⟩ ∧
      (article86.expected .established .negated).suspensionTrigger = .established ∧
      (article86.expected .established .established).referralTrigger = .established := by
  decide
theorem article86_gates :
    (article86.expected .negated .established).fine = none ∧
      (article86.expected .undetermined .established).fine = none ∧
      (article86.expected .established .undetermined).referralTrigger = .undetermined := by
  decide
theorem article86_fine_characterization (obstruct security : FactStatus) (range : FineRange) :
    (article86.expected obstruct security).fine = some range ↔
      obstruct = .established ∧ range = ⟨200000, 5000000⟩ := by
  cases obstruct <;> cases security <;> simp [article86, FactStatus.and, eq_comm]
theorem article86_suspensionTrigger_iff (obstruct security : FactStatus) :
    (article86.expected obstruct security).suspensionTrigger = .established ↔
      obstruct = .established := by
  cases obstruct <;> cases security <;> simp [article86]
theorem article86_referralTrigger_iff (obstruct security : FactStatus) :
    (article86.expected obstruct security).referralTrigger = .established ↔
      obstruct = .established ∧ security = .established := by
  cases obstruct <;> cases security <;> simp [article86, FactStatus.and]
