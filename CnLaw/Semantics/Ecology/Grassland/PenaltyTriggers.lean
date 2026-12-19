import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国草原法》第63至66、68、70至72条 · 罚款倍数、档次与处罚触发

2021年4月29日施行本（版本键2021-04-29），全法共75条。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Ecology.S003）。

本专题只核八条：第63条无权批准、超越批准权限或者
违反法律规定的程序批准征收、征用、使用草原的刑事
责任、行政处分触发，以及非法批准的草原收回与拒不
归还以非法使用草原论处的触发；第64条买卖或者以
其他形式非法转让草原的责令限期改正、没收违法所得
触发与违法所得一倍以上五倍以下罚款；第65条未经
批准或者采取欺骗手段骗取批准非法使用草原的责令
退还、限期拆除恢复植被触发与被非法使用前三年平均
产值六倍以上十二倍以下罚款；第66条非法开垦草原的
停止违法行为限期恢复植被、没收、赔偿触发与违法
所得一倍以上五倍以下、没有违法所得五万元以下罚款；
第68条未经批准或者未按照规定的时间、区域和采挖
方式采土、采砂、采石的停止、恢复、没收、赔偿触发
与可以并处违法所得一倍以上二倍以下、没有违法所得
可以并处二万元以下罚款；第70条机动车辆离开道路
行驶或者地质勘探、科学考察等活动未报告或者未按
报告区域路线行驶破坏草原植被的停止、恢复、赔偿
触发与可以并处被破坏前三年平均产值三倍以上九倍
以下罚款；第71条临时占用草原修建永久性建筑物、
构筑物的限期拆除与逾期强制拆除费用承担触发，以及
占用期届满不予恢复植被的限期恢复与逾期代为恢复
费用承担触发；第72条未经批准擅自改变草原保护、
建设、利用规划的限期改正与行政处分触发。

既有登记第69条不重证；第67条已有在审专题核验其
恢复植被衔接问题，不在本专题内重复。第63条非法
批准文件无效一句与第2款赔偿责任不在本专题结论内；
第73条镜像引文截断、只余授权尾句，不在本专题内；
第74条定义、第75条施行日期不在本专题内，不另写
本地日期比较。

金额约定：违法所得与三年平均产值均以整数分计，
罚款区间以整数分计、倍数与档次含本数；负金额为
非法输入，只使依赖该金额的罚款区间无结果、没收
触发保留未定，不污染不依赖金额的责令类触发。
没有违法所得的固定上限档下限为零分，表示条文
只规定上限；第64、65、70条基数为零时倍数区间
两端均为零，是倍数公式的算术结果，不另设固定档。
第68、70条「可以并处」为裁量罚款，区间表示裁量
可处范围，不表示必然处以罚款；第64至66条「并处」
为应当并处。构成犯罪与尚不够刑事处罚以同一刑事
事实的三态取反门控行政处罚：刑事事实未定时行政
罚款与责令触发保留未定，不编码为否定。并列行为、
并列批准类型逐项独立入参；附加事实未定时只影响
依赖该事实的区间或者触发。
-/

namespace CnLaw.Semantics.Ecology.Grassland.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 罚款区间：下限与上限，均以整数分计，含本数。 -/
@[legal_model] structure FineRange where
  floor : Int
  ceiling : Int
  deriving DecidableEq, Repr

/-- 罚款区间与两项触发结论。 -/
@[legal_model] structure FineTwoTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 罚款区间与三项触发结论。 -/
@[legal_model] structure FineThreeTriggerResult where
  fine : Option FineRange
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 两项触发结论。 -/
@[legal_model] structure TwoTriggerResult where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "门控事实确立时才给出罚款区间，未确立时无结果不编码零罚款"]
def gatedFine (status : FactStatus) (floor ceiling : Int) :
    Option FineRange :=
  match status with
  | .established => some ⟨floor, ceiling⟩
  | _ => none

@[legal_auxiliary "倍数罚款：基数为负的非法输入无结果，门控未确立无结果"]
def multipleFine (status : FactStatus) (low high base : Int) :
    Option FineRange :=
  if base < 0 then none else gatedFine status (low * base) (high * base)

@[legal_auxiliary "违法所得倍数罚款与没有违法所得固定上限档的分流，负所得无结果"]
def gainsFine (status : FactStatus) (low high cap gains : Int) :
    Option FineRange :=
  if gains < 0 then none
  else if gains = 0 then gatedFine status 0 cap
  else gatedFine status (low * gains) (high * gains)

@[legal_auxiliary "金额为正、为零、为负分别对应确立、否定、未定，供没收触发门控"]
def positiveStatus (amount : Int) : FactStatus :=
  if 0 < amount then .established
  else if amount = 0 then .negated
  else .undetermined

@[legal_auxiliary "门控罚款区间有结果的充要条件，供各条刻画证明"]
theorem gatedFine_eq_some_iff {status : FactStatus}
    {floor ceiling : Int} {range : FineRange} :
    gatedFine status floor ceiling = some range ↔
      status = .established ∧ range = ⟨floor, ceiling⟩ := by
  cases status <;> simp [gatedFine, eq_comm]

@[legal_auxiliary "倍数罚款有结果的充要条件，含负基数非法输入拦截"]
theorem multipleFine_eq_some_iff {status : FactStatus}
    {low high base : Int} {range : FineRange} :
    multipleFine status low high base = some range ↔
      status = .established ∧ 0 ≤ base ∧
        range = ⟨low * base, high * base⟩ := by
  by_cases hb : base < 0
  · simp [multipleFine, hb]
    omega
  · simp [multipleFine, hb, gatedFine_eq_some_iff]
    omega

@[legal_auxiliary "违法所得罚款有结果的充要条件，区分有所得倍数档与无所得固定上限档"]
theorem gainsFine_eq_some_iff {status : FactStatus}
    {low high cap gains : Int} {range : FineRange} :
    gainsFine status low high cap gains = some range ↔
      status = .established ∧
        ((0 < gains ∧ range = ⟨low * gains, high * gains⟩) ∨
          (gains = 0 ∧ range = ⟨0, cap⟩)) := by
  by_cases hneg : gains < 0
  · simp [gainsFine, hneg]
    omega
  · by_cases hzero : gains = 0
    · simp [gainsFine, hzero, gatedFine_eq_some_iff]
    · have hpos : 0 < gains := by omega
      simp [gainsFine, hneg, hzero, gatedFine_eq_some_iff, hpos]

@[legal_auxiliary "金额为正状态确立的充要条件"]
theorem positiveStatus_established_iff (amount : Int) :
    positiveStatus amount = .established ↔ 0 < amount := by
  by_cases hpos : 0 < amount
  · simp [positiveStatus, hpos]
  · by_cases hzero : amount = 0
    · simp [positiveStatus, hzero]
    · simp [positiveStatus, hpos, hzero]

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值取反确证条件，供尚不够刑事处罚门控的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]

@[legal_model] def article63 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 63 "1"
        "无权批准征收、征用、使用草原的单位或者个人非法批准征收、征用、使用草原的，超越批准权限非法批准征收、征用、使用草原的，或者违反法律规定的程序批准征收、征用、使用草原，构成犯罪的，依法追究刑事责任；尚不够刑事处罚的，依法给予行政处分。"
     methods := [.literal]
     conclusion := "无权批准、超越批准权限或者违反法律规定的程序批准征收、征用、使用草原任一确立且构成犯罪时触发依法追究刑事责任；尚不够刑事处罚时触发依法给予行政处分。"
     scopeNote := "只核第63条第1款第一句刑事责任与行政处分触发；三种非法批准类型逐项独立入参，文件无效与第2款赔偿不在本结论内。"
     externalFacts := ["是否无权批准征收、征用、使用草原",
       "是否超越批准权限非法批准征收、征用、使用草原",
       "是否违反法律规定的程序批准征收、征用、使用草原",
       "是否构成犯罪"] },
   fun noAuthority ultraVires procedural criminal =>
     let conduct := (noAuthority.or ultraVires).or procedural
     ⟨conduct.and criminal, conduct.and criminal.not⟩⟩

@[legal_model] def article63Recovery :
    LegalModel (FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 63 "1"
        "非法批准征收、征用、使用的草原应当收回，当事人拒不归还的，以非法使用草原论处。"
     methods := [.literal]
     conclusion := "非法批准征收、征用、使用的草原触发应当收回；当事人拒不归还时触发以非法使用草原论处。"
     scopeNote := "只核第63条第1款第三句收回与拒不归还论处触发；非法批准事实以已确立的复合事实入参，三种批准类型的区分见 article63。"
     externalFacts := ["是否非法批准征收、征用、使用草原",
       "当事人是否拒不归还非法批准征收、征用、使用的草原"] },
   fun illegalApproval refusal => ⟨illegalApproval, illegalApproval.and refusal⟩⟩

@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 64 "1"
        "买卖或者以其他形式非法转让草原，构成犯罪的，依法追究刑事责任；尚不够刑事处罚的，由县级以上人民政府草原行政主管部门依据职权责令限期改正，没收违法所得，并处违法所得一倍以上五倍以下的罚款。"
     methods := [.literal]
     conclusion := "买卖或者以其他形式非法转让草原任一确立且尚不够刑事处罚时，触发责令限期改正与没收违法所得，并处违法所得一倍以上五倍以下的罚款。"
     scopeNote := "只核第64条责令限期改正、没收违法所得触发与倍数罚款区间；构成犯罪时行政处罚不触发，违法所得以整数分计、负值为非法输入。"
     externalFacts := ["是否买卖草原",
       "是否以其他形式非法转让草原",
       "是否构成犯罪",
       "违法所得（整数分）"] },
   fun sale otherTransfer criminal gains =>
     let gate := (sale.or otherTransfer).and criminal.not
     ⟨multipleFine gate 1 5 gains, gate, gate.and (positiveStatus gains)⟩⟩

@[legal_model] def article65 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Int → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 65 "1"
        "未经批准或者采取欺骗手段骗取批准，非法使用草原，构成犯罪的，依法追究刑事责任；尚不够刑事处罚的，由县级以上人民政府草原行政主管部门依据职权责令退还非法使用的草原，对违反草原保护、建设、利用规划擅自将草原改为建设用地的，限期拆除在非法使用的草原上新建的建筑物和其他设施，恢复草原植被，并处草原被非法使用前三年平均产值六倍以上十二倍以下的罚款。"
     methods := [.literal]
     conclusion := "未经批准或者采取欺骗手段骗取批准非法使用草原任一确立且尚不够刑事处罚时，触发责令退还非法使用的草原，并处草原被非法使用前三年平均产值六倍以上十二倍以下的罚款；擅自将草原改为建设用地的，另触发限期拆除新建建筑物和其他设施、恢复草原植被。"
     scopeNote := "只核第65条责令退还、限期拆除恢复植被触发与倍数罚款区间；三年平均产值以整数分计、负值为非法输入，改为建设用地事实未定不污染退还触发与罚款区间。"
     externalFacts := ["是否未经批准非法使用草原",
       "是否采取欺骗手段骗取批准非法使用草原",
       "是否构成犯罪",
       "是否违反草原保护、建设、利用规划擅自将草原改为建设用地",
       "草原被非法使用前三年平均产值（整数分）"] },
   fun unapproved deception criminal changedToConstruction avgOutput =>
     let gate := (unapproved.or deception).and criminal.not
     ⟨multipleFine gate 6 12 avgOutput, gate, gate.and changedToConstruction⟩⟩

@[legal_model] def article66 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 66 "1"
        "非法开垦草原，构成犯罪的，依法追究刑事责任；尚不够刑事处罚的，由县级以上人民政府草原行政主管部门依据职权责令停止违法行为，限期恢复植被，没收非法财物和违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得的，并处五万元以下的罚款；给草原所有者或者使用者造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "非法开垦草原且尚不够刑事处罚时，触发责令停止违法行为、限期恢复植被与没收非法财物和违法所得，并处违法所得一倍以上五倍以下的罚款；没有违法所得的，并处五万元以下的罚款；给草原所有者或者使用者造成损失的，触发依法承担赔偿责任。"
     scopeNote := "只核第66条停止恢复、没收、赔偿触发与罚款区间；违法所得以整数分计、负值为非法输入，没有违法所得档下限为零分，赔偿触发不以尚不够刑事处罚为前提的口径待法学复核。"
     externalFacts := ["是否非法开垦草原",
       "是否构成犯罪",
       "违法所得（整数分）",
       "是否给草原所有者或者使用者造成损失"] },
   fun reclamation criminal gains loss =>
     let gate := reclamation.and criminal.not
     ⟨gainsFine gate 1 5 5000000 gains, gate,
       gate.and (positiveStatus gains), reclamation.and loss⟩⟩

@[legal_model] def article68 :
    LegalModel (FactStatus → FactStatus → Int → FactStatus → FineThreeTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 68 "1"
        "未经批准或者未按照规定的时间、区域和采挖方式在草原上进行采土、采砂、采石等活动的，由县级人民政府草原行政主管部门责令停止违法行为，限期恢复植被，没收非法财物和违法所得，可以并处违法所得一倍以上二倍以下的罚款；没有违法所得的，可以并处二万元以下的罚款；给草原所有者或者使用者造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "未经批准或者未按照规定的时间、区域和采挖方式在草原上进行采土、采砂、采石等活动任一确立时，触发责令停止违法行为、限期恢复植被与没收非法财物和违法所得，可以并处违法所得一倍以上二倍以下的罚款；没有违法所得的，可以并处二万元以下的罚款；给草原所有者或者使用者造成损失的，触发依法承担赔偿责任。"
     scopeNote := "只核第68条停止恢复、没收、赔偿触发与裁量罚款区间；违法所得以整数分计、负值为非法输入，没有违法所得档下限为零分，区间为裁量可处范围。"
     externalFacts := ["是否未经批准在草原上进行采土、采砂、采石等活动",
       "是否未按照规定的时间、区域和采挖方式在草原上进行采土、采砂、采石等活动",
       "违法所得（整数分）",
       "是否给草原所有者或者使用者造成损失"] },
   fun unapproved noncompliant gains loss =>
     let conduct := unapproved.or noncompliant
     ⟨gainsFine conduct 1 2 2000000 gains, conduct,
       conduct.and (positiveStatus gains), conduct.and loss⟩⟩

@[legal_model] def article70 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → FactStatus → FineTwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 70 "1"
        "非抢险救灾和牧民搬迁的机动车辆离开道路在草原上行驶，或者从事地质勘探、科学考察等活动，未事先向所在地县级人民政府草原行政主管部门报告或者未按照报告的行驶区域和行驶路线在草原上行驶，破坏草原植被的，由县级人民政府草原行政主管部门责令停止违法行为，限期恢复植被，可以并处草原被破坏前三年平均产值三倍以上九倍以下的罚款；给草原所有者或者使用者造成损失的，依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "非抢险救灾和牧民搬迁的机动车辆离开道路在草原上行驶，或者地质勘探、科学考察等活动未事先报告或者未按照报告的行驶区域和行驶路线行驶，任一确立且破坏草原植被时，触发责令停止违法行为、限期恢复植被，可以并处草原被破坏前三年平均产值三倍以上九倍以下的罚款；给草原所有者或者使用者造成损失的，触发依法承担赔偿责任。"
     scopeNote := "只核第70条停止恢复、赔偿触发与裁量罚款区间；两类行驶行为逐项独立入参并共同以破坏草原植被为前提，三年平均产值以整数分计、负值为非法输入。"
     externalFacts := ["是否非抢险救灾和牧民搬迁的机动车辆离开道路在草原上行驶",
       "是否从事地质勘探、科学考察等活动未事先向所在地县级人民政府草原行政主管部门报告或者未按照报告的行驶区域和行驶路线在草原上行驶",
       "是否破坏草原植被",
       "草原被破坏前三年平均产值（整数分）",
       "是否给草原所有者或者使用者造成损失"] },
   fun vehicle exploration damage avgOutput loss =>
     let gate := (vehicle.or exploration).and damage
     ⟨multipleFine gate 3 9 avgOutput, gate, gate.and loss⟩⟩

@[legal_model] def article71Demolition :
    LegalModel (FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 71 "1"
        "在临时占用的草原上修建永久性建筑物、构筑物的，由县级以上地方人民政府草原行政主管部门依据职权责令限期拆除；逾期不拆除的，依法强制拆除，所需费用由违法者承担。"
     methods := [.literal]
     conclusion := "在临时占用的草原上修建永久性建筑物、构筑物时触发责令限期拆除；逾期不拆除时触发依法强制拆除且所需费用由违法者承担。"
     scopeNote := "只核第71条第1款限期拆除与强制拆除费用承担触发；逾期事实未定不污染限期拆除触发。"
     externalFacts := ["是否在临时占用的草原上修建永久性建筑物、构筑物",
       "是否逾期不拆除"] },
   fun building overdue => ⟨building, building.and overdue⟩⟩

@[legal_model] def article71Restoration :
    LegalModel (FactStatus → FactStatus → FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 71 "2"
        "临时占用草原，占用期届满，用地单位不予恢复草原植被的，由县级以上地方人民政府草原行政主管部门依据职权责令限期恢复；逾期不恢复的，由县级以上地方人民政府草原行政主管部门代为恢复，所需费用由违法者承担。"
     methods := [.literal]
     conclusion := "临时占用草原占用期届满且用地单位不予恢复草原植被时触发责令限期恢复；逾期不恢复时触发由草原行政主管部门代为恢复且所需费用由违法者承担。"
     scopeNote := "只核第71条第2款限期恢复与代为恢复费用承担触发；占用期届满与不予恢复两项事实共同门控限期恢复。"
     externalFacts := ["临时占用草原是否占用期届满",
       "用地单位是否不予恢复草原植被",
       "是否逾期不恢复"] },
   fun expired notRestored overdue =>
     let gate := expired.and notRestored
     ⟨gate, gate.and overdue⟩⟩

@[legal_model] def article72 :
    LegalModel (FactStatus → TwoTriggerResult) :=
  ⟨{ source := .inEdition ⟨"cn_07_003", "2021-04-29"⟩ 72 "1"
        "未经批准，擅自改变草原保护、建设、利用规划的，由县级以上人民政府责令限期改正；对直接负责的主管人员和其他直接责任人员，依法给予行政处分。"
     methods := [.literal]
     conclusion := "未经批准擅自改变草原保护、建设、利用规划时，触发责令限期改正，并对直接负责的主管人员和其他直接责任人员依法给予行政处分。"
     scopeNote := "只核第72条限期改正与行政处分触发；处分对象为直接负责的主管人员和其他直接责任人员，处分种类不在本结论内。"
     externalFacts := ["是否未经批准擅自改变草原保护、建设、利用规划"] },
   fun conduct => ⟨conduct, conduct⟩⟩

theorem article63_established :
    (article63.expected .established .negated .negated
        .established).firstTrigger = .established ∧
      (article63.expected .negated .established .negated
        .negated).secondTrigger = .established ∧
      (article63.expected .negated .negated .established
        .negated).secondTrigger = .established := by
  decide
theorem article63_gates :
    (article63.expected .established .negated .negated
        .undetermined).firstTrigger = .undetermined ∧
      (article63.expected .established .negated .negated
        .undetermined).secondTrigger = .undetermined ∧
      (article63.expected .negated .negated .negated
        .established).firstTrigger = .negated ∧
      (article63.expected .undetermined .negated .negated
        .negated).secondTrigger = .undetermined ∧
      (article63.expected .established .undetermined .negated
        .negated).secondTrigger = .established := by
  decide
theorem article63_triggers_iff (noAuthority ultraVires procedural
    criminal : FactStatus) :
    (article63.expected noAuthority ultraVires procedural
        criminal).firstTrigger = .established ∧
      (article63.expected noAuthority ultraVires procedural
        criminal).secondTrigger = .established ↔
      (noAuthority = .established ∨ ultraVires = .established ∨
        procedural = .established) ∧ criminal = .established ∧
        criminal = .negated := by
  change (((noAuthority.or ultraVires).or procedural).and criminal =
        .established ∧
      ((noAuthority.or ultraVires).or procedural).and criminal.not =
        .established) ↔ _
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_not_established_iff, or_assoc, and_assoc, and_left_comm]
theorem article63_criminal_discipline_exclusive (noAuthority ultraVires
    procedural criminal : FactStatus) :
    ¬ ((article63.expected noAuthority ultraVires procedural
        criminal).firstTrigger = .established ∧
      (article63.expected noAuthority ultraVires procedural
        criminal).secondTrigger = .established) := by
  rw [article63_triggers_iff]
  rintro ⟨-, h1, h2⟩
  rw [h1] at h2
  exact FactStatus.noConfusion h2
theorem article63Recovery_established :
    (article63Recovery.expected .established
        .established).firstTrigger = .established ∧
      (article63Recovery.expected .established
        .established).secondTrigger = .established := by
  decide
theorem article63Recovery_gates :
    (article63Recovery.expected .established
        .undetermined).firstTrigger = .established ∧
      (article63Recovery.expected .established
        .undetermined).secondTrigger = .undetermined ∧
      (article63Recovery.expected .negated
        .established).secondTrigger = .negated ∧
      (article63Recovery.expected .undetermined
        .established).secondTrigger = .undetermined := by
  decide
theorem article63Recovery_triggers_iff (illegalApproval refusal :
    FactStatus) :
    (article63Recovery.expected illegalApproval
        refusal).firstTrigger = .established ∧
      (article63Recovery.expected illegalApproval
        refusal).secondTrigger = .established ↔
      illegalApproval = .established ∧ refusal = .established := by
  change (illegalApproval = .established ∧
      illegalApproval.and refusal = .established) ↔ _
  simp [factStatus_and_established_iff]
theorem article63Recovery_no_approval_no_illegal_use
    (refusal : FactStatus) :
    (article63Recovery.expected .negated refusal).secondTrigger =
      .negated := by
  cases refusal <;> decide
theorem article64_established :
    (article64.expected .established .negated .negated
        10000).fine = some ⟨10000, 50000⟩ ∧
      (article64.expected .negated .established .negated
        10000).fine = some ⟨10000, 50000⟩ ∧
      (article64.expected .established .negated .negated
        10000).secondTrigger = .established := by
  decide
theorem article64_gates :
    (article64.expected .established .negated .established
        10000).fine = none ∧
      (article64.expected .established .negated .undetermined
        10000).fine = none ∧
      (article64.expected .established .negated .undetermined
        10000).firstTrigger = .undetermined ∧
      (article64.expected .established .negated .negated
        (-1)).fine = none ∧
      (article64.expected .established .negated .negated
        (-1)).firstTrigger = .established ∧
      (article64.expected .established .negated .negated
        (-1)).secondTrigger = .undetermined ∧
      (article64.expected .established .negated .negated
        0).fine = some ⟨0, 0⟩ ∧
      (article64.expected .established .negated .negated
        0).secondTrigger = .negated := by
  decide
theorem article64_fine_characterization (sale otherTransfer criminal :
    FactStatus) (gains : Int) (range : FineRange) :
    (article64.expected sale otherTransfer criminal gains).fine =
        some range ↔
      (sale = .established ∨ otherTransfer = .established) ∧
        criminal = .negated ∧ 0 ≤ gains ∧
        range = ⟨1 * gains, 5 * gains⟩ := by
  change multipleFine ((sale.or otherTransfer).and criminal.not) 1 5
      gains = some range ↔ _
  rw [multipleFine_eq_some_iff]
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_not_established_iff, and_assoc, and_left_comm]
theorem article64_triggers_iff (sale otherTransfer criminal :
    FactStatus) (gains : Int) :
    (article64.expected sale otherTransfer criminal
        gains).firstTrigger = .established ∧
      (article64.expected sale otherTransfer criminal
        gains).secondTrigger = .established ↔
      (sale = .established ∨ otherTransfer = .established) ∧
        criminal = .negated ∧ 0 < gains := by
  change (((sale.or otherTransfer).and criminal.not) = .established ∧
      ((sale.or otherTransfer).and criminal.not).and
        (positiveStatus gains) = .established) ↔ _
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_not_established_iff, positiveStatus_established_iff,
    and_assoc, and_left_comm]
theorem article65_established :
    (article65.expected .established .negated .negated .established
        10000).fine = some ⟨60000, 120000⟩ ∧
      (article65.expected .negated .established .negated .negated
        10000).fine = some ⟨60000, 120000⟩ ∧
      (article65.expected .established .negated .negated .established
        10000).secondTrigger = .established := by
  decide
theorem article65_gates :
    (article65.expected .established .negated .established .established
        10000).fine = none ∧
      (article65.expected .established .negated .undetermined .negated
        10000).firstTrigger = .undetermined ∧
      (article65.expected .established .negated .negated .undetermined
        10000).fine = some ⟨60000, 120000⟩ ∧
      (article65.expected .established .negated .negated .undetermined
        10000).secondTrigger = .undetermined ∧
      (article65.expected .established .negated .negated .established
        (-1)).fine = none ∧
      (article65.expected .established .negated .negated .established
        (-1)).firstTrigger = .established := by
  decide
theorem article65_fine_characterization (unapproved deception criminal
    changedToConstruction : FactStatus) (avgOutput : Int)
    (range : FineRange) :
    (article65.expected unapproved deception criminal
        changedToConstruction avgOutput).fine = some range ↔
      (unapproved = .established ∨ deception = .established) ∧
        criminal = .negated ∧ 0 ≤ avgOutput ∧
        range = ⟨6 * avgOutput, 12 * avgOutput⟩ := by
  change multipleFine ((unapproved.or deception).and criminal.not) 6 12
      avgOutput = some range ↔ _
  rw [multipleFine_eq_some_iff]
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_not_established_iff, and_assoc, and_left_comm]
theorem article65_triggers_iff (unapproved deception criminal
    changedToConstruction : FactStatus) (avgOutput : Int) :
    (article65.expected unapproved deception criminal
        changedToConstruction avgOutput).firstTrigger = .established ∧
      (article65.expected unapproved deception criminal
        changedToConstruction avgOutput).secondTrigger =
        .established ↔
      (unapproved = .established ∨ deception = .established) ∧
        criminal = .negated ∧
        changedToConstruction = .established := by
  change (((unapproved.or deception).and criminal.not) = .established ∧
      ((unapproved.or deception).and criminal.not).and
        changedToConstruction = .established) ↔ _
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    factStatus_not_established_iff, and_assoc, and_left_comm]
theorem article66_established :
    (article66.expected .established .negated 10000
        .established).fine = some ⟨10000, 50000⟩ ∧
      (article66.expected .established .negated 0
        .negated).fine = some ⟨0, 5000000⟩ ∧
      (article66.expected .established .negated 10000
        .established).thirdTrigger = .established := by
  decide
theorem article66_gates :
    (article66.expected .established .established 10000
        .established).fine = none ∧
      (article66.expected .established .established 10000
        .established).thirdTrigger = .established ∧
      (article66.expected .established .undetermined 10000
        .negated).fine = none ∧
      (article66.expected .established .negated (-1)
        .negated).fine = none ∧
      (article66.expected .established .negated (-1)
        .negated).firstTrigger = .established ∧
      (article66.expected .established .negated (-1)
        .negated).secondTrigger = .undetermined ∧
      (article66.expected .established .negated 0
        .negated).secondTrigger = .negated := by
  decide
theorem article66_fine_characterization (reclamation criminal :
    FactStatus) (gains : Int) (loss : FactStatus)
    (range : FineRange) :
    (article66.expected reclamation criminal gains loss).fine =
        some range ↔
      reclamation = .established ∧ criminal = .negated ∧
        ((0 < gains ∧ range = ⟨1 * gains, 5 * gains⟩) ∨
          (gains = 0 ∧ range = ⟨0, 5000000⟩)) := by
  change gainsFine (reclamation.and criminal.not) 1 5 5000000 gains =
      some range ↔ _
  rw [gainsFine_eq_some_iff]
  simp [factStatus_and_established_iff,
    factStatus_not_established_iff, and_assoc]
theorem article66_triggers_iff (reclamation criminal : FactStatus)
    (gains : Int) (loss : FactStatus) :
    (article66.expected reclamation criminal gains
        loss).firstTrigger = .established ∧
      (article66.expected reclamation criminal gains
        loss).secondTrigger = .established ∧
      (article66.expected reclamation criminal gains
        loss).thirdTrigger = .established ↔
      reclamation = .established ∧ criminal = .negated ∧
        0 < gains ∧ loss = .established := by
  change ((reclamation.and criminal.not) = .established ∧
      (reclamation.and criminal.not).and (positiveStatus gains) =
        .established ∧
      reclamation.and loss = .established) ↔ _
  simp [factStatus_and_established_iff,
    factStatus_not_established_iff, positiveStatus_established_iff,
    and_assoc, and_left_comm]
theorem article68_established :
    (article68.expected .established .negated 10000
        .established).fine = some ⟨10000, 20000⟩ ∧
      (article68.expected .negated .established 0
        .negated).fine = some ⟨0, 2000000⟩ ∧
      (article68.expected .established .negated 10000
        .established).thirdTrigger = .established := by
  decide
theorem article68_gates :
    (article68.expected .undetermined .negated 10000
        .negated).fine = none ∧
      (article68.expected .established .undetermined 10000
        .negated).fine = some ⟨10000, 20000⟩ ∧
      (article68.expected .established .negated (-1)
        .negated).fine = none ∧
      (article68.expected .established .negated (-1)
        .negated).firstTrigger = .established ∧
      (article68.expected .established .negated (-1)
        .negated).secondTrigger = .undetermined ∧
      (article68.expected .negated .negated 10000
        .established).thirdTrigger = .negated := by
  decide
theorem article68_fine_characterization (unapproved noncompliant :
    FactStatus) (gains : Int) (loss : FactStatus)
    (range : FineRange) :
    (article68.expected unapproved noncompliant gains loss).fine =
        some range ↔
      (unapproved = .established ∨ noncompliant = .established) ∧
        ((0 < gains ∧ range = ⟨1 * gains, 2 * gains⟩) ∨
          (gains = 0 ∧ range = ⟨0, 2000000⟩)) := by
  change gainsFine (unapproved.or noncompliant) 1 2 2000000 gains =
      some range ↔ _
  rw [gainsFine_eq_some_iff]
  simp [factStatus_or_established_iff]
theorem article68_triggers_iff (unapproved noncompliant : FactStatus)
    (gains : Int) (loss : FactStatus) :
    (article68.expected unapproved noncompliant gains
        loss).firstTrigger = .established ∧
      (article68.expected unapproved noncompliant gains
        loss).secondTrigger = .established ∧
      (article68.expected unapproved noncompliant gains
        loss).thirdTrigger = .established ↔
      (unapproved = .established ∨ noncompliant = .established) ∧
        0 < gains ∧ loss = .established := by
  change ((unapproved.or noncompliant) = .established ∧
      (unapproved.or noncompliant).and (positiveStatus gains) =
        .established ∧
      (unapproved.or noncompliant).and loss = .established) ↔ _
  simp only [factStatus_and_established_iff, factStatus_or_established_iff,
    positiveStatus_established_iff]
  constructor
  · rintro ⟨hA, ⟨⟨-, hB⟩, -, hC⟩⟩
    exact ⟨hA, hB, hC⟩
  · rintro ⟨hA, hB, hC⟩
    exact ⟨hA, ⟨hA, hB⟩, hA, hC⟩
theorem article70_established :
    (article70.expected .established .negated .established 10000
        .established).fine = some ⟨30000, 90000⟩ ∧
      (article70.expected .negated .established .established 10000
        .negated).fine = some ⟨30000, 90000⟩ ∧
      (article70.expected .established .negated .established 10000
        .established).secondTrigger = .established := by
  decide
theorem article70_gates :
    (article70.expected .established .negated .negated 10000
        .established).fine = none ∧
      (article70.expected .established .negated .undetermined 10000
        .negated).fine = none ∧
      (article70.expected .established .negated .undetermined 10000
        .negated).firstTrigger = .undetermined ∧
      (article70.expected .established .negated .established (-1)
        .negated).fine = none ∧
      (article70.expected .established .negated .established (-1)
        .negated).firstTrigger = .established ∧
      (article70.expected .established .undetermined .established 10000
        .undetermined).fine = some ⟨30000, 90000⟩ ∧
      (article70.expected .established .undetermined .established 10000
        .undetermined).secondTrigger = .undetermined := by
  decide
theorem article70_fine_characterization (vehicle exploration damage :
    FactStatus) (avgOutput : Int) (loss : FactStatus)
    (range : FineRange) :
    (article70.expected vehicle exploration damage avgOutput
        loss).fine = some range ↔
      (vehicle = .established ∨ exploration = .established) ∧
        damage = .established ∧ 0 ≤ avgOutput ∧
        range = ⟨3 * avgOutput, 9 * avgOutput⟩ := by
  change multipleFine ((vehicle.or exploration).and damage) 3 9
      avgOutput = some range ↔ _
  rw [multipleFine_eq_some_iff]
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    and_assoc, and_left_comm]
theorem article70_triggers_iff (vehicle exploration damage :
    FactStatus) (avgOutput : Int) (loss : FactStatus) :
    (article70.expected vehicle exploration damage avgOutput
        loss).firstTrigger = .established ∧
      (article70.expected vehicle exploration damage avgOutput
        loss).secondTrigger = .established ↔
      (vehicle = .established ∨ exploration = .established) ∧
        damage = .established ∧ loss = .established := by
  change (((vehicle.or exploration).and damage) = .established ∧
      ((vehicle.or exploration).and damage).and loss =
        .established) ↔ _
  simp [factStatus_and_established_iff, factStatus_or_established_iff,
    and_assoc, and_left_comm]
theorem article71Demolition_established :
    (article71Demolition.expected .established
        .established).firstTrigger = .established ∧
      (article71Demolition.expected .established
        .established).secondTrigger = .established := by
  decide
theorem article71Demolition_gates :
    (article71Demolition.expected .established
        .undetermined).firstTrigger = .established ∧
      (article71Demolition.expected .established
        .undetermined).secondTrigger = .undetermined ∧
      (article71Demolition.expected .negated
        .established).secondTrigger = .negated := by
  decide
theorem article71Demolition_triggers_iff (building overdue :
    FactStatus) :
    (article71Demolition.expected building overdue).firstTrigger =
        .established ∧
      (article71Demolition.expected building overdue).secondTrigger =
        .established ↔
      building = .established ∧ overdue = .established := by
  change (building = .established ∧
      building.and overdue = .established) ↔ _
  simp [factStatus_and_established_iff]
theorem article71Demolition_no_building_no_forced (overdue :
    FactStatus) :
    (article71Demolition.expected .negated overdue).secondTrigger =
      .negated := by
  cases overdue <;> decide
theorem article71Restoration_established :
    (article71Restoration.expected .established .established
        .established).firstTrigger = .established ∧
      (article71Restoration.expected .established .established
        .established).secondTrigger = .established := by
  decide
theorem article71Restoration_gates :
    (article71Restoration.expected .established .established
        .undetermined).firstTrigger = .established ∧
      (article71Restoration.expected .established .established
        .undetermined).secondTrigger = .undetermined ∧
      (article71Restoration.expected .negated .established
        .established).firstTrigger = .negated ∧
      (article71Restoration.expected .established .undetermined
        .established).firstTrigger = .undetermined := by
  decide
theorem article71Restoration_triggers_iff (expired notRestored
    overdue : FactStatus) :
    (article71Restoration.expected expired notRestored
        overdue).firstTrigger = .established ∧
      (article71Restoration.expected expired notRestored
        overdue).secondTrigger = .established ↔
      expired = .established ∧ notRestored = .established ∧
        overdue = .established := by
  change ((expired.and notRestored) = .established ∧
      (expired.and notRestored).and overdue = .established) ↔ _
  simp [factStatus_and_established_iff, and_assoc, and_left_comm]
theorem article71Restoration_not_expired_no_substitute
    (notRestored overdue : FactStatus) :
    (article71Restoration.expected .negated notRestored
        overdue).secondTrigger = .negated := by
  cases notRestored <;> cases overdue <;> decide
theorem article72_established :
    (article72.expected .established).firstTrigger = .established ∧
      (article72.expected .established).secondTrigger =
        .established := by
  decide
theorem article72_gates :
    (article72.expected .negated).firstTrigger = .negated ∧
      (article72.expected .negated).secondTrigger = .negated ∧
      (article72.expected .undetermined).firstTrigger =
        .undetermined ∧
      (article72.expected .undetermined).secondTrigger =
        .undetermined := by
  decide
theorem article72_triggers_iff (conduct : FactStatus) :
    (article72.expected conduct).firstTrigger = .established ∧
      (article72.expected conduct).secondTrigger = .established ↔
      conduct = .established := by
  change (conduct = .established ∧ conduct = .established) ↔ _
  simp
theorem article72_triggers_equal (conduct : FactStatus) :
    (article72.expected conduct).firstTrigger =
      (article72.expected conduct).secondTrigger := by
  cases conduct <;> decide

end CnLaw.Semantics.Ecology.Grassland.PenaltyTriggers
