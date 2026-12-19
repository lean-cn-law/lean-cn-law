import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国建筑法》第64至74、76至80条 · 处罚触发与责任门控

2019年4月23日第二次修正并施行本（版本键2019-04-23，
与既有 Construction 模块一致），全法共85条。原文逐字
核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S029）。

本专题只核十六条：第64条未取得施工许可证或者开工
报告未经批准擅自施工的改正、停止施工与罚款裁量；
第65条发包给不具资质条件者或肢解发包、超越资质
等级承揽、未取得资质证书承揽、以欺骗手段取得资质
证书的处罚；第66条转让、出借资质证书或者以其他
方式允许他人以本企业名义承揽的处罚与连带赔偿；
第67条转包、违法分包的处罚与连带赔偿；第68条
工程发包与承包中索贿、受贿、行贿的刑事与非刑事
处罚及行贿承包单位的附加裁量；第69条监理串通
弄虚作假、降低工程质量的处罚、连带赔偿与刑事责任，
转让监理业务的处罚；第70条涉及建筑主体或者承重
结构变动装修擅自施工的处罚与赔偿；第71条安全
事故隐患不消除的处罚与管理人员违章指挥、强令冒险
作业的刑事责任；第72条建设单位要求违反质量、
安全标准降低工程质量的处罚；第73条设计单位不按
标准设计的处罚、事故处罚与赔偿；第74条偷工减料、
使用不合格材料构配件设备等施工行为的处罚、返工
修理赔偿与刑事责任；第76条其他行政处罚决定机关
与吊销资质后吊销营业执照；第77条对不具资质条件
单位颁发资质证书的收回、处分与刑事责任；第78条
政府工作人员限定发包给指定承包单位的改正与刑事
责任；第79条违规颁发施工许可证、出具质量合格
文件或者按合格工程验收的改正、处分、刑事与赔偿；
第80条合理使用寿命内质量不合格损害的赔偿请求。

既有登记第7、8、9、10、11、24、25、26、27、28、29、
34、35、45、75条不重证，故第75条保修处罚不在本
专题内；第81条适用范围、第82条收费禁止、第83条
参照与不适用、第84条军用房屋办法、第85条施行
均不在本专题内，施行条款不另写本地日期比较。

本法罚则只写「处以罚款」「并处罚款」「可以处以罚款」
而不规定幅度，故只核处罚与责任触发，不建模罚款
金额、不虚构区间。「可以」为裁量，触发表示裁量
可处。并列行为、并列主体、并列对象逐项独立入参；
情节严重、有违法所得、造成损失、构成犯罪等附加
事实未定时只影响依赖该事实的结论，强三值析取中
任一分支确立时结论即确立，不把未定当作否定。
多项结论依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Economic.Construction.PenaltyTriggers
open CnLaw CnLaw.Organization

/-- 两项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 三项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 四项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 五项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuint where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  fifthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]


@[legal_model] def article64 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 64 "1"
        "违反本法规定，未取得施工许可证或者开工报告未经批准擅自施工的，责令改正，对不符合开工条件的责令停止施工，可以处以罚款。"
     methods := [.literal]
     conclusion := "未取得施工许可证擅自施工，或者开工报告未经批准擅自施工任一确立时，触发责令改正与可以处以罚款的裁量；不符合开工条件另触发责令停止施工。"
     scopeNote := "只核第64条责令改正、责令停止施工与罚款裁量三项触发，依次为第一至第三项结论；罚款无幅度规定，不建模金额；不符合开工条件未定不污染责令改正与罚款裁量触发。"
     externalFacts := ["是否未取得施工许可证擅自施工",
       "是否开工报告未经批准擅自施工",
       "是否不符合开工条件"] },
   fun noPermit unapproved nonconforming => ⟨(noPermit.or unapproved), ((noPermit.or unapproved).and nonconforming), (noPermit.or unapproved)⟩⟩

theorem article64_established :
    (article64.expected .established .established .established).firstTrigger = .established ∧
      (article64.expected .established .established .established).secondTrigger = .established ∧
      (article64.expected .established .established .established).thirdTrigger = .established := by
  decide

theorem article64_gates :
    (article64.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article64.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article64.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article64.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article64.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article64.expected .negated .negated .negated).thirdTrigger = .negated ∧
      (article64.expected .established .undetermined .undetermined).firstTrigger = .established ∧
      (article64.expected .established .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article64.expected .established .undetermined .undetermined).thirdTrigger = .established := by
  decide

theorem article64_characterization
    (noPermit : FactStatus) (unapproved : FactStatus) (nonconforming : FactStatus) :
    ((article64.expected noPermit unapproved nonconforming).firstTrigger = .established ↔
        (noPermit = .established ∨ unapproved = .established)) ∧
      ((article64.expected noPermit unapproved nonconforming).secondTrigger = .established ↔
        ((noPermit = .established ∨ unapproved = .established) ∧ nonconforming = .established)) ∧
      ((article64.expected noPermit unapproved nonconforming).thirdTrigger = .established ↔
        (noPermit = .established ∨ unapproved = .established)) := by
  simp [article64, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article65Paragraph1 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 65 "1"
        "发包单位将工程发包给不具有相应资质条件的承包单位的，或者违反本法规定将建筑工程肢解发包的，责令改正，处以罚款。"
     methods := [.literal]
     conclusion := "发包单位将工程发包给不具有相应资质条件的承包单位，或者违反本法规定将建筑工程肢解发包任一确立时，触发责令改正并处以罚款。"
     scopeNote := "只核第65条第1款责令改正与罚款两项触发，依次为第一、第二项结论；罚款无幅度规定，不建模金额；两类发包行为逐项独立入参。"
     externalFacts := ["发包单位是否将工程发包给不具有相应资质条件的承包单位",
       "是否违反本法规定将建筑工程肢解发包"] },
   fun awardUnqualified dismember => ⟨(awardUnqualified.or dismember), (awardUnqualified.or dismember)⟩⟩

theorem article65Paragraph1_established :
    (article65Paragraph1.expected .established .established).firstTrigger = .established ∧
      (article65Paragraph1.expected .established .established).secondTrigger = .established := by
  decide

theorem article65Paragraph1_gates :
    (article65Paragraph1.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article65Paragraph1.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article65Paragraph1.expected .negated .negated).firstTrigger = .negated ∧
      (article65Paragraph1.expected .negated .negated).secondTrigger = .negated ∧
      (article65Paragraph1.expected .established .undetermined).firstTrigger = .established ∧
      (article65Paragraph1.expected .established .undetermined).secondTrigger = .established := by
  decide

theorem article65Paragraph1_characterization
    (awardUnqualified : FactStatus) (dismember : FactStatus) :
    ((article65Paragraph1.expected awardUnqualified dismember).firstTrigger = .established ↔
        (awardUnqualified = .established ∨ dismember = .established)) ∧
      ((article65Paragraph1.expected awardUnqualified dismember).secondTrigger = .established ↔
        (awardUnqualified = .established ∨ dismember = .established)) := by
  simp [article65Paragraph1, factStatus_or_established_iff ]

@[legal_model] def article65Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerQuint) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 65 "2"
        "超越本单位资质等级承揽工程的，责令停止违法行为，处以罚款，可以责令停业整顿，降低资质等级；情节严重的，吊销资质证书；有违法所得的，予以没收。"
     methods := [.literal]
     conclusion := "超越本单位资质等级承揽工程时，触发责令停止违法行为、处以罚款与可以责令停业整顿、降低资质等级的裁量；情节严重另触发吊销资质证书，有违法所得另触发没收。"
     scopeNote := "只核第65条第2款五项触发，依次为停止违法行为、罚款、停业整顿或降低资质等级裁量、情节严重吊销、违法所得没收；罚款无幅度规定；情节严重与违法所得未定不污染前三项触发。"
     externalFacts := ["是否超越本单位资质等级承揽工程",
       "是否情节严重",
       "是否有违法所得"] },
   fun exceed serious illegalGain => ⟨exceed, exceed, exceed, (exceed.and serious), (exceed.and illegalGain)⟩⟩

theorem article65Paragraph2_established :
    (article65Paragraph2.expected .established .established .established).firstTrigger = .established ∧
      (article65Paragraph2.expected .established .established .established).secondTrigger = .established ∧
      (article65Paragraph2.expected .established .established .established).thirdTrigger = .established ∧
      (article65Paragraph2.expected .established .established .established).fourthTrigger = .established ∧
      (article65Paragraph2.expected .established .established .established).fifthTrigger = .established := by
  decide

theorem article65Paragraph2_gates :
    (article65Paragraph2.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article65Paragraph2.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article65Paragraph2.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article65Paragraph2.expected .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article65Paragraph2.expected .undetermined .undetermined .undetermined).fifthTrigger = .undetermined ∧
      (article65Paragraph2.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article65Paragraph2.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article65Paragraph2.expected .negated .negated .negated).thirdTrigger = .negated ∧
      (article65Paragraph2.expected .negated .negated .negated).fourthTrigger = .negated ∧
      (article65Paragraph2.expected .negated .negated .negated).fifthTrigger = .negated ∧
      (article65Paragraph2.expected .established .undetermined .undetermined).firstTrigger = .established ∧
      (article65Paragraph2.expected .established .undetermined .undetermined).secondTrigger = .established ∧
      (article65Paragraph2.expected .established .undetermined .undetermined).thirdTrigger = .established ∧
      (article65Paragraph2.expected .established .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article65Paragraph2.expected .established .undetermined .undetermined).fifthTrigger = .undetermined := by
  decide

theorem article65Paragraph2_characterization
    (exceed : FactStatus) (serious : FactStatus) (illegalGain : FactStatus) :
    ((article65Paragraph2.expected exceed serious illegalGain).firstTrigger = .established ↔
        exceed = .established) ∧
      ((article65Paragraph2.expected exceed serious illegalGain).secondTrigger = .established ↔
        exceed = .established) ∧
      ((article65Paragraph2.expected exceed serious illegalGain).thirdTrigger = .established ↔
        exceed = .established) ∧
      ((article65Paragraph2.expected exceed serious illegalGain).fourthTrigger = .established ↔
        (exceed = .established ∧ serious = .established)) ∧
      ((article65Paragraph2.expected exceed serious illegalGain).fifthTrigger = .established ↔
        (exceed = .established ∧ illegalGain = .established)) := by
  simp [article65Paragraph2, factStatus_and_established_iff ]

@[legal_model] def article65Paragraph3 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 65 "3"
        "未取得资质证书承揽工程的，予以取缔，并处罚款；有违法所得的，予以没收。"
     methods := [.literal]
     conclusion := "未取得资质证书承揽工程时，触发予以取缔并处罚款；有违法所得另触发没收。"
     scopeNote := "只核第65条第3款取缔、罚款与没收三项触发，依次为第一至第三项结论；罚款无幅度规定；违法所得未定不污染取缔与罚款触发。"
     externalFacts := ["是否未取得资质证书承揽工程",
       "是否有违法所得"] },
   fun noCertificate illegalGain => ⟨noCertificate, noCertificate, (noCertificate.and illegalGain)⟩⟩

theorem article65Paragraph3_established :
    (article65Paragraph3.expected .established .established).firstTrigger = .established ∧
      (article65Paragraph3.expected .established .established).secondTrigger = .established ∧
      (article65Paragraph3.expected .established .established).thirdTrigger = .established := by
  decide

theorem article65Paragraph3_gates :
    (article65Paragraph3.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article65Paragraph3.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article65Paragraph3.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article65Paragraph3.expected .negated .negated).firstTrigger = .negated ∧
      (article65Paragraph3.expected .negated .negated).secondTrigger = .negated ∧
      (article65Paragraph3.expected .negated .negated).thirdTrigger = .negated ∧
      (article65Paragraph3.expected .established .undetermined).firstTrigger = .established ∧
      (article65Paragraph3.expected .established .undetermined).secondTrigger = .established ∧
      (article65Paragraph3.expected .established .undetermined).thirdTrigger = .undetermined := by
  decide

theorem article65Paragraph3_characterization
    (noCertificate : FactStatus) (illegalGain : FactStatus) :
    ((article65Paragraph3.expected noCertificate illegalGain).firstTrigger = .established ↔
        noCertificate = .established) ∧
      ((article65Paragraph3.expected noCertificate illegalGain).secondTrigger = .established ↔
        noCertificate = .established) ∧
      ((article65Paragraph3.expected noCertificate illegalGain).thirdTrigger = .established ↔
        (noCertificate = .established ∧ illegalGain = .established)) := by
  simp [article65Paragraph3, factStatus_and_established_iff ]

@[legal_model] def article65Paragraph4 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 65 "4"
        "以欺骗手段取得资质证书的，吊销资质证书，处以罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "以欺骗手段取得资质证书时，触发吊销资质证书并处以罚款；构成犯罪另触发依法追究刑事责任。"
     scopeNote := "只核第65条第4款吊销、罚款与刑事责任三项触发，依次为第一至第三项结论；罚款无幅度规定；构成犯罪未定不污染吊销与罚款触发，不把未定当作不构成犯罪。"
     externalFacts := ["是否以欺骗手段取得资质证书",
       "是否构成犯罪"] },
   fun fraud crime => ⟨fraud, fraud, (fraud.and crime)⟩⟩

theorem article65Paragraph4_established :
    (article65Paragraph4.expected .established .established).firstTrigger = .established ∧
      (article65Paragraph4.expected .established .established).secondTrigger = .established ∧
      (article65Paragraph4.expected .established .established).thirdTrigger = .established := by
  decide

theorem article65Paragraph4_gates :
    (article65Paragraph4.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article65Paragraph4.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article65Paragraph4.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article65Paragraph4.expected .negated .negated).firstTrigger = .negated ∧
      (article65Paragraph4.expected .negated .negated).secondTrigger = .negated ∧
      (article65Paragraph4.expected .negated .negated).thirdTrigger = .negated ∧
      (article65Paragraph4.expected .established .undetermined).firstTrigger = .established ∧
      (article65Paragraph4.expected .established .undetermined).secondTrigger = .established ∧
      (article65Paragraph4.expected .established .undetermined).thirdTrigger = .undetermined := by
  decide

theorem article65Paragraph4_characterization
    (fraud : FactStatus) (crime : FactStatus) :
    ((article65Paragraph4.expected fraud crime).firstTrigger = .established ↔
        fraud = .established) ∧
      ((article65Paragraph4.expected fraud crime).secondTrigger = .established ↔
        fraud = .established) ∧
      ((article65Paragraph4.expected fraud crime).thirdTrigger = .established ↔
        (fraud = .established ∧ crime = .established)) := by
  simp [article65Paragraph4, factStatus_and_established_iff ]

@[legal_model] def article66Penalty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuint) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 66 "1"
        "建筑施工企业转让、出借资质证书或者以其他方式允许他人以本企业的名义承揽工程的，责令改正，没收违法所得，并处罚款，可以责令停业整顿，降低资质等级；情节严重的，吊销资质证书。"
     methods := [.literal]
     conclusion := "建筑施工企业转让资质证书、出借资质证书或者以其他方式允许他人以本企业的名义承揽工程任一确立时，触发责令改正、没收违法所得、并处罚款与可以责令停业整顿、降低资质等级的裁量；情节严重另触发吊销资质证书。"
     scopeNote := "只核第66条前句五项触发，依次为改正、没收、罚款、停业整顿或降低资质等级裁量、情节严重吊销；罚款无幅度规定；三种允许他人承揽方式逐项独立入参，连带赔偿见 article66Joint。"
     externalFacts := ["建筑施工企业是否转让资质证书",
       "建筑施工企业是否出借资质证书",
       "建筑施工企业是否以其他方式允许他人以本企业的名义承揽工程",
       "是否情节严重"] },
   fun transfer lend otherAllow serious => ⟨((transfer.or lend).or otherAllow), ((transfer.or lend).or otherAllow), ((transfer.or lend).or otherAllow), ((transfer.or lend).or otherAllow), (((transfer.or lend).or otherAllow).and serious)⟩⟩

theorem article66Penalty_established :
    (article66Penalty.expected .established .established .established .established).firstTrigger = .established ∧
      (article66Penalty.expected .established .established .established .established).secondTrigger = .established ∧
      (article66Penalty.expected .established .established .established .established).thirdTrigger = .established ∧
      (article66Penalty.expected .established .established .established .established).fourthTrigger = .established ∧
      (article66Penalty.expected .established .established .established .established).fifthTrigger = .established := by
  decide

theorem article66Penalty_gates :
    (article66Penalty.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article66Penalty.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article66Penalty.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article66Penalty.expected .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article66Penalty.expected .undetermined .undetermined .undetermined .undetermined).fifthTrigger = .undetermined ∧
      (article66Penalty.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article66Penalty.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article66Penalty.expected .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article66Penalty.expected .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article66Penalty.expected .negated .negated .negated .negated).fifthTrigger = .negated ∧
      (article66Penalty.expected .established .undetermined .undetermined .undetermined).firstTrigger = .established ∧
      (article66Penalty.expected .established .undetermined .undetermined .undetermined).secondTrigger = .established ∧
      (article66Penalty.expected .established .undetermined .undetermined .undetermined).thirdTrigger = .established ∧
      (article66Penalty.expected .established .undetermined .undetermined .undetermined).fourthTrigger = .established ∧
      (article66Penalty.expected .established .undetermined .undetermined .undetermined).fifthTrigger = .undetermined := by
  decide

theorem article66Penalty_characterization
    (transfer : FactStatus) (lend : FactStatus) (otherAllow : FactStatus) (serious : FactStatus) :
    ((article66Penalty.expected transfer lend otherAllow serious).firstTrigger = .established ↔
        ((transfer = .established ∨ lend = .established) ∨ otherAllow = .established)) ∧
      ((article66Penalty.expected transfer lend otherAllow serious).secondTrigger = .established ↔
        ((transfer = .established ∨ lend = .established) ∨ otherAllow = .established)) ∧
      ((article66Penalty.expected transfer lend otherAllow serious).thirdTrigger = .established ↔
        ((transfer = .established ∨ lend = .established) ∨ otherAllow = .established)) ∧
      ((article66Penalty.expected transfer lend otherAllow serious).fourthTrigger = .established ↔
        ((transfer = .established ∨ lend = .established) ∨ otherAllow = .established)) ∧
      ((article66Penalty.expected transfer lend otherAllow serious).fifthTrigger = .established ↔
        (((transfer = .established ∨ lend = .established) ∨ otherAllow = .established) ∧ serious = .established)) := by
  simp [article66Penalty, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article66Joint :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 66 "1"
        "对因该项承揽工程不符合规定的质量标准造成的损失，建筑施工企业与使用本企业名义的单位或者个人承担连带赔偿责任。"
     supporting := [⟨.inEdition ⟨"cn_05_029", "2019-04-23"⟩ 66 "1"
       "建筑施工企业转让、出借资质证书或者以其他方式允许他人以本企业的名义承揽工程的，责令改正，没收违法所得，并处罚款，可以责令停业整顿，降低资质等级；情节严重的，吊销资质证书。", .relatedProvision, "前句界定转让、出借或者以其他方式允许他人以本企业名义承揽工程的行为。"⟩]
     methods := [.literal]
     conclusion := "建筑施工企业转让、出借资质证书或者以其他方式允许他人以本企业的名义承揽工程，且因该项承揽工程不符合规定的质量标准造成损失时，建筑施工企业与使用本企业名义的单位或者个人承担连带赔偿责任。"
     scopeNote := "只核第66条后句连带赔偿责任触发；三种允许方式逐项独立入参，损失明示限定为因该项承揽工程不符合规定的质量标准造成的损失，前句处罚见 article66Penalty。"
     externalFacts := ["建筑施工企业是否转让资质证书",
       "建筑施工企业是否出借资质证书",
       "建筑施工企业是否以其他方式允许他人以本企业的名义承揽工程",
       "是否因该项承揽工程不符合规定的质量标准造成损失"] },
   fun transfer lend otherAllow loss => (((transfer.or lend).or otherAllow).and loss)⟩

theorem article66Joint_established :
    article66Joint.expected .established .established .established .established = .established := by
  decide

theorem article66Joint_gates :
    article66Joint.expected .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article66Joint.expected .negated .negated .negated .negated = .negated ∧
      article66Joint.expected .established .undetermined .undetermined .undetermined = .undetermined := by
  decide

theorem article66Joint_characterization
    (transfer : FactStatus) (lend : FactStatus) (otherAllow : FactStatus) (loss : FactStatus) :
    article66Joint.expected transfer lend otherAllow loss = .established ↔
      (((transfer = .established ∨ lend = .established) ∨ otherAllow = .established) ∧ loss = .established) := by
  simp [article66Joint, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article67Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerQuint) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 67 "1"
        "承包单位将承包的工程转包的，或者违反本法规定进行分包的，责令改正，没收违法所得，并处罚款，可以责令停业整顿，降低资质等级；情节严重的，吊销资质证书。"
     methods := [.literal]
     conclusion := "承包单位将承包的工程转包，或者违反本法规定进行分包任一确立时，触发责令改正、没收违法所得、并处罚款与可以责令停业整顿、降低资质等级的裁量；情节严重另触发吊销资质证书。"
     scopeNote := "只核第67条第1款五项触发，依次为改正、没收、罚款、停业整顿或降低资质等级裁量、情节严重吊销；罚款无幅度规定；转包与违法分包逐项独立入参。"
     externalFacts := ["承包单位是否将承包的工程转包",
       "承包单位是否违反本法规定进行分包",
       "是否情节严重"] },
   fun transferContract illegalSubcontract serious => ⟨(transferContract.or illegalSubcontract), (transferContract.or illegalSubcontract), (transferContract.or illegalSubcontract), (transferContract.or illegalSubcontract), ((transferContract.or illegalSubcontract).and serious)⟩⟩

theorem article67Paragraph1_established :
    (article67Paragraph1.expected .established .established .established).firstTrigger = .established ∧
      (article67Paragraph1.expected .established .established .established).secondTrigger = .established ∧
      (article67Paragraph1.expected .established .established .established).thirdTrigger = .established ∧
      (article67Paragraph1.expected .established .established .established).fourthTrigger = .established ∧
      (article67Paragraph1.expected .established .established .established).fifthTrigger = .established := by
  decide

theorem article67Paragraph1_gates :
    (article67Paragraph1.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article67Paragraph1.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article67Paragraph1.expected .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article67Paragraph1.expected .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article67Paragraph1.expected .undetermined .undetermined .undetermined).fifthTrigger = .undetermined ∧
      (article67Paragraph1.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article67Paragraph1.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article67Paragraph1.expected .negated .negated .negated).thirdTrigger = .negated ∧
      (article67Paragraph1.expected .negated .negated .negated).fourthTrigger = .negated ∧
      (article67Paragraph1.expected .negated .negated .negated).fifthTrigger = .negated ∧
      (article67Paragraph1.expected .established .undetermined .undetermined).firstTrigger = .established ∧
      (article67Paragraph1.expected .established .undetermined .undetermined).secondTrigger = .established ∧
      (article67Paragraph1.expected .established .undetermined .undetermined).thirdTrigger = .established ∧
      (article67Paragraph1.expected .established .undetermined .undetermined).fourthTrigger = .established ∧
      (article67Paragraph1.expected .established .undetermined .undetermined).fifthTrigger = .undetermined := by
  decide

theorem article67Paragraph1_characterization
    (transferContract : FactStatus) (illegalSubcontract : FactStatus) (serious : FactStatus) :
    ((article67Paragraph1.expected transferContract illegalSubcontract serious).firstTrigger = .established ↔
        (transferContract = .established ∨ illegalSubcontract = .established)) ∧
      ((article67Paragraph1.expected transferContract illegalSubcontract serious).secondTrigger = .established ↔
        (transferContract = .established ∨ illegalSubcontract = .established)) ∧
      ((article67Paragraph1.expected transferContract illegalSubcontract serious).thirdTrigger = .established ↔
        (transferContract = .established ∨ illegalSubcontract = .established)) ∧
      ((article67Paragraph1.expected transferContract illegalSubcontract serious).fourthTrigger = .established ↔
        (transferContract = .established ∨ illegalSubcontract = .established)) ∧
      ((article67Paragraph1.expected transferContract illegalSubcontract serious).fifthTrigger = .established ↔
        ((transferContract = .established ∨ illegalSubcontract = .established) ∧ serious = .established)) := by
  simp [article67Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article67Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 67 "2"
        "承包单位有前款规定的违法行为的，对因转包工程或者违法分包的工程不符合规定的质量标准造成的损失，与接受转包或者分包的单位承担连带赔偿责任。"
     methods := [.literal]
     conclusion := "承包单位将承包的工程转包或者违反本法规定进行分包，且因转包工程或者违法分包的工程不符合规定的质量标准造成损失时，与接受转包或者分包的单位承担连带赔偿责任。"
     scopeNote := "只核第67条第2款连带赔偿责任触发；转包与违法分包逐项独立入参，损失明示限定为因转包工程或者违法分包的工程不符合规定的质量标准造成的损失。"
     externalFacts := ["承包单位是否将承包的工程转包",
       "承包单位是否违反本法规定进行分包",
       "是否因转包工程或者违法分包的工程不符合规定的质量标准造成损失"] },
   fun transferContract illegalSubcontract loss => ((transferContract.or illegalSubcontract).and loss)⟩

theorem article67Paragraph2_established :
    article67Paragraph2.expected .established .established .established = .established := by
  decide

theorem article67Paragraph2_gates :
    article67Paragraph2.expected .undetermined .undetermined .undetermined = .undetermined ∧
      article67Paragraph2.expected .negated .negated .negated = .negated ∧
      article67Paragraph2.expected .established .undetermined .undetermined = .undetermined := by
  decide

theorem article67Paragraph2_characterization
    (transferContract : FactStatus) (illegalSubcontract : FactStatus) (loss : FactStatus) :
    article67Paragraph2.expected transferContract illegalSubcontract loss = .established ↔
      ((transferContract = .established ∨ illegalSubcontract = .established) ∧ loss = .established) := by
  simp [article67Paragraph2, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article68Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 68 "1"
        "在工程发包与承包中索贿、受贿、行贿，构成犯罪的，依法追究刑事责任；不构成犯罪的，分别处以罚款，没收贿赂的财物，对直接负责的主管人员和其他直接责任人员给予处分。"
     methods := [.literal]
     conclusion := "在工程发包与承包中索贿、受贿或者行贿任一确立且构成犯罪时，触发依法追究刑事责任；不构成犯罪时，触发分别处以罚款、没收贿赂的财物与对直接负责的主管人员和其他直接责任人员给予处分。"
     scopeNote := "只核第68条第1款刑事责任、罚款、没收贿赂财物与处分四项触发，依次为第一至第四项结论；罚款无幅度规定；构成犯罪与不构成犯罪为两个独立入参，条文未在模型中预设二者互斥，矛盾取值待法学复核。"
     externalFacts := ["是否在工程发包与承包中索贿",
       "是否在工程发包与承包中受贿",
       "是否在工程发包与承包中行贿",
       "是否构成犯罪",
       "是否不构成犯罪"] },
   fun solicit accept give crime notCrime => ⟨(((solicit.or accept).or give).and crime), (((solicit.or accept).or give).and notCrime), (((solicit.or accept).or give).and notCrime), (((solicit.or accept).or give).and notCrime)⟩⟩

theorem article68Paragraph1_established :
    (article68Paragraph1.expected .established .established .established .established .negated).firstTrigger = .established ∧
      (article68Paragraph1.expected .established .established .established .established .negated).secondTrigger = .negated ∧
      (article68Paragraph1.expected .established .established .established .established .negated).thirdTrigger = .negated ∧
      (article68Paragraph1.expected .established .established .established .established .negated).fourthTrigger = .negated ∧
      (article68Paragraph1.expected .established .established .established .negated .established).firstTrigger = .negated ∧
      (article68Paragraph1.expected .established .established .established .negated .established).secondTrigger = .established ∧
      (article68Paragraph1.expected .established .established .established .negated .established).thirdTrigger = .established ∧
      (article68Paragraph1.expected .established .established .established .negated .established).fourthTrigger = .established := by
  decide

theorem article68Paragraph1_gates :
    (article68Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article68Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article68Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article68Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article68Paragraph1.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article68Paragraph1.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article68Paragraph1.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article68Paragraph1.expected .negated .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article68Paragraph1.expected .established .undetermined .undetermined .negated .established).firstTrigger = .negated ∧
      (article68Paragraph1.expected .established .undetermined .undetermined .negated .established).secondTrigger = .established ∧
      (article68Paragraph1.expected .established .undetermined .undetermined .negated .established).thirdTrigger = .established ∧
      (article68Paragraph1.expected .established .undetermined .undetermined .negated .established).fourthTrigger = .established := by
  decide

theorem article68Paragraph1_characterization
    (solicit : FactStatus) (accept : FactStatus) (give : FactStatus) (crime : FactStatus) (notCrime : FactStatus) :
    ((article68Paragraph1.expected solicit accept give crime notCrime).firstTrigger = .established ↔
        (((solicit = .established ∨ accept = .established) ∨ give = .established) ∧ crime = .established)) ∧
      ((article68Paragraph1.expected solicit accept give crime notCrime).secondTrigger = .established ↔
        (((solicit = .established ∨ accept = .established) ∨ give = .established) ∧ notCrime = .established)) ∧
      ((article68Paragraph1.expected solicit accept give crime notCrime).thirdTrigger = .established ↔
        (((solicit = .established ∨ accept = .established) ∨ give = .established) ∧ notCrime = .established)) ∧
      ((article68Paragraph1.expected solicit accept give crime notCrime).fourthTrigger = .established ↔
        (((solicit = .established ∨ accept = .established) ∨ give = .established) ∧ notCrime = .established)) := by
  simp [article68Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article68Paragraph2 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 68 "2"
        "对在工程承包中行贿的承包单位，除依照前款规定处罚外，可以责令停业整顿，降低资质等级或者吊销资质证书。"
     methods := [.literal]
     conclusion := "承包单位在工程承包中行贿时，除依照第68条第1款规定处罚外，触发可以责令停业整顿、降低资质等级或者吊销资质证书的裁量。"
     scopeNote := "只核第68条第2款停业整顿、降低资质等级或者吊销资质证书的裁量触发；第1款处罚见 article68Paragraph1，裁量触发表示可以责令。"
     externalFacts := ["承包单位是否在工程承包中行贿"] },
   fun contractorBribe => contractorBribe⟩

theorem article68Paragraph2_established :
    article68Paragraph2.expected .established = .established := by
  decide

theorem article68Paragraph2_gates :
    article68Paragraph2.expected .undetermined = .undetermined ∧
      article68Paragraph2.expected .negated = .negated ∧
      article68Paragraph2.expected .established = .established := by
  decide

theorem article68Paragraph2_characterization
    (contractorBribe : FactStatus) :
    article68Paragraph2.expected contractorBribe = .established ↔
      contractorBribe = .established := by
  simp [article68Paragraph2 ]

@[legal_model] def article69Paragraph1Penalty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 69 "1"
        "工程监理单位与建设单位或者建筑施工企业串通，弄虚作假、降低工程质量的，责令改正，处以罚款，降低资质等级或者吊销资质证书；有违法所得的，予以没收；造成损失的，承担连带赔偿责任；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "工程监理单位与建设单位或者建筑施工企业串通，且弄虚作假或者降低工程质量时，触发责令改正、处以罚款与降低资质等级或者吊销资质证书；有违法所得另触发没收。"
     scopeNote := "只核第69条第1款改正、罚款、降低资质等级或者吊销、没收四项触发，依次为第一至第四项结论；罚款无幅度规定；串通对象与弄虚作假、降低工程质量逐项独立入参，连带赔偿与刑事责任见 article69Paragraph1Liability。"
     externalFacts := ["工程监理单位是否与建设单位串通",
       "工程监理单位是否与建筑施工企业串通",
       "是否弄虚作假",
       "是否降低工程质量",
       "是否有违法所得"] },
   fun colludeOwner colludeBuilder falsify lowerQuality illegalGain => ⟨((colludeOwner.or colludeBuilder).and (falsify.or lowerQuality)), ((colludeOwner.or colludeBuilder).and (falsify.or lowerQuality)), ((colludeOwner.or colludeBuilder).and (falsify.or lowerQuality)), (((colludeOwner.or colludeBuilder).and (falsify.or lowerQuality)).and illegalGain)⟩⟩

theorem article69Paragraph1Penalty_established :
    (article69Paragraph1Penalty.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article69Paragraph1Penalty.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article69Paragraph1Penalty.expected .established .established .established .established .established).thirdTrigger = .established ∧
      (article69Paragraph1Penalty.expected .established .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article69Paragraph1Penalty_gates :
    (article69Paragraph1Penalty.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article69Paragraph1Penalty.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article69Paragraph1Penalty.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article69Paragraph1Penalty.expected .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article69Paragraph1Penalty.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article69Paragraph1Penalty.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article69Paragraph1Penalty.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article69Paragraph1Penalty.expected .negated .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article69Paragraph1Penalty.expected .established .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article69Paragraph1Penalty.expected .established .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article69Paragraph1Penalty.expected .established .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article69Paragraph1Penalty.expected .established .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined := by
  decide

theorem article69Paragraph1Penalty_characterization
    (colludeOwner : FactStatus) (colludeBuilder : FactStatus) (falsify : FactStatus) (lowerQuality : FactStatus) (illegalGain : FactStatus) :
    ((article69Paragraph1Penalty.expected colludeOwner colludeBuilder falsify lowerQuality illegalGain).firstTrigger = .established ↔
        ((colludeOwner = .established ∨ colludeBuilder = .established) ∧ (falsify = .established ∨ lowerQuality = .established))) ∧
      ((article69Paragraph1Penalty.expected colludeOwner colludeBuilder falsify lowerQuality illegalGain).secondTrigger = .established ↔
        ((colludeOwner = .established ∨ colludeBuilder = .established) ∧ (falsify = .established ∨ lowerQuality = .established))) ∧
      ((article69Paragraph1Penalty.expected colludeOwner colludeBuilder falsify lowerQuality illegalGain).thirdTrigger = .established ↔
        ((colludeOwner = .established ∨ colludeBuilder = .established) ∧ (falsify = .established ∨ lowerQuality = .established))) ∧
      ((article69Paragraph1Penalty.expected colludeOwner colludeBuilder falsify lowerQuality illegalGain).fourthTrigger = .established ↔
        (((colludeOwner = .established ∨ colludeBuilder = .established) ∧ (falsify = .established ∨ lowerQuality = .established)) ∧ illegalGain = .established)) := by
  simp [article69Paragraph1Penalty, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article69Paragraph1Liability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 69 "1"
        "工程监理单位与建设单位或者建筑施工企业串通，弄虚作假、降低工程质量的，责令改正，处以罚款，降低资质等级或者吊销资质证书；有违法所得的，予以没收；造成损失的，承担连带赔偿责任；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "工程监理单位与建设单位或者建筑施工企业串通，且弄虚作假或者降低工程质量，造成损失时触发连带赔偿责任，构成犯罪时触发依法追究刑事责任。"
     scopeNote := "只核第69条第1款连带赔偿责任与刑事责任两项触发，依次为第一、第二项结论；串通对象与弄虚作假、降低工程质量逐项独立入参，改正、罚款等见 article69Paragraph1Penalty。"
     externalFacts := ["工程监理单位是否与建设单位串通",
       "工程监理单位是否与建筑施工企业串通",
       "是否弄虚作假",
       "是否降低工程质量",
       "是否造成损失",
       "是否构成犯罪"] },
   fun colludeOwner colludeBuilder falsify lowerQuality loss crime => ⟨(((colludeOwner.or colludeBuilder).and (falsify.or lowerQuality)).and loss), (((colludeOwner.or colludeBuilder).and (falsify.or lowerQuality)).and crime)⟩⟩

theorem article69Paragraph1Liability_established :
    (article69Paragraph1Liability.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article69Paragraph1Liability.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article69Paragraph1Liability_gates :
    (article69Paragraph1Liability.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article69Paragraph1Liability.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article69Paragraph1Liability.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article69Paragraph1Liability.expected .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article69Paragraph1Liability.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article69Paragraph1Liability.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined := by
  decide

theorem article69Paragraph1Liability_characterization
    (colludeOwner : FactStatus) (colludeBuilder : FactStatus) (falsify : FactStatus) (lowerQuality : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article69Paragraph1Liability.expected colludeOwner colludeBuilder falsify lowerQuality loss crime).firstTrigger = .established ↔
        (((colludeOwner = .established ∨ colludeBuilder = .established) ∧ (falsify = .established ∨ lowerQuality = .established)) ∧ loss = .established)) ∧
      ((article69Paragraph1Liability.expected colludeOwner colludeBuilder falsify lowerQuality loss crime).secondTrigger = .established ↔
        (((colludeOwner = .established ∨ colludeBuilder = .established) ∧ (falsify = .established ∨ lowerQuality = .established)) ∧ crime = .established)) := by
  simp [article69Paragraph1Liability, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article69Paragraph2 :
    LegalModel (FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 69 "2"
        "工程监理单位转让监理业务的，责令改正，没收违法所得，可以责令停业整顿，降低资质等级；情节严重的，吊销资质证书。"
     methods := [.literal]
     conclusion := "工程监理单位转让监理业务时，触发责令改正、没收违法所得与可以责令停业整顿、降低资质等级的裁量；情节严重另触发吊销资质证书。"
     scopeNote := "只核第69条第2款四项触发，依次为改正、没收、停业整顿或降低资质等级裁量、情节严重吊销；情节严重未定不污染前三项触发。"
     externalFacts := ["工程监理单位是否转让监理业务",
       "是否情节严重"] },
   fun transferSupervision serious => ⟨transferSupervision, transferSupervision, transferSupervision, (transferSupervision.and serious)⟩⟩

theorem article69Paragraph2_established :
    (article69Paragraph2.expected .established .established).firstTrigger = .established ∧
      (article69Paragraph2.expected .established .established).secondTrigger = .established ∧
      (article69Paragraph2.expected .established .established).thirdTrigger = .established ∧
      (article69Paragraph2.expected .established .established).fourthTrigger = .established := by
  decide

theorem article69Paragraph2_gates :
    (article69Paragraph2.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article69Paragraph2.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article69Paragraph2.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article69Paragraph2.expected .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article69Paragraph2.expected .negated .negated).firstTrigger = .negated ∧
      (article69Paragraph2.expected .negated .negated).secondTrigger = .negated ∧
      (article69Paragraph2.expected .negated .negated).thirdTrigger = .negated ∧
      (article69Paragraph2.expected .negated .negated).fourthTrigger = .negated ∧
      (article69Paragraph2.expected .established .undetermined).firstTrigger = .established ∧
      (article69Paragraph2.expected .established .undetermined).secondTrigger = .established ∧
      (article69Paragraph2.expected .established .undetermined).thirdTrigger = .established ∧
      (article69Paragraph2.expected .established .undetermined).fourthTrigger = .undetermined := by
  decide

theorem article69Paragraph2_characterization
    (transferSupervision : FactStatus) (serious : FactStatus) :
    ((article69Paragraph2.expected transferSupervision serious).firstTrigger = .established ↔
        transferSupervision = .established) ∧
      ((article69Paragraph2.expected transferSupervision serious).secondTrigger = .established ↔
        transferSupervision = .established) ∧
      ((article69Paragraph2.expected transferSupervision serious).thirdTrigger = .established ↔
        transferSupervision = .established) ∧
      ((article69Paragraph2.expected transferSupervision serious).fourthTrigger = .established ↔
        (transferSupervision = .established ∧ serious = .established)) := by
  simp [article69Paragraph2, factStatus_and_established_iff ]

@[legal_model] def article70 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 70 "1"
        "违反本法规定，涉及建筑主体或者承重结构变动的装修工程擅自施工的，责令改正，处以罚款；造成损失的，承担赔偿责任；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "涉及建筑主体或者承重结构变动的装修工程擅自施工时，触发责令改正并处以罚款；造成损失另触发赔偿责任，构成犯罪另触发依法追究刑事责任。"
     scopeNote := "只核第70条改正、罚款、赔偿责任与刑事责任四项触发，依次为第一至第四项结论；罚款无幅度规定；建筑主体与承重结构变动逐项独立入参，擅自施工为独立入参。"
     externalFacts := ["装修工程是否涉及建筑主体变动",
       "装修工程是否涉及承重结构变动",
       "是否擅自施工",
       "是否造成损失",
       "是否构成犯罪"] },
   fun mainStructure loadBearing unauthorized loss crime => ⟨((mainStructure.or loadBearing).and unauthorized), ((mainStructure.or loadBearing).and unauthorized), (((mainStructure.or loadBearing).and unauthorized).and loss), (((mainStructure.or loadBearing).and unauthorized).and crime)⟩⟩

theorem article70_established :
    (article70.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article70.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article70.expected .established .established .established .established .established).thirdTrigger = .established ∧
      (article70.expected .established .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article70_gates :
    (article70.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article70.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article70.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article70.expected .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article70.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article70.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article70.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article70.expected .negated .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article70.expected .established .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article70.expected .established .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article70.expected .established .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article70.expected .established .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined := by
  decide

theorem article70_characterization
    (mainStructure : FactStatus) (loadBearing : FactStatus) (unauthorized : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article70.expected mainStructure loadBearing unauthorized loss crime).firstTrigger = .established ↔
        ((mainStructure = .established ∨ loadBearing = .established) ∧ unauthorized = .established)) ∧
      ((article70.expected mainStructure loadBearing unauthorized loss crime).secondTrigger = .established ↔
        ((mainStructure = .established ∨ loadBearing = .established) ∧ unauthorized = .established)) ∧
      ((article70.expected mainStructure loadBearing unauthorized loss crime).thirdTrigger = .established ↔
        (((mainStructure = .established ∨ loadBearing = .established) ∧ unauthorized = .established) ∧ loss = .established)) ∧
      ((article70.expected mainStructure loadBearing unauthorized loss crime).fourthTrigger = .established ↔
        (((mainStructure = .established ∨ loadBearing = .established) ∧ unauthorized = .established) ∧ crime = .established)) := by
  simp [article70, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article71Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 71 "1"
        "建筑施工企业违反本法规定，对建筑安全事故隐患不采取措施予以消除的，责令改正，可以处以罚款；情节严重的，责令停业整顿，降低资质等级或者吊销资质证书；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "建筑施工企业对建筑安全事故隐患不采取措施予以消除时，触发责令改正与可以处以罚款的裁量；情节严重另触发责令停业整顿、降低资质等级或者吊销资质证书，构成犯罪另触发依法追究刑事责任。"
     scopeNote := "只核第71条第1款四项触发，依次为改正、罚款裁量、情节严重停业整顿或降低资质等级或者吊销、刑事责任；罚款无幅度规定；事故隐患与不采取措施消除逐项独立入参。"
     externalFacts := ["是否存在建筑安全事故隐患",
       "建筑施工企业是否不采取措施予以消除",
       "是否情节严重",
       "是否构成犯罪"] },
   fun hazard noMeasures serious crime => ⟨(hazard.and noMeasures), (hazard.and noMeasures), ((hazard.and noMeasures).and serious), ((hazard.and noMeasures).and crime)⟩⟩

theorem article71Paragraph1_established :
    (article71Paragraph1.expected .established .established .established .established).firstTrigger = .established ∧
      (article71Paragraph1.expected .established .established .established .established).secondTrigger = .established ∧
      (article71Paragraph1.expected .established .established .established .established).thirdTrigger = .established ∧
      (article71Paragraph1.expected .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article71Paragraph1_gates :
    (article71Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article71Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article71Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article71Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article71Paragraph1.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article71Paragraph1.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article71Paragraph1.expected .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article71Paragraph1.expected .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article71Paragraph1.expected .established .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article71Paragraph1.expected .established .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article71Paragraph1.expected .established .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article71Paragraph1.expected .established .undetermined .undetermined .undetermined).fourthTrigger = .undetermined := by
  decide

theorem article71Paragraph1_characterization
    (hazard : FactStatus) (noMeasures : FactStatus) (serious : FactStatus) (crime : FactStatus) :
    ((article71Paragraph1.expected hazard noMeasures serious crime).firstTrigger = .established ↔
        (hazard = .established ∧ noMeasures = .established)) ∧
      ((article71Paragraph1.expected hazard noMeasures serious crime).secondTrigger = .established ↔
        (hazard = .established ∧ noMeasures = .established)) ∧
      ((article71Paragraph1.expected hazard noMeasures serious crime).thirdTrigger = .established ↔
        ((hazard = .established ∧ noMeasures = .established) ∧ serious = .established)) ∧
      ((article71Paragraph1.expected hazard noMeasures serious crime).fourthTrigger = .established ↔
        ((hazard = .established ∧ noMeasures = .established) ∧ crime = .established)) := by
  simp [article71Paragraph1, factStatus_and_established_iff ]

@[legal_model] def article71Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 71 "2"
        "建筑施工企业的管理人员违章指挥、强令职工冒险作业，因而发生重大伤亡事故或者造成其他严重后果的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "建筑施工企业的管理人员违章指挥或者强令职工冒险作业，且因而发生重大伤亡事故或者造成其他严重后果时，触发依法追究刑事责任。"
     scopeNote := "只核第71条第2款刑事责任触发；违章指挥与强令职工冒险作业、重大伤亡事故与其他严重后果逐项独立入参，因果关系明示限定在后果入参中。"
     externalFacts := ["建筑施工企业的管理人员是否违章指挥",
       "建筑施工企业的管理人员是否强令职工冒险作业",
       "是否因而发生重大伤亡事故",
       "是否因而造成其他严重后果"] },
   fun illegalCommand forceRisky majorCasualty otherSerious => ((illegalCommand.or forceRisky).and (majorCasualty.or otherSerious))⟩

theorem article71Paragraph2_established :
    article71Paragraph2.expected .established .established .established .established = .established := by
  decide

theorem article71Paragraph2_gates :
    article71Paragraph2.expected .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article71Paragraph2.expected .negated .negated .negated .negated = .negated ∧
      article71Paragraph2.expected .established .undetermined .undetermined .undetermined = .undetermined := by
  decide

theorem article71Paragraph2_characterization
    (illegalCommand : FactStatus) (forceRisky : FactStatus) (majorCasualty : FactStatus) (otherSerious : FactStatus) :
    article71Paragraph2.expected illegalCommand forceRisky majorCasualty otherSerious = .established ↔
      ((illegalCommand = .established ∨ forceRisky = .established) ∧ (majorCasualty = .established ∨ otherSerious = .established)) := by
  simp [article71Paragraph2, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article72 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 72 "1"
        "建设单位违反本法规定，要求建筑设计单位或者建筑施工企业违反建筑工程质量、安全标准，降低工程质量的，责令改正，可以处以罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "建设单位要求建筑设计单位或者建筑施工企业违反建筑工程质量、安全标准并降低工程质量时，触发责令改正与可以处以罚款的裁量；构成犯罪另触发依法追究刑事责任。"
     scopeNote := "只核第72条改正、罚款裁量与刑事责任三项触发，依次为第一至第三项结论；罚款无幅度规定；要求对象逐项独立入参，违反标准与降低工程质量为独立入参。"
     externalFacts := ["建设单位是否要求建筑设计单位违反建筑工程质量、安全标准",
       "建设单位是否要求建筑施工企业违反建筑工程质量、安全标准",
       "是否违反建筑工程质量、安全标准",
       "是否降低工程质量",
       "是否构成犯罪"] },
   fun requireDesigner requireBuilder violateStandard lowerQuality crime => ⟨(((requireDesigner.or requireBuilder).and violateStandard).and lowerQuality), (((requireDesigner.or requireBuilder).and violateStandard).and lowerQuality), ((((requireDesigner.or requireBuilder).and violateStandard).and lowerQuality).and crime)⟩⟩

theorem article72_established :
    (article72.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article72.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article72.expected .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article72_gates :
    (article72.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article72.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article72.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article72.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article72.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article72.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article72.expected .established .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article72.expected .established .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article72.expected .established .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined := by
  decide

theorem article72_characterization
    (requireDesigner : FactStatus) (requireBuilder : FactStatus) (violateStandard : FactStatus) (lowerQuality : FactStatus) (crime : FactStatus) :
    ((article72.expected requireDesigner requireBuilder violateStandard lowerQuality crime).firstTrigger = .established ↔
        (((requireDesigner = .established ∨ requireBuilder = .established) ∧ violateStandard = .established) ∧ lowerQuality = .established)) ∧
      ((article72.expected requireDesigner requireBuilder violateStandard lowerQuality crime).secondTrigger = .established ↔
        (((requireDesigner = .established ∨ requireBuilder = .established) ∧ violateStandard = .established) ∧ lowerQuality = .established)) ∧
      ((article72.expected requireDesigner requireBuilder violateStandard lowerQuality crime).thirdTrigger = .established ↔
        ((((requireDesigner = .established ∨ requireBuilder = .established) ∧ violateStandard = .established) ∧ lowerQuality = .established) ∧ crime = .established)) := by
  simp [article72, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article73 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuint) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 73 "1"
        "建筑设计单位不按照建筑工程质量、安全标准进行设计的，责令改正，处以罚款；造成工程质量事故的，责令停业整顿，降低资质等级或者吊销资质证书，没收违法所得，并处罚款；造成损失的，承担赔偿责任；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "建筑设计单位不按照建筑工程质量、安全标准进行设计时，触发责令改正并处以罚款；造成工程质量事故另触发责令停业整顿、降低资质等级或者吊销资质证书、没收违法所得并处罚款，造成损失另触发赔偿责任，构成犯罪另触发依法追究刑事责任。"
     scopeNote := "只核第73条五项触发，依次为改正、罚款、工程质量事故处罚、赔偿责任、刑事责任；罚款无幅度规定，第三项合并事故档的停业整顿或降低资质等级或者吊销、没收与罚款；事故、损失、犯罪未定不污染改正与罚款触发。"
     externalFacts := ["建筑设计单位是否不按照建筑工程质量、安全标准进行设计",
       "是否造成工程质量事故",
       "是否造成损失",
       "是否构成犯罪"] },
   fun designNonstandard accident loss crime => ⟨designNonstandard, designNonstandard, (designNonstandard.and accident), (designNonstandard.and loss), (designNonstandard.and crime)⟩⟩

theorem article73_established :
    (article73.expected .established .established .established .established).firstTrigger = .established ∧
      (article73.expected .established .established .established .established).secondTrigger = .established ∧
      (article73.expected .established .established .established .established).thirdTrigger = .established ∧
      (article73.expected .established .established .established .established).fourthTrigger = .established ∧
      (article73.expected .established .established .established .established).fifthTrigger = .established := by
  decide

theorem article73_gates :
    (article73.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article73.expected .undetermined .undetermined .undetermined .undetermined).fifthTrigger = .undetermined ∧
      (article73.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article73.expected .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article73.expected .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article73.expected .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article73.expected .negated .negated .negated .negated).fifthTrigger = .negated ∧
      (article73.expected .established .undetermined .undetermined .undetermined).firstTrigger = .established ∧
      (article73.expected .established .undetermined .undetermined .undetermined).secondTrigger = .established ∧
      (article73.expected .established .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article73.expected .established .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article73.expected .established .undetermined .undetermined .undetermined).fifthTrigger = .undetermined := by
  decide

theorem article73_characterization
    (designNonstandard : FactStatus) (accident : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article73.expected designNonstandard accident loss crime).firstTrigger = .established ↔
        designNonstandard = .established) ∧
      ((article73.expected designNonstandard accident loss crime).secondTrigger = .established ↔
        designNonstandard = .established) ∧
      ((article73.expected designNonstandard accident loss crime).thirdTrigger = .established ↔
        (designNonstandard = .established ∧ accident = .established)) ∧
      ((article73.expected designNonstandard accident loss crime).fourthTrigger = .established ↔
        (designNonstandard = .established ∧ loss = .established)) ∧
      ((article73.expected designNonstandard accident loss crime).fifthTrigger = .established ↔
        (designNonstandard = .established ∧ crime = .established)) := by
  simp [article73, factStatus_and_established_iff ]

@[legal_model] def article74Penalty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 74 "1"
        "建筑施工企业在施工中偷工减料的，使用不合格的建筑材料、建筑构配件和设备的，或者有其他不按照工程设计图纸或者施工技术标准施工的行为的，责令改正，处以罚款；情节严重的，责令停业整顿，降低资质等级或者吊销资质证书；造成建筑工程质量不符合规定的质量标准的，负责返工、修理，并赔偿因此造成的损失；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "建筑施工企业在施工中偷工减料，使用不合格的建筑材料、建筑构配件或者设备，或者有其他不按照工程设计图纸或者施工技术标准施工的行为任一确立时，触发责令改正并处以罚款；情节严重另触发责令停业整顿、降低资质等级或者吊销资质证书。"
     scopeNote := "只核第74条改正、罚款与情节严重处罚三项触发，依次为第一至第三项结论；罚款无幅度规定；五类施工行为逐项独立入参，返工修理赔偿与刑事责任见 article74Repair、article74Criminal。"
     externalFacts := ["建筑施工企业是否在施工中偷工减料",
       "建筑施工企业是否使用不合格的建筑材料",
       "建筑施工企业是否使用不合格的建筑构配件",
       "建筑施工企业是否使用不合格的设备",
       "建筑施工企业是否有其他不按照工程设计图纸或者施工技术标准施工的行为",
       "是否情节严重"] },
   fun cutCorners badMaterials badComponents badEquipment otherNoncompliant serious => ⟨((((cutCorners.or badMaterials).or badComponents).or badEquipment).or otherNoncompliant), ((((cutCorners.or badMaterials).or badComponents).or badEquipment).or otherNoncompliant), (((((cutCorners.or badMaterials).or badComponents).or badEquipment).or otherNoncompliant).and serious)⟩⟩

theorem article74Penalty_established :
    (article74Penalty.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article74Penalty.expected .established .established .established .established .established .established).secondTrigger = .established ∧
      (article74Penalty.expected .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article74Penalty_gates :
    (article74Penalty.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article74Penalty.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article74Penalty.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article74Penalty.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article74Penalty.expected .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article74Penalty.expected .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article74Penalty.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .established ∧
      (article74Penalty.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .established ∧
      (article74Penalty.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined := by
  decide

theorem article74Penalty_characterization
    (cutCorners : FactStatus) (badMaterials : FactStatus) (badComponents : FactStatus) (badEquipment : FactStatus) (otherNoncompliant : FactStatus) (serious : FactStatus) :
    ((article74Penalty.expected cutCorners badMaterials badComponents badEquipment otherNoncompliant serious).firstTrigger = .established ↔
        ((((cutCorners = .established ∨ badMaterials = .established) ∨ badComponents = .established) ∨ badEquipment = .established) ∨ otherNoncompliant = .established)) ∧
      ((article74Penalty.expected cutCorners badMaterials badComponents badEquipment otherNoncompliant serious).secondTrigger = .established ↔
        ((((cutCorners = .established ∨ badMaterials = .established) ∨ badComponents = .established) ∨ badEquipment = .established) ∨ otherNoncompliant = .established)) ∧
      ((article74Penalty.expected cutCorners badMaterials badComponents badEquipment otherNoncompliant serious).thirdTrigger = .established ↔
        (((((cutCorners = .established ∨ badMaterials = .established) ∨ badComponents = .established) ∨ badEquipment = .established) ∨ otherNoncompliant = .established) ∧ serious = .established)) := by
  simp [article74Penalty, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article74Repair :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 74 "1"
        "建筑施工企业在施工中偷工减料的，使用不合格的建筑材料、建筑构配件和设备的，或者有其他不按照工程设计图纸或者施工技术标准施工的行为的，责令改正，处以罚款；情节严重的，责令停业整顿，降低资质等级或者吊销资质证书；造成建筑工程质量不符合规定的质量标准的，负责返工、修理，并赔偿因此造成的损失；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "建筑施工企业有第74条列举的施工行为，且造成建筑工程质量不符合规定的质量标准时，触发负责返工、修理并赔偿因此造成的损失。"
     scopeNote := "只核第74条返工、修理与赔偿触发；五类施工行为逐项独立入参，质量不符合规定的质量标准为独立入参，改正、罚款等见 article74Penalty。"
     externalFacts := ["建筑施工企业是否在施工中偷工减料",
       "建筑施工企业是否使用不合格的建筑材料",
       "建筑施工企业是否使用不合格的建筑构配件",
       "建筑施工企业是否使用不合格的设备",
       "建筑施工企业是否有其他不按照工程设计图纸或者施工技术标准施工的行为",
       "是否造成建筑工程质量不符合规定的质量标准"] },
   fun cutCorners badMaterials badComponents badEquipment otherNoncompliant qualityNonconforming => (((((cutCorners.or badMaterials).or badComponents).or badEquipment).or otherNoncompliant).and qualityNonconforming)⟩

theorem article74Repair_established :
    article74Repair.expected .established .established .established .established .established .established = .established := by
  decide

theorem article74Repair_gates :
    article74Repair.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article74Repair.expected .negated .negated .negated .negated .negated .negated = .negated ∧
      article74Repair.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined := by
  decide

theorem article74Repair_characterization
    (cutCorners : FactStatus) (badMaterials : FactStatus) (badComponents : FactStatus) (badEquipment : FactStatus) (otherNoncompliant : FactStatus) (qualityNonconforming : FactStatus) :
    article74Repair.expected cutCorners badMaterials badComponents badEquipment otherNoncompliant qualityNonconforming = .established ↔
      (((((cutCorners = .established ∨ badMaterials = .established) ∨ badComponents = .established) ∨ badEquipment = .established) ∨ otherNoncompliant = .established) ∧ qualityNonconforming = .established) := by
  simp [article74Repair, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article74Criminal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 74 "1"
        "建筑施工企业在施工中偷工减料的，使用不合格的建筑材料、建筑构配件和设备的，或者有其他不按照工程设计图纸或者施工技术标准施工的行为的，责令改正，处以罚款；情节严重的，责令停业整顿，降低资质等级或者吊销资质证书；造成建筑工程质量不符合规定的质量标准的，负责返工、修理，并赔偿因此造成的损失；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "建筑施工企业有第74条列举的施工行为且构成犯罪时，触发依法追究刑事责任。"
     scopeNote := "只核第74条刑事责任触发；五类施工行为逐项独立入参，构成犯罪未定保留未定，不把未定当作不构成犯罪。"
     externalFacts := ["建筑施工企业是否在施工中偷工减料",
       "建筑施工企业是否使用不合格的建筑材料",
       "建筑施工企业是否使用不合格的建筑构配件",
       "建筑施工企业是否使用不合格的设备",
       "建筑施工企业是否有其他不按照工程设计图纸或者施工技术标准施工的行为",
       "是否构成犯罪"] },
   fun cutCorners badMaterials badComponents badEquipment otherNoncompliant crime => (((((cutCorners.or badMaterials).or badComponents).or badEquipment).or otherNoncompliant).and crime)⟩

theorem article74Criminal_established :
    article74Criminal.expected .established .established .established .established .established .established = .established := by
  decide

theorem article74Criminal_gates :
    article74Criminal.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article74Criminal.expected .negated .negated .negated .negated .negated .negated = .negated ∧
      article74Criminal.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined := by
  decide

theorem article74Criminal_characterization
    (cutCorners : FactStatus) (badMaterials : FactStatus) (badComponents : FactStatus) (badEquipment : FactStatus) (otherNoncompliant : FactStatus) (crime : FactStatus) :
    article74Criminal.expected cutCorners badMaterials badComponents badEquipment otherNoncompliant crime = .established ↔
      (((((cutCorners = .established ∨ badMaterials = .established) ∨ badComponents = .established) ∨ badEquipment = .established) ∨ otherNoncompliant = .established) ∧ crime = .established) := by
  simp [article74Criminal, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article76Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 76 "1"
        "其他行政处罚，由建设行政主管部门或者有关部门依照法律和国务院规定的职权范围决定。"
     methods := [.literal]
     conclusion := "其他行政处罚由建设行政主管部门或者有关部门依照法律和国务院规定的职权范围决定。"
     scopeNote := "只核第76条第1款其他行政处罚的决定机关触发；建设行政主管部门与有关部门逐项独立入参，依照法律和国务院规定的职权范围为独立入参，具体处罚内容不在本结论内。"
     externalFacts := ["是否属于其他行政处罚",
       "是否由建设行政主管部门决定",
       "是否由有关部门决定",
       "是否依照法律和国务院规定的职权范围"] },
   fun otherPenalty constructionAuthority otherDepartment withinScope => ((otherPenalty.and (constructionAuthority.or otherDepartment)).and withinScope)⟩

theorem article76Paragraph1_established :
    article76Paragraph1.expected .established .established .established .established = .established := by
  decide

theorem article76Paragraph1_gates :
    article76Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article76Paragraph1.expected .negated .negated .negated .negated = .negated ∧
      article76Paragraph1.expected .established .undetermined .undetermined .undetermined = .undetermined := by
  decide

theorem article76Paragraph1_characterization
    (otherPenalty : FactStatus) (constructionAuthority : FactStatus) (otherDepartment : FactStatus) (withinScope : FactStatus) :
    article76Paragraph1.expected otherPenalty constructionAuthority otherDepartment withinScope = .established ↔
      ((otherPenalty = .established ∧ (constructionAuthority = .established ∨ otherDepartment = .established)) ∧ withinScope = .established) := by
  simp [article76Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article76Paragraph2 :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 76 "2"
        "依照本法规定被吊销资质证书的，由工商行政管理部门吊销其营业执照。"
     methods := [.literal]
     conclusion := "依照本法规定被吊销资质证书时，触发由工商行政管理部门吊销其营业执照。"
     scopeNote := "只核第76条第2款吊销营业执照触发；被吊销资质证书明示限定为依照本法规定被吊销。"
     externalFacts := ["是否依照本法规定被吊销资质证书"] },
   fun revoked => revoked⟩

theorem article76Paragraph2_established :
    article76Paragraph2.expected .established = .established := by
  decide

theorem article76Paragraph2_gates :
    article76Paragraph2.expected .undetermined = .undetermined ∧
      article76Paragraph2.expected .negated = .negated ∧
      article76Paragraph2.expected .established = .established := by
  decide

theorem article76Paragraph2_characterization
    (revoked : FactStatus) :
    article76Paragraph2.expected revoked = .established ↔
      revoked = .established := by
  simp [article76Paragraph2 ]

@[legal_model] def article77 :
    LegalModel (FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 77 "1"
        "违反本法规定，对不具备相应资质等级条件的单位颁发该等级资质证书的，由其上级机关责令收回所发的资质证书，对直接负责的主管人员和其他直接责任人员给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "对不具备相应资质等级条件的单位颁发该等级资质证书时，触发由其上级机关责令收回所发的资质证书与对直接负责的主管人员和其他直接责任人员给予行政处分；构成犯罪另触发依法追究刑事责任。"
     scopeNote := "只核第77条收回资质证书、行政处分与刑事责任三项触发，依次为第一至第三项结论；构成犯罪未定不污染收回与处分触发。"
     externalFacts := ["是否对不具备相应资质等级条件的单位颁发该等级资质证书",
       "是否构成犯罪"] },
   fun issueUnqualified crime => ⟨issueUnqualified, issueUnqualified, (issueUnqualified.and crime)⟩⟩

theorem article77_established :
    (article77.expected .established .established).firstTrigger = .established ∧
      (article77.expected .established .established).secondTrigger = .established ∧
      (article77.expected .established .established).thirdTrigger = .established := by
  decide

theorem article77_gates :
    (article77.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article77.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article77.expected .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article77.expected .negated .negated).firstTrigger = .negated ∧
      (article77.expected .negated .negated).secondTrigger = .negated ∧
      (article77.expected .negated .negated).thirdTrigger = .negated ∧
      (article77.expected .established .undetermined).firstTrigger = .established ∧
      (article77.expected .established .undetermined).secondTrigger = .established ∧
      (article77.expected .established .undetermined).thirdTrigger = .undetermined := by
  decide

theorem article77_characterization
    (issueUnqualified : FactStatus) (crime : FactStatus) :
    ((article77.expected issueUnqualified crime).firstTrigger = .established ↔
        issueUnqualified = .established) ∧
      ((article77.expected issueUnqualified crime).secondTrigger = .established ↔
        issueUnqualified = .established) ∧
      ((article77.expected issueUnqualified crime).thirdTrigger = .established ↔
        (issueUnqualified = .established ∧ crime = .established)) := by
  simp [article77, factStatus_and_established_iff ]

@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 78 "1"
        "政府及其所属部门的工作人员违反本法规定，限定发包单位将招标发包的工程发包给指定的承包单位的，由上级机关责令改正；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "政府及其所属部门的工作人员限定发包单位将招标发包的工程发包给指定的承包单位时，触发由上级机关责令改正；构成犯罪另触发依法追究刑事责任。"
     scopeNote := "只核第78条责令改正与刑事责任两项触发，依次为第一、第二项结论；主体类别与限定发包行为逐项独立入参。"
     externalFacts := ["是否为政府及其所属部门的工作人员",
       "是否限定发包单位将招标发包的工程发包给指定的承包单位",
       "是否构成犯罪"] },
   fun govStaff limitDesignated crime => ⟨(govStaff.and limitDesignated), ((govStaff.and limitDesignated).and crime)⟩⟩

theorem article78_established :
    (article78.expected .established .established .established).firstTrigger = .established ∧
      (article78.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article78_gates :
    (article78.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article78.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article78.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article78.expected .negated .negated .negated).secondTrigger = .negated ∧
      (article78.expected .established .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article78.expected .established .undetermined .undetermined).secondTrigger = .undetermined := by
  decide

theorem article78_characterization
    (govStaff : FactStatus) (limitDesignated : FactStatus) (crime : FactStatus) :
    ((article78.expected govStaff limitDesignated crime).firstTrigger = .established ↔
        (govStaff = .established ∧ limitDesignated = .established)) ∧
      ((article78.expected govStaff limitDesignated crime).secondTrigger = .established ↔
        ((govStaff = .established ∧ limitDesignated = .established) ∧ crime = .established)) := by
  simp [article78, factStatus_and_established_iff ]

@[legal_model] def article79 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 79 "1"
        "负责颁发建筑工程施工许可证的部门及其工作人员对不符合施工条件的建筑工程颁发施工许可证的，负责工程质量监督检查或者竣工验收的部门及其工作人员对不合格的建筑工程出具质量合格文件或者按合格工程验收的，由上级机关责令改正，对责任人员给予行政处分；构成犯罪的，依法追究刑事责任；造成损失的，由该部门承担相应的赔偿责任。"
     methods := [.literal]
     conclusion := "负责颁发建筑工程施工许可证的部门及其工作人员对不符合施工条件的建筑工程颁发施工许可证，或者负责工程质量监督检查或者竣工验收的部门及其工作人员对不合格的建筑工程出具质量合格文件或者按合格工程验收任一确立时，触发由上级机关责令改正与对责任人员给予行政处分；构成犯罪另触发依法追究刑事责任，造成损失另触发由该部门承担相应的赔偿责任。"
     scopeNote := "只核第79条改正、行政处分、刑事责任与赔偿责任四项触发，依次为第一至第四项结论；三类发证、验收行为逐项独立入参并明示主体类别，犯罪与损失未定不污染改正与处分触发。"
     externalFacts := ["负责颁发建筑工程施工许可证的部门及其工作人员是否对不符合施工条件的建筑工程颁发施工许可证",
       "负责工程质量监督检查或者竣工验收的部门及其工作人员是否对不合格的建筑工程出具质量合格文件",
       "负责工程质量监督检查或者竣工验收的部门及其工作人员是否对不合格的建筑工程按合格工程验收",
       "是否造成损失",
       "是否构成犯罪"] },
   fun issuePermitBad issueQualityBad acceptBad loss crime => ⟨((issuePermitBad.or issueQualityBad).or acceptBad), ((issuePermitBad.or issueQualityBad).or acceptBad), (((issuePermitBad.or issueQualityBad).or acceptBad).and crime), (((issuePermitBad.or issueQualityBad).or acceptBad).and loss)⟩⟩

theorem article79_established :
    (article79.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article79.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article79.expected .established .established .established .established .established).thirdTrigger = .established ∧
      (article79.expected .established .established .established .established .established).fourthTrigger = .established := by
  decide

theorem article79_gates :
    (article79.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article79.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article79.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article79.expected .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article79.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article79.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article79.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article79.expected .negated .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article79.expected .established .undetermined .undetermined .undetermined .undetermined).firstTrigger = .established ∧
      (article79.expected .established .undetermined .undetermined .undetermined .undetermined).secondTrigger = .established ∧
      (article79.expected .established .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article79.expected .established .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined := by
  decide

theorem article79_characterization
    (issuePermitBad : FactStatus) (issueQualityBad : FactStatus) (acceptBad : FactStatus) (loss : FactStatus) (crime : FactStatus) :
    ((article79.expected issuePermitBad issueQualityBad acceptBad loss crime).firstTrigger = .established ↔
        ((issuePermitBad = .established ∨ issueQualityBad = .established) ∨ acceptBad = .established)) ∧
      ((article79.expected issuePermitBad issueQualityBad acceptBad loss crime).secondTrigger = .established ↔
        ((issuePermitBad = .established ∨ issueQualityBad = .established) ∨ acceptBad = .established)) ∧
      ((article79.expected issuePermitBad issueQualityBad acceptBad loss crime).thirdTrigger = .established ↔
        (((issuePermitBad = .established ∨ issueQualityBad = .established) ∨ acceptBad = .established) ∧ crime = .established)) ∧
      ((article79.expected issuePermitBad issueQualityBad acceptBad loss crime).fourthTrigger = .established ↔
        (((issuePermitBad = .established ∨ issueQualityBad = .established) ∨ acceptBad = .established) ∧ loss = .established)) := by
  simp [article79, factStatus_or_established_iff, factStatus_and_established_iff ]

@[legal_model] def article80 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_029", "2019-04-23"⟩ 80 "1"
        "在建筑物的合理使用寿命内，因建筑工程质量不合格受到损害的，有权向责任者要求赔偿。"
     methods := [.literal]
     conclusion := "在建筑物的合理使用寿命内因建筑工程质量不合格受到损害时，触发有权向责任者要求赔偿。"
     scopeNote := "只核第80条要求赔偿触发；合理使用寿命内与因建筑工程质量不合格受到损害逐项独立入参，责任者认定与赔偿金额不在本结论内。"
     externalFacts := ["是否在建筑物的合理使用寿命内",
       "是否因建筑工程质量不合格受到损害"] },
   fun withinLife damage => (withinLife.and damage)⟩

theorem article80_established :
    article80.expected .established .established = .established := by
  decide

theorem article80_gates :
    article80.expected .undetermined .undetermined = .undetermined ∧
      article80.expected .negated .negated = .negated ∧
      article80.expected .established .undetermined = .undetermined := by
  decide

theorem article80_characterization
    (withinLife : FactStatus) (damage : FactStatus) :
    article80.expected withinLife damage = .established ↔
      (withinLife = .established ∧ damage = .established) := by
  simp [article80, factStatus_and_established_iff ]


end CnLaw.Semantics.Economic.Construction.PenaltyTriggers
