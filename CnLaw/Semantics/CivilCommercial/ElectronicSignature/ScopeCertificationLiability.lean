import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国电子签名法》第2、3、7、16、19、22、24、25、26、29、30、31、32、33、35条 · 适用范围与证据禁止、认证业务与监督、境外证书效力与法律责任分流

2004年8月28日通过、2005年4月1日起施行，2016年、2019年
两次修正（版本键 2019-04-23），全法共36条。原文逐字核对
仓库固定镜像的逐条规范层（CnLawNational.N.CivilCommercial.S019）。

本专题只核十五条：第2条电子签名与数据电文定义；第3条
约定使用或者不使用、仅因形式不得否定效力与三类不适用
文书；第7条仅因手段不得拒绝作为证据使用；第16条第三方
认证提供主体；第19条业务规则制定公布备案与内容事项；
第22条证书内容与依赖方两项保证；第24条认证信息保存
期限至少为证书失效后五年；第25条主管部门制定管理办法
与监督管理；第26条境外证书经核准的同等法律效力；
第29条未经许可提供认证服务的责令停止、没收与罚款档次；
第30条未按期报告暂停或者终止服务的罚款；第31条责令
限期改正、吊销与十年禁入、公告通知三层处置；第32条
伪造冒用盗用签名的刑事与民事分流；第33条监督工作人员
行政处分与刑事分流；第35条政务与其他社会活动具体办法
的制定许可。既有登记第4、5、6、9、10、11、12、13、14、
15、17、18、20、23、27、28条不重证；第1条立法目的、
第34条用语定义、第36条施行不在本专题内，施行条款不
另写本地日期比较。

第3条第3款引文在仓库固定镜像中止于冒号，三类不适用
文书的文字取自镜像规范层同一节点的例外字段并在模型
范围说明中写明，不编造镜像外列举。第8条真实性审查
因素与第21条证书载明内容的镜像引文同样止于列举前，
本专题收窄不建模并在此披露，待镜像补齐后另行登记。
「可以」只核许可条件成立，不编码为必须；金额一律整数
分，罚款区间以分计，保存期限以整数月计并断言六十个月
边界两侧。

并列主体、并列行为、并列处置逐项独立入参；合取与析取
为强克莱尼语义，任一析取分支确立时析取即确立，未定
只在可能影响结果时传播、不塌陷为否定、也不污染无关
结论。多项结论依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.CivilCommercial.ElectronicSignature.ScopeCertificationLiability
open CnLaw CnLaw.Organization

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

/-- 3项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerTriple where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供并列要件门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列主体与行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]


@[legal_model] def article2Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 2, "1"⟩, "本法所称电子签名，是指数据电文中以电子形式所含、所附用于识别签名人身份并表明签名人认可其中内容的数据。"⟩
     methods := [.literal]
     conclusion := "数据同时位于数据电文中、以电子形式所含或者所附、用于识别签名人身份并表明签名人认可其中内容时，落入本款电子签名的定义；所含与所附为并列两种形式，任一确立即可，未定只在可能影响结果时传播。"
     scopeNote := "只核第2条第1款电子签名的定义要件；所含、所附逐项独立入参，识别与认可的具体技术方式不在本结论内，落入定义不等于签名可靠或者具有等同手写签名的效力。"
     externalFacts := ["数据是否位于数据电文中", "是否以电子形式所含", "是否以电子形式所附", "是否用于识别签名人身份", "是否表明签名人认可其中内容"] },
   fun inDataMessage contained attached identifiesSigner indicatesApproval => (((inDataMessage.and (contained.or attached)).and identifiesSigner).and indicatesApproval)⟩

theorem article2Para1_established :
    article2Para1.expected .established .established .established .established .established = .established := by
  decide

theorem article2Para1_gates :
    article2Para1.expected .undetermined .established .established .established .established = .undetermined ∧ article2Para1.expected .negated .established .established .established .established = .negated ∧ article2Para1.expected .established .undetermined .established .established .established = .established ∧ article2Para1.expected .established .negated .established .established .established = .established ∧ article2Para1.expected .established .established .undetermined .established .established = .established ∧ article2Para1.expected .established .established .negated .established .established = .established ∧ article2Para1.expected .established .established .established .undetermined .established = .undetermined ∧ article2Para1.expected .established .established .established .negated .established = .negated ∧ article2Para1.expected .established .established .established .established .undetermined = .undetermined ∧ article2Para1.expected .established .established .established .established .negated = .negated := by
  decide

theorem article2Para1_characterization
    (inDataMessage contained attached identifiesSigner indicatesApproval : FactStatus) :
    (article2Para1.expected inDataMessage contained attached identifiesSigner indicatesApproval = .established) ↔
      inDataMessage = .established ∧ (contained = .established ∨ attached = .established) ∧ identifiesSigner = .established ∧ indicatesApproval = .established := by
  simp [article2Para1, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc]

@[legal_model] def article2Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 2, "2"⟩, "本法所称数据电文，是指以电子、光学、磁或者类似手段生成、发送、接收或者储存的信息。"⟩
     methods := [.literal]
     conclusion := "信息以电子、光学、磁或者类似手段之一生成、发送、接收或者储存之一时，落入本款数据电文的定义；手段与处理方式各自并列独立入参，任一分支确立时其余未定不污染。"
     scopeNote := "只核第2条第2款数据电文的定义要件；四种手段与四种处理方式逐项独立入参，「类似手段」的认定为外部事实，落入定义不等于满足书面、原件或者保存形式要求。"
     externalFacts := ["是否以电子手段", "是否以光学手段", "是否以磁手段", "是否以类似手段", "是否生成", "是否发送", "是否接收", "是否储存"] },
   fun electronic optical magnetic similar generated sent received stored => ((((electronic.or optical).or magnetic).or similar).and (((generated.or sent).or received).or stored))⟩

theorem article2Para2_established :
    article2Para2.expected .established .established .established .established .established .established .established .established = .established := by
  decide

theorem article2Para2_gates :
    article2Para2.expected .undetermined .established .established .established .established .established .established .established = .established ∧ article2Para2.expected .negated .established .established .established .established .established .established .established = .established ∧ article2Para2.expected .established .undetermined .established .established .established .established .established .established = .established ∧ article2Para2.expected .established .negated .established .established .established .established .established .established = .established ∧ article2Para2.expected .established .established .undetermined .established .established .established .established .established = .established ∧ article2Para2.expected .established .established .negated .established .established .established .established .established = .established ∧ article2Para2.expected .established .established .established .undetermined .established .established .established .established = .established ∧ article2Para2.expected .established .established .established .negated .established .established .established .established = .established ∧ article2Para2.expected .established .established .established .established .undetermined .established .established .established = .established ∧ article2Para2.expected .established .established .established .established .negated .established .established .established = .established ∧ article2Para2.expected .established .established .established .established .established .undetermined .established .established = .established ∧ article2Para2.expected .established .established .established .established .established .negated .established .established = .established := by
  decide

theorem article2Para2_characterization
    (electronic optical magnetic similar generated sent received stored : FactStatus) :
    (article2Para2.expected electronic optical magnetic similar generated sent received stored = .established) ↔
      (electronic = .established ∨ optical = .established ∨ magnetic = .established ∨ similar = .established) ∧ (generated = .established ∨ sent = .established ∨ received = .established ∨ stored = .established) := by
  simp [article2Para2, factStatus_and_established_iff, factStatus_or_established_iff, or_assoc]

@[legal_model] def article3Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 3, "1"⟩, "民事活动中的合同或者其他文件、单证等文书，当事人可以约定使用或者不使用电子签名、数据电文。"⟩
     methods := [.literal]
     conclusion := "文书为民事活动中的合同或者其他文件、单证等文书时，当事人约定使用或者约定不使用电子签名、数据电文均落入本款许可范围；使用与不使用为并列约定内容，任一确立即可。"
     scopeNote := "只核第3条第1款约定使用或者不使用的许可条件，「可以」不编码为必须约定；合同与其他文件、单证逐项独立入参，约定本身的成立与效力不在本结论内。"
     externalFacts := ["是否民事活动中的合同", "是否民事活动中的其他文件、单证等文书", "当事人是否约定使用电子签名、数据电文", "当事人是否约定不使用电子签名、数据电文"] },
   fun civilContract otherCivilDocument agreedUse agreedNotUse => ((civilContract.or otherCivilDocument).and (agreedUse.or agreedNotUse))⟩

theorem article3Para1_established :
    article3Para1.expected .established .established .established .established = .established := by
  decide

theorem article3Para1_gates :
    article3Para1.expected .undetermined .established .established .established = .established ∧ article3Para1.expected .negated .established .established .established = .established ∧ article3Para1.expected .established .undetermined .established .established = .established ∧ article3Para1.expected .established .negated .established .established = .established ∧ article3Para1.expected .established .established .undetermined .established = .established ∧ article3Para1.expected .established .established .negated .established = .established ∧ article3Para1.expected .established .established .established .undetermined = .established ∧ article3Para1.expected .established .established .established .negated = .established := by
  decide

theorem article3Para1_characterization
    (civilContract otherCivilDocument agreedUse agreedNotUse : FactStatus) :
    (article3Para1.expected civilContract otherCivilDocument agreedUse agreedNotUse = .established) ↔
      (civilContract = .established ∨ otherCivilDocument = .established) ∧ (agreedUse = .established ∨ agreedNotUse = .established) := by
  simp [article3Para1, factStatus_and_established_iff, factStatus_or_established_iff]

@[legal_model] def article3Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 3, "2"⟩, "当事人约定使用电子签名、数据电文的文书，不得仅因为其采用电子签名、数据电文的形式而否定其法律效力。"⟩
     methods := [.literal]
     conclusion := "当事人约定使用电子签名、数据电文的文书，仅因为其采用电子签名、数据电文的形式而否定其法律效力时，触发本款不得否定的禁止；否定若另有形式以外依据，不在本款结论内。"
     scopeNote := "只核第3条第2款仅因形式否定效力的禁止触发；「仅因为」为独立入参，形式以外否定依据的审查不在本结论内；第3条第3款列举文书不适用前款规定，见 article3Para3，本模型不单独编码该除外。"
     externalFacts := ["当事人是否约定使用电子签名、数据电文", "是否否定该文书的法律效力", "否定是否仅因为其采用电子签名、数据电文的形式"] },
   fun agreedUse deniesEffect solelyForm => ((agreedUse.and deniesEffect).and solelyForm)⟩

theorem article3Para2_established :
    article3Para2.expected .established .established .established = .established := by
  decide

theorem article3Para2_gates :
    article3Para2.expected .undetermined .established .established = .undetermined ∧ article3Para2.expected .negated .established .established = .negated ∧ article3Para2.expected .established .undetermined .established = .undetermined ∧ article3Para2.expected .established .negated .established = .negated ∧ article3Para2.expected .established .established .undetermined = .undetermined ∧ article3Para2.expected .established .established .negated = .negated := by
  decide

theorem article3Para2_characterization
    (agreedUse deniesEffect solelyForm : FactStatus) :
    (article3Para2.expected agreedUse deniesEffect solelyForm = .established) ↔
      agreedUse = .established ∧ deniesEffect = .established ∧ solelyForm = .established := by
  simp [article3Para2, factStatus_and_established_iff, and_assoc]

@[legal_model] def article3Para3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 3, "3"⟩, "前款规定不适用下列文书："⟩
     methods := [.literal]
     conclusion := "文书涉及婚姻、收养、继承等人身关系，涉及停止供水、供热、供气等公用事业服务，或者属于法律、行政法规规定的不适用电子文书的其他情形之一时，落入本款前款规定不适用的范围；三类情形并列独立入参。"
     scopeNote := "只核第3条第3款三类不适用文书的触发；仓库固定镜像本款引文止于冒号，三类情形的文字取自镜像规范层同一节点的例外字段并逐项独立入参，「等」所涵盖的其他人身关系与公用事业服务的范围待法学复核，不编造镜像外列举。"
     externalFacts := ["是否涉及婚姻、收养、继承等人身关系", "是否涉及停止供水、供热、供气等公用事业服务", "是否属于法律、行政法规规定的不适用电子文书的其他情形"] },
   fun personalRelations publicUtility otherStatutoryExclusion => ((personalRelations.or publicUtility).or otherStatutoryExclusion)⟩

theorem article3Para3_established :
    article3Para3.expected .established .established .established = .established := by
  decide

theorem article3Para3_gates :
    article3Para3.expected .undetermined .established .established = .established ∧ article3Para3.expected .negated .established .established = .established ∧ article3Para3.expected .established .undetermined .established = .established ∧ article3Para3.expected .established .negated .established = .established ∧ article3Para3.expected .established .established .undetermined = .established ∧ article3Para3.expected .established .established .negated = .established := by
  decide

theorem article3Para3_characterization
    (personalRelations publicUtility otherStatutoryExclusion : FactStatus) :
    (article3Para3.expected personalRelations publicUtility otherStatutoryExclusion = .established) ↔
      personalRelations = .established ∨ publicUtility = .established ∨ otherStatutoryExclusion = .established := by
  simp [article3Para3, factStatus_or_established_iff, or_assoc]

@[legal_model] def article7 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 7, "1"⟩, "数据电文不得仅因为其是以电子、光学、磁或者类似手段生成、发送、接收或者储存的而被拒绝作为证据使用。"⟩
     methods := [.literal]
     conclusion := "数据电文仅因为其是以电子、光学、磁或者类似手段生成、发送、接收或者储存的而被拒绝作为证据使用时，触发本条不得拒绝的禁止；手段与处理方式并列独立入参，任一分支确立时其余未定不污染。"
     scopeNote := "只核第7条仅因生成、发送、接收或者储存手段拒绝作为证据使用的禁止触发；「仅因为」为独立入参，真实性审查因素（第8条，镜像引文止于列举前、本专题不建模）与证明力不在本结论内。"
     externalFacts := ["是否被拒绝作为证据使用", "拒绝是否仅因为其生成、发送、接收或者储存的手段", "是否以电子手段", "是否以光学手段", "是否以磁手段", "是否以类似手段", "是否生成", "是否发送", "是否接收", "是否储存"] },
   fun rejectedAsEvidence solelyMeans electronic optical magnetic similar generated sent received stored => (((rejectedAsEvidence.and solelyMeans).and (((electronic.or optical).or magnetic).or similar)).and (((generated.or sent).or received).or stored))⟩

theorem article7_established :
    article7.expected .established .established .established .established .established .established .established .established .established .established = .established := by
  decide

theorem article7_gates :
    article7.expected .undetermined .established .established .established .established .established .established .established .established .established = .undetermined ∧ article7.expected .negated .established .established .established .established .established .established .established .established .established = .negated ∧ article7.expected .established .undetermined .established .established .established .established .established .established .established .established = .undetermined ∧ article7.expected .established .negated .established .established .established .established .established .established .established .established = .negated ∧ article7.expected .established .established .undetermined .established .established .established .established .established .established .established = .established ∧ article7.expected .established .established .negated .established .established .established .established .established .established .established = .established ∧ article7.expected .established .established .established .undetermined .established .established .established .established .established .established = .established ∧ article7.expected .established .established .established .negated .established .established .established .established .established .established = .established ∧ article7.expected .established .established .established .established .undetermined .established .established .established .established .established = .established ∧ article7.expected .established .established .established .established .negated .established .established .established .established .established = .established ∧ article7.expected .established .established .established .established .established .undetermined .established .established .established .established = .established ∧ article7.expected .established .established .established .established .established .negated .established .established .established .established = .established := by
  decide

theorem article7_characterization
    (rejectedAsEvidence solelyMeans electronic optical magnetic similar generated sent received stored : FactStatus) :
    (article7.expected rejectedAsEvidence solelyMeans electronic optical magnetic similar generated sent received stored = .established) ↔
      rejectedAsEvidence = .established ∧ solelyMeans = .established ∧ (electronic = .established ∨ optical = .established ∨ magnetic = .established ∨ similar = .established) ∧ (generated = .established ∨ sent = .established ∨ received = .established ∨ stored = .established) := by
  simp [article7, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article16 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 16, "1"⟩, "电子签名需要第三方认证的，由依法设立的电子认证服务提供者提供认证服务。"⟩
     methods := [.literal]
     conclusion := "电子签名需要第三方认证，且提供者为依法设立的电子认证服务提供者时，触发本条由该提供者提供认证服务的条件；需要第三方认证未定或者提供者依法设立未定时保留未定，不编码为不得认证。"
     scopeNote := "只核第16条第三方认证的提供主体条件；是否需要第三方认证与提供者是否依法设立逐项独立入参，认证服务的具体内容与许可条件（第17、18条既有登记）不在本结论内。"
     externalFacts := ["电子签名是否需要第三方认证", "提供者是否为依法设立的电子认证服务提供者"] },
   fun needsThirdParty lawfullyEstablishedProvider => (needsThirdParty.and lawfullyEstablishedProvider)⟩

theorem article16_established :
    article16.expected .established .established = .established := by
  decide

theorem article16_gates :
    article16.expected .undetermined .established = .undetermined ∧ article16.expected .negated .established = .negated ∧ article16.expected .established .undetermined = .undetermined ∧ article16.expected .established .negated = .negated := by
  decide

theorem article16_characterization
    (needsThirdParty lawfullyEstablishedProvider : FactStatus) :
    (article16.expected needsThirdParty lawfullyEstablishedProvider = .established) ↔
      needsThirdParty = .established ∧ lawfullyEstablishedProvider = .established := by
  simp [article16, factStatus_and_established_iff]

@[legal_model] def article19Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 19, "1"⟩, "电子认证服务提供者应当制定、公布符合国家有关规定的电子认证业务规则，并向国务院信息产业主管部门备案。"⟩
     methods := [.literal]
     conclusion := "主体为电子认证服务提供者，制定并公布符合国家有关规定的电子认证业务规则，并向国务院信息产业主管部门备案时，五项要件同时确立才满足本款义务；制定、公布、备案互不替代。"
     scopeNote := "只核第19条第1款业务规则制定、公布与备案义务的满足条件；主体、制定、公布、符合国家有关规定、备案逐项独立入参，备案缺口的效力与国家有关规定的内容不在本结论内。"
     externalFacts := ["主体是否为电子认证服务提供者", "是否制定电子认证业务规则", "是否公布电子认证业务规则", "业务规则是否符合国家有关规定", "是否向国务院信息产业主管部门备案"] },
   fun isProvider formulatesRules publishesRules compliesNationalRules filesForRecord => ((((isProvider.and formulatesRules).and publishesRules).and compliesNationalRules).and filesForRecord)⟩

theorem article19Para1_established :
    article19Para1.expected .established .established .established .established .established = .established := by
  decide

theorem article19Para1_gates :
    article19Para1.expected .undetermined .established .established .established .established = .undetermined ∧ article19Para1.expected .negated .established .established .established .established = .negated ∧ article19Para1.expected .established .undetermined .established .established .established = .undetermined ∧ article19Para1.expected .established .negated .established .established .established = .negated ∧ article19Para1.expected .established .established .undetermined .established .established = .undetermined ∧ article19Para1.expected .established .established .negated .established .established = .negated ∧ article19Para1.expected .established .established .established .undetermined .established = .undetermined ∧ article19Para1.expected .established .established .established .negated .established = .negated ∧ article19Para1.expected .established .established .established .established .undetermined = .undetermined ∧ article19Para1.expected .established .established .established .established .negated = .negated := by
  decide

theorem article19Para1_characterization
    (isProvider formulatesRules publishesRules compliesNationalRules filesForRecord : FactStatus) :
    (article19Para1.expected isProvider formulatesRules publishesRules compliesNationalRules filesForRecord = .established) ↔
      isProvider = .established ∧ formulatesRules = .established ∧ publishesRules = .established ∧ compliesNationalRules = .established ∧ filesForRecord = .established := by
  simp [article19Para1, factStatus_and_established_iff, and_assoc]

@[legal_model] def article19Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 19, "2"⟩, "电子认证业务规则应当包括责任范围、作业操作规范、信息安全保障措施等事项。"⟩
     methods := [.literal]
     conclusion := "电子认证业务规则包括责任范围、作业操作规范与信息安全保障措施时，满足本款明示列举事项的要求；「等事项」为开放列举，本结论不排除规则还应包括其他事项。"
     scopeNote := "只核第19条第2款明示列举三事项的包括条件，三事项逐项独立入参；「等事项」的开放范围待法学复核，不把三事项齐备编码为规则内容已经穷尽。"
     externalFacts := ["业务规则是否包括责任范围", "业务规则是否包括作业操作规范", "业务规则是否包括信息安全保障措施"] },
   fun includesLiabilityScope includesOperationNorms includesInfoSecurity => ((includesLiabilityScope.and includesOperationNorms).and includesInfoSecurity)⟩

theorem article19Para2_established :
    article19Para2.expected .established .established .established = .established := by
  decide

theorem article19Para2_gates :
    article19Para2.expected .undetermined .established .established = .undetermined ∧ article19Para2.expected .negated .established .established = .negated ∧ article19Para2.expected .established .undetermined .established = .undetermined ∧ article19Para2.expected .established .negated .established = .negated ∧ article19Para2.expected .established .established .undetermined = .undetermined ∧ article19Para2.expected .established .established .negated = .negated := by
  decide

theorem article19Para2_characterization
    (includesLiabilityScope includesOperationNorms includesInfoSecurity : FactStatus) :
    (article19Para2.expected includesLiabilityScope includesOperationNorms includesInfoSecurity = .established) ↔
      includesLiabilityScope = .established ∧ includesOperationNorms = .established ∧ includesInfoSecurity = .established := by
  simp [article19Para2, factStatus_and_established_iff, and_assoc]

@[legal_model] def article22 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 22, "1"⟩, "电子认证服务提供者应当保证电子签名认证证书内容在有效期内完整、准确，并保证电子签名依赖方能够证实或者了解电子签名认证证书所载内容及其他有关事项。"⟩
     methods := [.literal]
     conclusion := "主体为电子认证服务提供者时，保证证书内容在有效期内完整、准确触发第一项保证义务；保证依赖方能够证实或者了解证书所载内容及其他有关事项触发第二项保证义务，证实与了解并列任一即可，两项互不替代。"
     scopeNote := "只核第22条两项保证义务的触发条件，结论依次为证书内容完整准确保证、依赖方证实或者了解保证；主体、有效期内、完整、准确、证实、了解逐项独立入参，保证落空的责任不在本结论内。"
     externalFacts := ["主体是否为电子认证服务提供者", "是否在证书有效期内", "证书内容是否完整", "证书内容是否准确", "依赖方是否能够证实证书所载内容及其他有关事项", "依赖方是否能够了解证书所载内容及其他有关事项"] },
   fun isProvider withinValidity contentComplete contentAccurate canVerify canLearn => ⟨(((isProvider.and withinValidity).and contentComplete).and contentAccurate), (isProvider.and (canVerify.or canLearn))⟩⟩

theorem article22_established :
    (article22.expected .established .established .established .established .established .established).firstTrigger = .established ∧ (article22.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article22_gates :
    (article22.expected .undetermined .established .established .established .established .established).firstTrigger = .undetermined ∧ (article22.expected .undetermined .established .established .established .established .established).secondTrigger = .undetermined ∧ (article22.expected .negated .established .established .established .established .established).firstTrigger = .negated ∧ (article22.expected .negated .established .established .established .established .established).secondTrigger = .negated ∧ (article22.expected .established .undetermined .established .established .established .established).firstTrigger = .undetermined ∧ (article22.expected .established .undetermined .established .established .established .established).secondTrigger = .established ∧ (article22.expected .established .negated .established .established .established .established).firstTrigger = .negated ∧ (article22.expected .established .negated .established .established .established .established).secondTrigger = .established ∧ (article22.expected .established .established .undetermined .established .established .established).firstTrigger = .undetermined ∧ (article22.expected .established .established .undetermined .established .established .established).secondTrigger = .established ∧ (article22.expected .established .established .negated .established .established .established).firstTrigger = .negated ∧ (article22.expected .established .established .negated .established .established .established).secondTrigger = .established := by
  decide

theorem article22_characterization
    (isProvider withinValidity contentComplete contentAccurate canVerify canLearn : FactStatus) :
    ((article22.expected isProvider withinValidity contentComplete contentAccurate canVerify canLearn).firstTrigger = .established ∧ (article22.expected isProvider withinValidity contentComplete contentAccurate canVerify canLearn).secondTrigger = .established) ↔
      (isProvider = .established ∧ withinValidity = .established ∧ contentComplete = .established ∧ contentAccurate = .established) ∧ (isProvider = .established ∧ (canVerify = .established ∨ canLearn = .established)) := by
  simp [article22, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc]

@[legal_model] def article25 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 25, "1"⟩, "国务院信息产业主管部门依照本法制定电子认证服务业的具体管理办法，对电子认证服务提供者依法实施监督管理。"⟩
     methods := [.literal]
     conclusion := "主体为国务院信息产业主管部门并依照本法时，制定电子认证服务业的具体管理办法触发第一项权限；对电子认证服务提供者依法实施监督管理触发第二项权限，两项互不替代。"
     scopeNote := "只核第25条制定具体管理办法与实施监督管理两项权限的触发条件，结论依次对应两项；主体、依照本法、制定办法、依法监督管理逐项独立入参，具体管理办法内容不在本结论内。"
     externalFacts := ["主体是否为国务院信息产业主管部门", "是否依照本法", "是否制定电子认证服务业的具体管理办法", "是否对电子认证服务提供者依法实施监督管理"] },
   fun isCompetentDepartment perThisLaw formulatesMeasures supervisesProviders => ⟨((isCompetentDepartment.and perThisLaw).and formulatesMeasures), (isCompetentDepartment.and supervisesProviders)⟩⟩

theorem article25_established :
    (article25.expected .established .established .established .established).firstTrigger = .established ∧ (article25.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article25_gates :
    (article25.expected .undetermined .established .established .established).firstTrigger = .undetermined ∧ (article25.expected .undetermined .established .established .established).secondTrigger = .undetermined ∧ (article25.expected .negated .established .established .established).firstTrigger = .negated ∧ (article25.expected .negated .established .established .established).secondTrigger = .negated ∧ (article25.expected .established .undetermined .established .established).firstTrigger = .undetermined ∧ (article25.expected .established .undetermined .established .established).secondTrigger = .established ∧ (article25.expected .established .negated .established .established).firstTrigger = .negated ∧ (article25.expected .established .negated .established .established).secondTrigger = .established ∧ (article25.expected .established .established .undetermined .established).firstTrigger = .undetermined ∧ (article25.expected .established .established .undetermined .established).secondTrigger = .established ∧ (article25.expected .established .established .negated .established).firstTrigger = .negated ∧ (article25.expected .established .established .negated .established).secondTrigger = .established := by
  decide

theorem article25_characterization
    (isCompetentDepartment perThisLaw formulatesMeasures supervisesProviders : FactStatus) :
    ((article25.expected isCompetentDepartment perThisLaw formulatesMeasures supervisesProviders).firstTrigger = .established ∧ (article25.expected isCompetentDepartment perThisLaw formulatesMeasures supervisesProviders).secondTrigger = .established) ↔
      (isCompetentDepartment = .established ∧ perThisLaw = .established ∧ formulatesMeasures = .established) ∧ (isCompetentDepartment = .established ∧ supervisesProviders = .established) := by
  simp [article25, factStatus_and_established_iff, and_assoc]

@[legal_model] def article26 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 26, "1"⟩, "经国务院信息产业主管部门根据有关协议或者对等原则核准后，中华人民共和国境外的电子认证服务提供者在境外签发的电子签名认证证书与依照本法设立的电子认证服务提供者签发的电子签名认证证书具有同等的法律效力。"⟩
     methods := [.literal]
     conclusion := "境外电子认证服务提供者在境外签发的证书，经国务院信息产业主管部门根据有关协议或者对等原则核准后，具有与依照本法设立的提供者签发证书同等的法律效力；协议与对等原则为并列核准依据，任一确立即可，未核准不编码为证书无效。"
     scopeNote := "只核第26条境外证书同等法律效力的触发条件；境外签发、核准、协议依据、对等原则逐项独立入参，核准程序与协议内容不在本结论内。"
     externalFacts := ["证书是否为中华人民共和国境外的电子认证服务提供者在境外签发", "是否经国务院信息产业主管部门核准", "核准是否根据有关协议", "核准是否根据对等原则"] },
   fun foreignIssued approved agreementBasis reciprocityBasis => ((foreignIssued.and approved).and (agreementBasis.or reciprocityBasis))⟩

theorem article26_established :
    article26.expected .established .established .established .established = .established := by
  decide

theorem article26_gates :
    article26.expected .undetermined .established .established .established = .undetermined ∧ article26.expected .negated .established .established .established = .negated ∧ article26.expected .established .undetermined .established .established = .undetermined ∧ article26.expected .established .negated .established .established = .negated ∧ article26.expected .established .established .undetermined .established = .established ∧ article26.expected .established .established .negated .established = .established ∧ article26.expected .established .established .established .undetermined = .established ∧ article26.expected .established .established .established .negated = .established := by
  decide

theorem article26_characterization
    (foreignIssued approved agreementBasis reciprocityBasis : FactStatus) :
    (article26.expected foreignIssued approved agreementBasis reciprocityBasis = .established) ↔
      foreignIssued = .established ∧ approved = .established ∧ (agreementBasis = .established ∨ reciprocityBasis = .established) := by
  simp [article26, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc]

@[legal_model] def article31 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 31, "1"⟩, "电子认证服务提供者不遵守认证业务规则、未妥善保存与认证相关的信息，或者有其他违法行为的，由国务院信息产业主管部门责令限期改正；逾期未改正的，吊销电子认证许可证书，其直接负责的主管人员和其他直接责任人员十年内不得从事电子认证服务。吊销电子认证许可证书的，应当予以公告并通知工商行政管理部门。"⟩
     methods := [.literal]
     conclusion := "提供者不遵守认证业务规则、未妥善保存与认证相关的信息或者有其他违法行为之一时，触发责令限期改正；逾期未改正另触发吊销许可证书与直接负责的主管人员和其他直接责任人员十年内不得从事电子认证服务；吊销后另触发公告并通知工商行政管理部门，三项处置分层触发。"
     scopeNote := "只核第31条三层处置的触发条件，结论依次为责令限期改正、吊销与十年禁入、公告并通知；三种违法情形、逾期未改正、直接负责的主管人员、其他直接责任人员逐项独立入参，改正期限与禁入起算不在本结论内。"
     externalFacts := ["主体是否为电子认证服务提供者", "是否不遵守认证业务规则", "是否未妥善保存与认证相关的信息", "是否有其他违法行为", "是否逾期未改正", "对象是否为直接负责的主管人员", "对象是否为其他直接责任人员"] },
   fun isProvider violatesRules failsPreserveInfo otherIllegalAct overdueUncorrected directlyResponsibleManager otherDirectlyResponsible => ⟨(isProvider.and ((violatesRules.or failsPreserveInfo).or otherIllegalAct)), (((isProvider.and ((violatesRules.or failsPreserveInfo).or otherIllegalAct)).and overdueUncorrected).and (directlyResponsibleManager.or otherDirectlyResponsible)), ((isProvider.and ((violatesRules.or failsPreserveInfo).or otherIllegalAct)).and overdueUncorrected)⟩⟩

theorem article31_established :
    (article31.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧ (article31.expected .established .established .established .established .established .established .established).secondTrigger = .established ∧ (article31.expected .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article31_gates :
    (article31.expected .undetermined .established .established .established .established .established .established).firstTrigger = .undetermined ∧ (article31.expected .undetermined .established .established .established .established .established .established).secondTrigger = .undetermined ∧ (article31.expected .undetermined .established .established .established .established .established .established).thirdTrigger = .undetermined ∧ (article31.expected .negated .established .established .established .established .established .established).firstTrigger = .negated ∧ (article31.expected .negated .established .established .established .established .established .established).secondTrigger = .negated ∧ (article31.expected .negated .established .established .established .established .established .established).thirdTrigger = .negated ∧ (article31.expected .established .undetermined .established .established .established .established .established).firstTrigger = .established ∧ (article31.expected .established .undetermined .established .established .established .established .established).secondTrigger = .established ∧ (article31.expected .established .undetermined .established .established .established .established .established).thirdTrigger = .established ∧ (article31.expected .established .negated .established .established .established .established .established).firstTrigger = .established ∧ (article31.expected .established .negated .established .established .established .established .established).secondTrigger = .established ∧ (article31.expected .established .negated .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article31_characterization
    (isProvider violatesRules failsPreserveInfo otherIllegalAct overdueUncorrected directlyResponsibleManager otherDirectlyResponsible : FactStatus) :
    ((article31.expected isProvider violatesRules failsPreserveInfo otherIllegalAct overdueUncorrected directlyResponsibleManager otherDirectlyResponsible).firstTrigger = .established ∧ (article31.expected isProvider violatesRules failsPreserveInfo otherIllegalAct overdueUncorrected directlyResponsibleManager otherDirectlyResponsible).secondTrigger = .established ∧ (article31.expected isProvider violatesRules failsPreserveInfo otherIllegalAct overdueUncorrected directlyResponsibleManager otherDirectlyResponsible).thirdTrigger = .established) ↔
      (isProvider = .established ∧ (violatesRules = .established ∨ failsPreserveInfo = .established ∨ otherIllegalAct = .established)) ∧ (isProvider = .established ∧ (violatesRules = .established ∨ failsPreserveInfo = .established ∨ otherIllegalAct = .established) ∧ overdueUncorrected = .established ∧ (directlyResponsibleManager = .established ∨ otherDirectlyResponsible = .established)) ∧ (isProvider = .established ∧ (violatesRules = .established ∨ failsPreserveInfo = .established ∨ otherIllegalAct = .established) ∧ overdueUncorrected = .established) := by
  simp [article31, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article32 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 32, "1"⟩, "伪造、冒用、盗用他人的电子签名，构成犯罪的，依法追究刑事责任；给他人造成损失的，依法承担民事责任。"⟩
     methods := [.literal]
     conclusion := "伪造、冒用或者盗用他人的电子签名并构成犯罪时，触发依法追究刑事责任；给他人造成损失时触发依法承担民事责任，两路独立，构成犯罪未定不污染民事责任一路。"
     scopeNote := "只核第32条刑事与民事两路责任的触发条件，结论依次为刑事责任、民事责任；伪造、冒用、盗用、构成犯罪、给他人造成损失逐项独立入参，罪名刑罚与赔偿数额不在本结论内。"
     externalFacts := ["是否伪造他人的电子签名", "是否冒用他人的电子签名", "是否盗用他人的电子签名", "是否构成犯罪", "是否给他人造成损失"] },
   fun forges impersonates stealsUse constitutesCrime causesLoss => ⟨(((forges.or impersonates).or stealsUse).and constitutesCrime), (((forges.or impersonates).or stealsUse).and causesLoss)⟩⟩

theorem article32_established :
    (article32.expected .established .established .established .established .established).firstTrigger = .established ∧ (article32.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article32_gates :
    (article32.expected .undetermined .established .established .established .established).firstTrigger = .established ∧ (article32.expected .undetermined .established .established .established .established).secondTrigger = .established ∧ (article32.expected .negated .established .established .established .established).firstTrigger = .established ∧ (article32.expected .negated .established .established .established .established).secondTrigger = .established ∧ (article32.expected .established .undetermined .established .established .established).firstTrigger = .established ∧ (article32.expected .established .undetermined .established .established .established).secondTrigger = .established ∧ (article32.expected .established .negated .established .established .established).firstTrigger = .established ∧ (article32.expected .established .negated .established .established .established).secondTrigger = .established ∧ (article32.expected .established .established .undetermined .established .established).firstTrigger = .established ∧ (article32.expected .established .established .undetermined .established .established).secondTrigger = .established ∧ (article32.expected .established .established .negated .established .established).firstTrigger = .established ∧ (article32.expected .established .established .negated .established .established).secondTrigger = .established := by
  decide

theorem article32_characterization
    (forges impersonates stealsUse constitutesCrime causesLoss : FactStatus) :
    ((article32.expected forges impersonates stealsUse constitutesCrime causesLoss).firstTrigger = .established ∧ (article32.expected forges impersonates stealsUse constitutesCrime causesLoss).secondTrigger = .established) ↔
      ((forges = .established ∨ impersonates = .established ∨ stealsUse = .established) ∧ constitutesCrime = .established) ∧ ((forges = .established ∨ impersonates = .established ∨ stealsUse = .established) ∧ causesLoss = .established) := by
  simp [article32, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article33 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 33, "1"⟩, "依照本法负责电子认证服务业监督管理工作的部门的工作人员，不依法履行行政许可、监督管理职责的，依法给予行政处分；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "监督管理部门工作人员不依法履行行政许可或者监督管理职责时，触发依法给予行政处分；另构成犯罪时触发依法追究刑事责任，构成犯罪未定不污染行政处分一路。"
     scopeNote := "只核第33条行政处分与刑事责任两路的触发条件，结论依次为行政处分、刑事责任；工作人员主体、不依法履行行政许可职责、不依法履行监督管理职责、构成犯罪逐项独立入参，处分档次与罪名刑罚不在本结论内。"
     externalFacts := ["主体是否为依照本法负责电子认证服务业监督管理工作的部门的工作人员", "是否不依法履行行政许可职责", "是否不依法履行监督管理职责", "是否构成犯罪"] },
   fun isSupervisionStaff failsLicensingDuty failsSupervisionDuty constitutesCrime => ⟨(isSupervisionStaff.and (failsLicensingDuty.or failsSupervisionDuty)), ((isSupervisionStaff.and (failsLicensingDuty.or failsSupervisionDuty)).and constitutesCrime)⟩⟩

theorem article33_established :
    (article33.expected .established .established .established .established).firstTrigger = .established ∧ (article33.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article33_gates :
    (article33.expected .undetermined .established .established .established).firstTrigger = .undetermined ∧ (article33.expected .undetermined .established .established .established).secondTrigger = .undetermined ∧ (article33.expected .negated .established .established .established).firstTrigger = .negated ∧ (article33.expected .negated .established .established .established).secondTrigger = .negated ∧ (article33.expected .established .undetermined .established .established).firstTrigger = .established ∧ (article33.expected .established .undetermined .established .established).secondTrigger = .established ∧ (article33.expected .established .negated .established .established).firstTrigger = .established ∧ (article33.expected .established .negated .established .established).secondTrigger = .established ∧ (article33.expected .established .established .undetermined .established).firstTrigger = .established ∧ (article33.expected .established .established .undetermined .established).secondTrigger = .established ∧ (article33.expected .established .established .negated .established).firstTrigger = .established ∧ (article33.expected .established .established .negated .established).secondTrigger = .established := by
  decide

theorem article33_characterization
    (isSupervisionStaff failsLicensingDuty failsSupervisionDuty constitutesCrime : FactStatus) :
    ((article33.expected isSupervisionStaff failsLicensingDuty failsSupervisionDuty constitutesCrime).firstTrigger = .established ∧ (article33.expected isSupervisionStaff failsLicensingDuty failsSupervisionDuty constitutesCrime).secondTrigger = .established) ↔
      (isSupervisionStaff = .established ∧ (failsLicensingDuty = .established ∨ failsSupervisionDuty = .established)) ∧ (isSupervisionStaff = .established ∧ (failsLicensingDuty = .established ∨ failsSupervisionDuty = .established) ∧ constitutesCrime = .established) := by
  simp [article33, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc]

@[legal_model] def article35 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 35, "1"⟩, "国务院或者国务院规定的部门可以依据本法制定政务活动和其他社会活动中使用电子签名、数据电文的具体办法。"⟩
     methods := [.literal]
     conclusion := "主体为国务院或者国务院规定的部门，依据本法制定政务活动或者其他社会活动中使用电子签名、数据电文的具体办法时，落入本条许可范围；「可以」不编码为必须制定。"
     scopeNote := "只核第35条制定具体办法的许可条件；国务院、国务院规定的部门、政务活动、其他社会活动逐项独立入参，具体办法内容不在本结论内。"
     externalFacts := ["主体是否为国务院", "主体是否为国务院规定的部门", "是否依据本法", "办法是否用于政务活动中使用电子签名、数据电文", "办法是否用于其他社会活动中使用电子签名、数据电文"] },
   fun isStateCouncil isDesignatedDepartment perThisLaw governmentActivity otherSocialActivity => (((isStateCouncil.or isDesignatedDepartment).and perThisLaw).and (governmentActivity.or otherSocialActivity))⟩

theorem article35_established :
    article35.expected .established .established .established .established .established = .established := by
  decide

theorem article35_gates :
    article35.expected .undetermined .established .established .established .established = .established ∧ article35.expected .negated .established .established .established .established = .established ∧ article35.expected .established .undetermined .established .established .established = .established ∧ article35.expected .established .negated .established .established .established = .established ∧ article35.expected .established .established .undetermined .established .established = .undetermined ∧ article35.expected .established .established .negated .established .established = .negated ∧ article35.expected .established .established .established .undetermined .established = .established ∧ article35.expected .established .established .established .negated .established = .established ∧ article35.expected .established .established .established .established .undetermined = .established ∧ article35.expected .established .established .established .established .negated = .established := by
  decide

theorem article35_characterization
    (isStateCouncil isDesignatedDepartment perThisLaw governmentActivity otherSocialActivity : FactStatus) :
    (article35.expected isStateCouncil isDesignatedDepartment perThisLaw governmentActivity otherSocialActivity = .established) ↔
      (isStateCouncil = .established ∨ isDesignatedDepartment = .established) ∧ perThisLaw = .established ∧ (governmentActivity = .established ∨ otherSocialActivity = .established) := by
  simp [article35, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc]

/-- 第24条保存期限：期限以整数月计，至少为证书失效后五年
（六十个月）；恰满六十个月满足，五十九个月不满足。 -/
@[legal_model] def article24 :
    LegalModel (FactStatus → FactStatus → Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 24, "1"⟩, "电子认证服务提供者应当妥善保存与认证相关的信息，信息保存期限至少为电子签名认证证书失效后五年。"⟩
     methods := [.literal]
     conclusion := "主体为电子认证服务提供者、妥善保存与认证相关的信息且保存期限至少为电子签名认证证书失效后五年时，满足本条保存要求；恰满五年满足，不足五年不满足。"
     scopeNote := "只核第24条保存义务与五年下限；期限以整数月计（五年为六十个月），起算点为电子签名认证证书失效，失效时点的认定为外部事实，保存方式不在本结论内。"
     externalFacts := ["主体是否为电子认证服务提供者", "是否妥善保存与认证相关的信息", "自电子签名认证证书失效起的保存期限月数"] },
   fun isProvider preservesInfo retentionMonths =>
     isProvider.and (preservesInfo.and (if 60 ≤ retentionMonths then .established else .negated))⟩

theorem article24_established :
    article24.expected .established .established 60 = .established := by
  decide

theorem article24_gates :
    article24.expected .established .established 59 = .negated ∧
      article24.expected .established .established 61 = .established ∧
      article24.expected .undetermined .established 60 = .undetermined ∧
      article24.expected .established .undetermined 60 = .undetermined ∧
      article24.expected .established .established 0 = .negated := by
  decide

theorem article24_characterization
    (isProvider preservesInfo : FactStatus) (retentionMonths : Nat) :
    article24.expected isProvider preservesInfo retentionMonths = .established ↔
      isProvider = .established ∧ preservesInfo = .established ∧ 60 ≤ retentionMonths := by
  cases isProvider <;> cases preservesInfo <;>
    simp only [article24, factStatus_and_established_iff] <;>
    split <;> simp_all

/-- 第29条罚款区间，金额整数分：违法所得三十万元（30000000分）
以上处一倍以上三倍以下；没有或者不足三十万元处十万元
（10000000分）以上三十万元以下。未经许可未确立或者违法
所得为负时无结果，不编码零罚款。 -/
@[legal_auxiliary "第29条罚款区间计算，金额整数分，门槛三十万元"]
def article29FineRange (unlicensed : FactStatus) (illegalGainFen : Int) :
    Option (Int × Int) :=
  if unlicensed = .established ∧ 0 ≤ illegalGainFen then
    if 30000000 ≤ illegalGainFen then some (illegalGainFen, 3 * illegalGainFen)
    else some (10000000, 30000000)
  else none

@[legal_model] def article29 :
    LegalModel (FactStatus → Int → Option (Int × Int)) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 29, "1"⟩, "未经许可提供电子认证服务的，由国务院信息产业主管部门责令停止违法行为；有违法所得的，没收违法所得；违法所得三十万元以上的，处违法所得一倍以上三倍以下的罚款；没有违法所得或者违法所得不足三十万元的，处十万元以上三十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "未经许可提供电子认证服务确立时，违法所得三十万元以上的罚款区间为违法所得一倍至三倍，没有或者不足三十万元的罚款区间为十万元至三十万元；恰达三十万元落入倍数档，两档在三十万元处相接。"
     scopeNote := "只核第29条罚款区间，金额整数分；责令停止违法行为与没收违法所得的触发见 article29Triggers，违法所得核定为外部事实，未经许可未确立或者违法所得为负时无结果、不编码零罚款，区间内裁量不在本结论内。"
     externalFacts := ["是否未经许可提供电子认证服务", "违法所得金额（分）"] },
   article29FineRange⟩

theorem article29_established :
    article29.expected .established 30000000 = some (30000000, 90000000) ∧
      article29.expected .established 0 = some (10000000, 30000000) := by
  decide

theorem article29_gates :
    article29.expected .established 29999999 = some (10000000, 30000000) ∧
      article29.expected .established 30000001 = some (30000001, 90000003) ∧
      article29.expected .undetermined 30000000 = none ∧
      article29.expected .negated 30000000 = none ∧
      article29.expected .established (-1) = none := by
  decide

theorem article29_characterization (illegalGainFen : Int)
    (h : 30000000 ≤ illegalGainFen) :
    article29.expected .established illegalGainFen =
      some (illegalGainFen, 3 * illegalGainFen) := by
  simp only [article29, article29FineRange]
  rw [ite_eq_left ⟨trivial, by omega⟩, ite_eq_left h]

theorem article29_below_threshold (illegalGainFen : Int)
    (h0 : 0 ≤ illegalGainFen) (h : illegalGainFen < 30000000) :
    article29.expected .established illegalGainFen = some (10000000, 30000000) := by
  simp only [article29, article29FineRange]
  rw [ite_eq_left ⟨trivial, h0⟩, ite_eq_right (by omega)]

/-- 第29条责令停止与没收触发，与罚款区间分列。 -/
@[legal_model] def article29Triggers :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 29, "1"⟩, "未经许可提供电子认证服务的，由国务院信息产业主管部门责令停止违法行为；有违法所得的，没收违法所得；违法所得三十万元以上的，处违法所得一倍以上三倍以下的罚款；没有违法所得或者违法所得不足三十万元的，处十万元以上三十万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "未经许可提供电子认证服务时触发责令停止违法行为；另有违法所得时触发没收违法所得，两项互不替代。"
     scopeNote := "只核第29条责令停止与没收两项处置的触发条件，结论依次对应两项；未经许可与有违法所得逐项独立入参，罚款区间见 article29。"
     externalFacts := ["是否未经许可提供电子认证服务", "是否有违法所得"] },
   fun unlicensed hasIllegalGain => ⟨unlicensed, unlicensed.and hasIllegalGain⟩⟩

theorem article29Triggers_established :
    (article29Triggers.expected .established .established).firstTrigger = .established ∧
      (article29Triggers.expected .established .established).secondTrigger = .established := by
  decide

theorem article29Triggers_gates :
    (article29Triggers.expected .established .undetermined).firstTrigger = .established ∧
      (article29Triggers.expected .established .undetermined).secondTrigger = .undetermined ∧
      (article29Triggers.expected .undetermined .established).firstTrigger = .undetermined ∧
      (article29Triggers.expected .negated .established).secondTrigger = .negated := by
  decide

theorem article29Triggers_characterization
    (unlicensed hasIllegalGain : FactStatus) :
    ((article29Triggers.expected unlicensed hasIllegalGain).firstTrigger = .established ∧
      (article29Triggers.expected unlicensed hasIllegalGain).secondTrigger = .established) ↔
      unlicensed = .established ∧ hasIllegalGain = .established := by
  cases unlicensed <;> cases hasIllegalGain <;> decide

/-- 第30条罚款区间，金额整数分：一万元（1000000分）以上
五万元（5000000分）以下，对象为直接负责的主管人员。 -/
@[legal_model] def article30 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → Option (Int × Int)) :=
  ⟨{ source := ⟨⟨.registered "cn_03_019", "2019-04-23", 30, "1"⟩, "电子认证服务提供者暂停或者终止电子认证服务，未在暂停或者终止服务六十日前向国务院信息产业主管部门报告的，由国务院信息产业主管部门对其直接负责的主管人员处一万元以上五万元以下的罚款。"⟩
     methods := [.literal]
     conclusion := "电子认证服务提供者暂停或者终止电子认证服务、未在暂停或者终止服务六十日前报告且对象为直接负责的主管人员时，罚款区间为一万元至五万元；任一要件未确立时无结果，不编码零罚款。"
     scopeNote := "只核第30条罚款区间，金额整数分；暂停、终止、未按六十日期限报告、直接负责的主管人员逐项独立入参，六十日起算与区间内裁量不在本结论内。"
     externalFacts := ["电子认证服务提供者是否暂停电子认证服务", "电子认证服务提供者是否终止电子认证服务", "是否未在暂停或者终止服务六十日前向国务院信息产业主管部门报告", "对象是否为直接负责的主管人员"] },
   fun suspends terminates failsTimelyReport directlyResponsibleManager =>
     if (suspends.or terminates) = .established ∧ failsTimelyReport = .established ∧
         directlyResponsibleManager = .established then
       some (1000000, 5000000)
     else none⟩

theorem article30_established :
    article30.expected .established .negated .established .established =
        some (1000000, 5000000) ∧
      article30.expected .negated .established .established .established =
        some (1000000, 5000000) := by
  decide

theorem article30_gates :
    article30.expected .undetermined .undetermined .established .established = none ∧
      article30.expected .established .negated .undetermined .established = none ∧
      article30.expected .established .negated .established .undetermined = none ∧
      article30.expected .negated .negated .established .established = none := by
  decide

theorem article30_characterization
    (suspends terminates failsTimelyReport directlyResponsibleManager : FactStatus) :
    article30.expected suspends terminates failsTimelyReport
        directlyResponsibleManager = some (1000000, 5000000) ↔
      (suspends = .established ∨ terminates = .established) ∧
        failsTimelyReport = .established ∧
        directlyResponsibleManager = .established := by
  cases suspends <;> cases terminates <;> cases failsTimelyReport <;>
    cases directlyResponsibleManager <;> decide

end CnLaw.Semantics.CivilCommercial.ElectronicSignature.ScopeCertificationLiability
