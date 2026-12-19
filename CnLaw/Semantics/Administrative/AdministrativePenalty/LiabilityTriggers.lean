import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政处罚法》第76至83条 · 法律责任触发与处置分流

1996年3月17日通过、2021年1月22日修订本（版本键
2021-07-15），全法共86条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Administrative.S026）。

本专题只核八条：第76条违法实施行政处罚五项情形与不
及时立案的责令改正、处分；第77条不使用或者使用非法
单据时当事人的拒绝、检举与非法单据收缴销毁、处分；
第78条自行收缴罚款与返还罚款等款项的责令改正、处分；
第79条截留私分罚款等财物的追缴、处分、刑事责任与执
法人员索取收受财物等行为的刑事责任、处分分流；第80条
使用损毁查封扣押财物的赔偿、处分；第81条违法实施检
查执行措施的赔偿、处分、刑事责任；第82条以行政处罚
代替刑事处罚的责令改正、处分、刑事责任；第83条不予
制止处罚致损害的处分、刑事责任。既有登记第13、14、
32、33、36、51、60、63、64、72条不重证；第76条第1款
镜像引文止于依法给予处分、列举五项镜像未逐项收录，
以明示限定外部事实入参未逐项引用原文；第84条外国人
等适用、第85条期限工作日与第86条施行不在本专题内，
施行条款不另写本地日期比较。

并列行为、并列主体、并列对象、并列处置逐项独立入参；
情节严重、构成犯罪、情节轻微等附加事实未定时只影响
依赖该事实的结论，未定不塌陷为否定、也不污染无关
结论，强三值析取中任一分支确立时结论即确立。第79条
第2款构成犯罪确立时处分不触发、未定时刑事与处分
两路均保留未定。多项结论依次对应各模型结论与范围
说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.AdministrativePenalty.LiabilityTriggers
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

@[legal_auxiliary "三值析取确证条件，供并列行为独立入参的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值否定确证条件，供构成犯罪与处分分流的刻画证明"]
theorem factStatus_not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> simp [FactStatus.not]

@[legal_model] def article76Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 76 "1"
        "行政机关实施行政处罚，有下列情形之一，由上级行政机关或者有关机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分"
     methods := [.literal]
     conclusion := "行政机关实施行政处罚，有没有法定的行政处罚依据、擅自改变行政处罚种类或者幅度、违反法定的行政处罚程序、违反本法第二十条关于委托处罚的规定、执法人员未取得执法证件情形之一时，触发由上级行政机关或者有关机关责令改正，与对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第76条第1款责令改正、依法给予处分两项，依次为第一、第二项结论；镜像引文止于依法给予处分、列举五项情形镜像未逐项收录，五项情形以明示限定为本款下列情形的外部事实逐项独立入参、未逐项引用原文，任一情形确立时两项结论即确立，未定情形不污染已确立情形。"
     externalFacts := ["行政机关是否实施行政处罚", "是否有第76条第1款没有法定的行政处罚依据的情形", "是否有第76条第1款擅自改变行政处罚种类、幅度的情形", "是否有第76条第1款违反法定的行政处罚程序的情形", "是否有第76条第1款违反本法第二十条关于委托处罚的规定的情形", "是否有第76条第1款执法人员未取得执法证件的情形"] },
   fun imposesPenalty noLegalBasis altersKindOrExtent violatesProcedure violatesEntrustment officerWithoutCertificate =>
     ⟨(imposesPenalty.and ((((noLegalBasis.or altersKindOrExtent).or violatesProcedure).or violatesEntrustment).or officerWithoutCertificate)), (imposesPenalty.and ((((noLegalBasis.or altersKindOrExtent).or violatesProcedure).or violatesEntrustment).or officerWithoutCertificate))⟩⟩

theorem article76Paragraph1_established :
    (article76Paragraph1.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article76Paragraph1.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article76Paragraph1_gates :
    (article76Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article76Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article76Paragraph1.expected .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article76Paragraph1.expected .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article76Paragraph1_characterization (imposesPenalty : FactStatus) (noLegalBasis : FactStatus) (altersKindOrExtent : FactStatus) (violatesProcedure : FactStatus) (violatesEntrustment : FactStatus) (officerWithoutCertificate : FactStatus) :
    ((article76Paragraph1.expected imposesPenalty noLegalBasis altersKindOrExtent violatesProcedure violatesEntrustment officerWithoutCertificate).firstTrigger = .established ↔
        (imposesPenalty = .established ∧ ((((noLegalBasis = .established ∨ altersKindOrExtent = .established) ∨ violatesProcedure = .established) ∨ violatesEntrustment = .established) ∨ officerWithoutCertificate = .established))) ∧
      ((article76Paragraph1.expected imposesPenalty noLegalBasis altersKindOrExtent violatesProcedure violatesEntrustment officerWithoutCertificate).secondTrigger = .established ↔
        (imposesPenalty = .established ∧ ((((noLegalBasis = .established ∨ altersKindOrExtent = .established) ∨ violatesProcedure = .established) ∨ violatesEntrustment = .established) ∨ officerWithoutCertificate = .established))) := by
  simp [article76Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article76Paragraph2 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 76 "2"
        "行政机关对符合立案标准的案件不及时立案的，依照前款规定予以处理。"
     methods := [.literal]
     conclusion := "行政机关对符合立案标准的案件不及时立案时，触发依照前款规定予以处理，即由上级行政机关或者有关机关责令改正，与对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第76条第2款依照前款规定责令改正、依法给予处分两项，依次为第一、第二项结论；案件符合立案标准与不及时立案逐项独立入参，立案标准的具体内容不在本结论内。"
     externalFacts := ["案件是否符合立案标准", "行政机关是否不及时立案"] },
   fun caseMeetsFilingStandard failsToFileTimely =>
     ⟨(caseMeetsFilingStandard.and failsToFileTimely), (caseMeetsFilingStandard.and failsToFileTimely)⟩⟩

theorem article76Paragraph2_established :
    (article76Paragraph2.expected .established .established).firstTrigger = .established ∧
      (article76Paragraph2.expected .established .established).secondTrigger = .established := by
  decide

theorem article76Paragraph2_gates :
    (article76Paragraph2.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article76Paragraph2.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article76Paragraph2.expected .negated .negated).firstTrigger = .negated ∧
      (article76Paragraph2.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article76Paragraph2_characterization (caseMeetsFilingStandard : FactStatus) (failsToFileTimely : FactStatus) :
    ((article76Paragraph2.expected caseMeetsFilingStandard failsToFileTimely).firstTrigger = .established ↔
        (caseMeetsFilingStandard = .established ∧ failsToFileTimely = .established)) ∧
      ((article76Paragraph2.expected caseMeetsFilingStandard failsToFileTimely).secondTrigger = .established ↔
        (caseMeetsFilingStandard = .established ∧ failsToFileTimely = .established)) := by
  simp [article76Paragraph2, factStatus_and_established_iff]

@[legal_model] def article77Refusal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 77 "1"
        "行政机关对当事人进行处罚不使用罚款、没收财物单据或者使用非法定部门制发的罚款、没收财物单据的，当事人有权拒绝，并有权予以检举"
     methods := [.literal]
     conclusion := "行政机关对当事人进行处罚不使用罚款、没收财物单据，或者使用非法定部门制发的罚款、没收财物单据时，触发当事人有权拒绝，与当事人有权予以检举。"
     scopeNote := "只核第77条前句当事人有权拒绝、有权予以检举两项，依次为第一、第二项结论；不使用罚款单据、不使用没收财物单据、使用非法定部门制发的罚款单据、使用非法定部门制发的没收财物单据逐项独立入参，任一确立时两项结论即确立。"
     externalFacts := ["行政机关对当事人进行处罚是否不使用罚款单据", "行政机关对当事人进行处罚是否不使用没收财物单据", "行政机关对当事人进行处罚是否使用非法定部门制发的罚款单据", "行政机关对当事人进行处罚是否使用非法定部门制发的没收财物单据"] },
   fun noFineDocument noConfiscationDocument illegalFineDocument illegalConfiscationDocument =>
     ⟨(((noFineDocument.or noConfiscationDocument).or illegalFineDocument).or illegalConfiscationDocument), (((noFineDocument.or noConfiscationDocument).or illegalFineDocument).or illegalConfiscationDocument)⟩⟩

theorem article77Refusal_established :
    (article77Refusal.expected .established .established .established .established).firstTrigger = .established ∧
      (article77Refusal.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article77Refusal_gates :
    (article77Refusal.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article77Refusal.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article77Refusal.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article77Refusal.expected .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article77Refusal_characterization (noFineDocument : FactStatus) (noConfiscationDocument : FactStatus) (illegalFineDocument : FactStatus) (illegalConfiscationDocument : FactStatus) :
    ((article77Refusal.expected noFineDocument noConfiscationDocument illegalFineDocument illegalConfiscationDocument).firstTrigger = .established ↔
        (((noFineDocument = .established ∨ noConfiscationDocument = .established) ∨ illegalFineDocument = .established) ∨ illegalConfiscationDocument = .established)) ∧
      ((article77Refusal.expected noFineDocument noConfiscationDocument illegalFineDocument illegalConfiscationDocument).secondTrigger = .established ↔
        (((noFineDocument = .established ∨ noConfiscationDocument = .established) ∨ illegalFineDocument = .established) ∨ illegalConfiscationDocument = .established)) := by
  simp [article77Refusal, factStatus_or_established_iff]

@[legal_model] def article77IllegalDocuments :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 77 "1"
        "由上级行政机关或者有关机关对使用的非法单据予以收缴销毁，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "行政机关对当事人进行处罚使用非法定部门制发的罚款或者没收财物单据时，触发由上级行政机关或者有关机关对使用的非法单据予以收缴销毁，与对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第77条后句对使用的非法单据予以收缴销毁、依法给予处分两项，依次为第一、第二项结论；使用非法定部门制发的罚款单据与没收财物单据逐项独立入参，不使用单据时是否另行处分不在本模型结论内。"
     externalFacts := ["行政机关对当事人进行处罚是否使用非法定部门制发的罚款单据", "行政机关对当事人进行处罚是否使用非法定部门制发的没收财物单据"] },
   fun illegalFineDocument illegalConfiscationDocument =>
     ⟨(illegalFineDocument.or illegalConfiscationDocument), (illegalFineDocument.or illegalConfiscationDocument)⟩⟩

theorem article77IllegalDocuments_established :
    (article77IllegalDocuments.expected .established .established).firstTrigger = .established ∧
      (article77IllegalDocuments.expected .established .established).secondTrigger = .established := by
  decide

theorem article77IllegalDocuments_gates :
    (article77IllegalDocuments.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article77IllegalDocuments.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article77IllegalDocuments.expected .negated .negated).firstTrigger = .negated ∧
      (article77IllegalDocuments.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article77IllegalDocuments_characterization (illegalFineDocument : FactStatus) (illegalConfiscationDocument : FactStatus) :
    ((article77IllegalDocuments.expected illegalFineDocument illegalConfiscationDocument).firstTrigger = .established ↔
        (illegalFineDocument = .established ∨ illegalConfiscationDocument = .established)) ∧
      ((article77IllegalDocuments.expected illegalFineDocument illegalConfiscationDocument).secondTrigger = .established ↔
        (illegalFineDocument = .established ∨ illegalConfiscationDocument = .established)) := by
  simp [article77IllegalDocuments, factStatus_or_established_iff]

@[legal_model] def article78 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 78 "1"
        "行政机关违反本法第六十七条的规定自行收缴罚款的，财政部门违反本法第七十四条的规定向行政机关返还罚款、没收的违法所得或者拍卖款项的，由上级行政机关或者有关机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "行政机关违反本法第六十七条的规定自行收缴罚款，或者财政部门违反本法第七十四条的规定向行政机关返还罚款、没收的违法所得或者拍卖款项时，触发由上级行政机关或者有关机关责令改正，与对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第78条责令改正、依法给予处分两项，依次为第一、第二项结论；行政机关自行收缴罚款与财政部门返还罚款、没收的违法所得、拍卖款项两类主体四项行为逐项独立入参，任一确立时两项结论即确立，未定行为不污染已确立行为。"
     externalFacts := ["行政机关是否违反本法第六十七条的规定自行收缴罚款", "财政部门是否违反本法第七十四条的规定向行政机关返还罚款", "财政部门是否违反本法第七十四条的规定向行政机关返还没收的违法所得", "财政部门是否违反本法第七十四条的规定向行政机关返还拍卖款项"] },
   fun agencySelfCollectsFine financeReturnsFine financeReturnsConfiscatedGains financeReturnsAuctionProceeds =>
     ⟨(((agencySelfCollectsFine.or financeReturnsFine).or financeReturnsConfiscatedGains).or financeReturnsAuctionProceeds), (((agencySelfCollectsFine.or financeReturnsFine).or financeReturnsConfiscatedGains).or financeReturnsAuctionProceeds)⟩⟩

theorem article78_established :
    (article78.expected .established .established .established .established).firstTrigger = .established ∧
      (article78.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article78_gates :
    (article78.expected .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article78.expected .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article78.expected .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article78.expected .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article78_characterization (agencySelfCollectsFine : FactStatus) (financeReturnsFine : FactStatus) (financeReturnsConfiscatedGains : FactStatus) (financeReturnsAuctionProceeds : FactStatus) :
    ((article78.expected agencySelfCollectsFine financeReturnsFine financeReturnsConfiscatedGains financeReturnsAuctionProceeds).firstTrigger = .established ↔
        (((agencySelfCollectsFine = .established ∨ financeReturnsFine = .established) ∨ financeReturnsConfiscatedGains = .established) ∨ financeReturnsAuctionProceeds = .established)) ∧
      ((article78.expected agencySelfCollectsFine financeReturnsFine financeReturnsConfiscatedGains financeReturnsAuctionProceeds).secondTrigger = .established ↔
        (((agencySelfCollectsFine = .established ∨ financeReturnsFine = .established) ∨ financeReturnsConfiscatedGains = .established) ∨ financeReturnsAuctionProceeds = .established)) := by
  simp [article78, factStatus_or_established_iff]

@[legal_model] def article79Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 79 "1"
        "行政机关截留、私分或者变相私分罚款、没收的违法所得或者财物的，由财政部门或者有关机关予以追缴，对直接负责的主管人员和其他直接责任人员依法给予处分；情节严重构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "行政机关截留、私分或者变相私分罚款、没收的违法所得或者财物时，触发由财政部门或者有关机关予以追缴，与对直接负责的主管人员和其他直接责任人员依法给予处分；情节严重构成犯罪时另触发依法追究刑事责任。"
     scopeNote := "只核第79条第1款予以追缴、依法给予处分、依法追究刑事责任三项，依次为第一至第三项结论；截留、私分、变相私分三类行为与罚款、没收的违法所得、财物三类对象逐项独立入参，情节严重与构成犯罪未定时只影响第三项，罪名与刑罚不在本结论内。"
     externalFacts := ["行政机关是否截留", "行政机关是否私分", "行政机关是否变相私分", "对象是否为罚款", "对象是否为没收的违法所得", "对象是否为财物", "是否情节严重", "是否构成犯罪"] },
   fun withholds dividesPrivately disguisedDivision fineObject confiscatedGainsObject propertyObject seriousCircumstances constitutesCrime =>
     ⟨(((withholds.or dividesPrivately).or disguisedDivision).and ((fineObject.or confiscatedGainsObject).or propertyObject)), (((withholds.or dividesPrivately).or disguisedDivision).and ((fineObject.or confiscatedGainsObject).or propertyObject)), (((((withholds.or dividesPrivately).or disguisedDivision).and ((fineObject.or confiscatedGainsObject).or propertyObject)).and seriousCircumstances).and constitutesCrime)⟩⟩

theorem article79Paragraph1_established :
    (article79Paragraph1.expected .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article79Paragraph1.expected .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article79Paragraph1.expected .established .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article79Paragraph1_gates :
    (article79Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article79Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article79Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article79Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article79Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article79Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article79Paragraph1_characterization (withholds : FactStatus) (dividesPrivately : FactStatus) (disguisedDivision : FactStatus) (fineObject : FactStatus) (confiscatedGainsObject : FactStatus) (propertyObject : FactStatus) (seriousCircumstances : FactStatus) (constitutesCrime : FactStatus) :
    ((article79Paragraph1.expected withholds dividesPrivately disguisedDivision fineObject confiscatedGainsObject propertyObject seriousCircumstances constitutesCrime).firstTrigger = .established ↔
        (((withholds = .established ∨ dividesPrivately = .established) ∨ disguisedDivision = .established) ∧ ((fineObject = .established ∨ confiscatedGainsObject = .established) ∨ propertyObject = .established))) ∧
      ((article79Paragraph1.expected withholds dividesPrivately disguisedDivision fineObject confiscatedGainsObject propertyObject seriousCircumstances constitutesCrime).secondTrigger = .established ↔
        (((withholds = .established ∨ dividesPrivately = .established) ∨ disguisedDivision = .established) ∧ ((fineObject = .established ∨ confiscatedGainsObject = .established) ∨ propertyObject = .established))) ∧
      ((article79Paragraph1.expected withholds dividesPrivately disguisedDivision fineObject confiscatedGainsObject propertyObject seriousCircumstances constitutesCrime).thirdTrigger = .established ↔
        (((((withholds = .established ∨ dividesPrivately = .established) ∨ disguisedDivision = .established) ∧ ((fineObject = .established ∨ confiscatedGainsObject = .established) ∨ propertyObject = .established)) ∧ seriousCircumstances = .established) ∧ constitutesCrime = .established)) := by
  simp [article79Paragraph1, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article79Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 79 "2"
        "执法人员利用职务上的便利，索取或者收受他人财物、将收缴罚款据为己有，构成犯罪的，依法追究刑事责任；情节轻微不构成犯罪的，依法给予处分。"
     methods := [.literal]
     conclusion := "执法人员利用职务上的便利，索取或者收受他人财物、将收缴罚款据为己有，构成犯罪时触发依法追究刑事责任；情节轻微不构成犯罪时另触发依法给予处分。"
     scopeNote := "只核第79条第2款依法追究刑事责任、依法给予处分两项，依次为第一、第二项结论；索取他人财物、收受他人财物、将收缴罚款据为己有逐项独立入参，构成犯罪确立时第二项不触发，构成犯罪未定时两项均保留未定，情节轻微未定时只影响第二项。"
     externalFacts := ["主体是否为执法人员", "是否利用职务上的便利", "是否索取他人财物", "是否收受他人财物", "是否将收缴罚款据为己有", "是否构成犯罪", "是否情节轻微"] },
   fun lawEnforcementOfficer usesPositionConvenience solicitsProperty acceptsProperty appropriatesCollectedFine constitutesCrime minorCircumstances =>
     ⟨(((lawEnforcementOfficer.and usesPositionConvenience).and ((solicitsProperty.or acceptsProperty).or appropriatesCollectedFine)).and constitutesCrime), ((((lawEnforcementOfficer.and usesPositionConvenience).and ((solicitsProperty.or acceptsProperty).or appropriatesCollectedFine)).and minorCircumstances).and (constitutesCrime.not))⟩⟩

theorem article79Paragraph2_established :
    (article79Paragraph2.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article79Paragraph2.expected .established .established .established .established .established .negated .established).secondTrigger = .established := by
  decide

theorem article79Paragraph2_gates :
    (article79Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article79Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article79Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article79Paragraph2.expected .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article79Paragraph2_characterization (lawEnforcementOfficer : FactStatus) (usesPositionConvenience : FactStatus) (solicitsProperty : FactStatus) (acceptsProperty : FactStatus) (appropriatesCollectedFine : FactStatus) (constitutesCrime : FactStatus) (minorCircumstances : FactStatus) :
    ((article79Paragraph2.expected lawEnforcementOfficer usesPositionConvenience solicitsProperty acceptsProperty appropriatesCollectedFine constitutesCrime minorCircumstances).firstTrigger = .established ↔
        (((lawEnforcementOfficer = .established ∧ usesPositionConvenience = .established) ∧ ((solicitsProperty = .established ∨ acceptsProperty = .established) ∨ appropriatesCollectedFine = .established)) ∧ constitutesCrime = .established)) ∧
      ((article79Paragraph2.expected lawEnforcementOfficer usesPositionConvenience solicitsProperty acceptsProperty appropriatesCollectedFine constitutesCrime minorCircumstances).secondTrigger = .established ↔
        ((((lawEnforcementOfficer = .established ∧ usesPositionConvenience = .established) ∧ ((solicitsProperty = .established ∨ acceptsProperty = .established) ∨ appropriatesCollectedFine = .established)) ∧ minorCircumstances = .established) ∧ constitutesCrime = .negated)) := by
  simp [article79Paragraph2, factStatus_or_established_iff, factStatus_and_established_iff, factStatus_not_established_iff]

@[legal_model] def article80 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 80 "1"
        "行政机关使用或者损毁查封、扣押的财物，对当事人造成损失的，应当依法予以赔偿，对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "行政机关使用或者损毁查封、扣押的财物，对当事人造成损失时，触发应当依法予以赔偿，与对直接负责的主管人员和其他直接责任人员依法给予处分。"
     scopeNote := "只核第80条依法予以赔偿、依法给予处分两项，依次为第一、第二项结论；使用查封财物、损毁查封财物、使用扣押财物、损毁扣押财物逐项独立入参，赔偿数额条文未定不在本结论内。"
     externalFacts := ["行政机关是否使用查封的财物", "行政机关是否损毁查封的财物", "行政机关是否使用扣押的财物", "行政机关是否损毁扣押的财物", "是否对当事人造成损失"] },
   fun usesSealedProperty damagesSealedProperty usesDetainedProperty damagesDetainedProperty causesLossToParty =>
     ⟨((((usesSealedProperty.or damagesSealedProperty).or usesDetainedProperty).or damagesDetainedProperty).and causesLossToParty), ((((usesSealedProperty.or damagesSealedProperty).or usesDetainedProperty).or damagesDetainedProperty).and causesLossToParty)⟩⟩

theorem article80_established :
    (article80.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article80.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article80_gates :
    (article80.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article80.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article80.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article80.expected .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article80_characterization (usesSealedProperty : FactStatus) (damagesSealedProperty : FactStatus) (usesDetainedProperty : FactStatus) (damagesDetainedProperty : FactStatus) (causesLossToParty : FactStatus) :
    ((article80.expected usesSealedProperty damagesSealedProperty usesDetainedProperty damagesDetainedProperty causesLossToParty).firstTrigger = .established ↔
        ((((usesSealedProperty = .established ∨ damagesSealedProperty = .established) ∨ usesDetainedProperty = .established) ∨ damagesDetainedProperty = .established) ∧ causesLossToParty = .established)) ∧
      ((article80.expected usesSealedProperty damagesSealedProperty usesDetainedProperty damagesDetainedProperty causesLossToParty).secondTrigger = .established ↔
        ((((usesSealedProperty = .established ∨ damagesSealedProperty = .established) ∨ usesDetainedProperty = .established) ∨ damagesDetainedProperty = .established) ∧ causesLossToParty = .established)) := by
  simp [article80, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article81 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 81 "1"
        "行政机关违法实施检查措施或者执行措施，给公民人身或者财产造成损害、给法人或者其他组织造成损失的，应当依法予以赔偿，对直接负责的主管人员和其他直接责任人员依法给予处分；情节严重构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "行政机关违法实施检查措施或者执行措施，给公民人身或者财产造成损害、给法人或者其他组织造成损失时，触发应当依法予以赔偿，与对直接负责的主管人员和其他直接责任人员依法给予处分；情节严重构成犯罪时另触发依法追究刑事责任。"
     scopeNote := "只核第81条依法予以赔偿、依法给予处分、依法追究刑事责任三项，依次为第一至第三项结论；违法实施检查措施与执行措施、公民人身损害、公民财产损害、法人损失、其他组织损失逐项独立入参，情节严重与构成犯罪未定时只影响第三项，赔偿数额、罪名与刑罚不在本结论内。"
     externalFacts := ["行政机关是否违法实施检查措施", "行政机关是否违法实施执行措施", "是否给公民人身造成损害", "是否给公民财产造成损害", "是否给法人造成损失", "是否给其他组织造成损失", "是否情节严重", "是否构成犯罪"] },
   fun unlawfulInspection unlawfulEnforcement harmCitizenPerson harmCitizenProperty lossLegalPerson lossOtherOrganization seriousCircumstances constitutesCrime =>
     ⟨((unlawfulInspection.or unlawfulEnforcement).and (((harmCitizenPerson.or harmCitizenProperty).or lossLegalPerson).or lossOtherOrganization)), ((unlawfulInspection.or unlawfulEnforcement).and (((harmCitizenPerson.or harmCitizenProperty).or lossLegalPerson).or lossOtherOrganization)), ((((unlawfulInspection.or unlawfulEnforcement).and (((harmCitizenPerson.or harmCitizenProperty).or lossLegalPerson).or lossOtherOrganization)).and seriousCircumstances).and constitutesCrime)⟩⟩

theorem article81_established :
    (article81.expected .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article81.expected .established .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article81.expected .established .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article81_gates :
    (article81.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article81.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article81.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article81.expected .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article81.expected .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article81.expected .negated .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article81_characterization (unlawfulInspection : FactStatus) (unlawfulEnforcement : FactStatus) (harmCitizenPerson : FactStatus) (harmCitizenProperty : FactStatus) (lossLegalPerson : FactStatus) (lossOtherOrganization : FactStatus) (seriousCircumstances : FactStatus) (constitutesCrime : FactStatus) :
    ((article81.expected unlawfulInspection unlawfulEnforcement harmCitizenPerson harmCitizenProperty lossLegalPerson lossOtherOrganization seriousCircumstances constitutesCrime).firstTrigger = .established ↔
        ((unlawfulInspection = .established ∨ unlawfulEnforcement = .established) ∧ (((harmCitizenPerson = .established ∨ harmCitizenProperty = .established) ∨ lossLegalPerson = .established) ∨ lossOtherOrganization = .established))) ∧
      ((article81.expected unlawfulInspection unlawfulEnforcement harmCitizenPerson harmCitizenProperty lossLegalPerson lossOtherOrganization seriousCircumstances constitutesCrime).secondTrigger = .established ↔
        ((unlawfulInspection = .established ∨ unlawfulEnforcement = .established) ∧ (((harmCitizenPerson = .established ∨ harmCitizenProperty = .established) ∨ lossLegalPerson = .established) ∨ lossOtherOrganization = .established))) ∧
      ((article81.expected unlawfulInspection unlawfulEnforcement harmCitizenPerson harmCitizenProperty lossLegalPerson lossOtherOrganization seriousCircumstances constitutesCrime).thirdTrigger = .established ↔
        ((((unlawfulInspection = .established ∨ unlawfulEnforcement = .established) ∧ (((harmCitizenPerson = .established ∨ harmCitizenProperty = .established) ∨ lossLegalPerson = .established) ∨ lossOtherOrganization = .established)) ∧ seriousCircumstances = .established) ∧ constitutesCrime = .established)) := by
  simp [article81, factStatus_or_established_iff, factStatus_and_established_iff]

@[legal_model] def article82 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 82 "1"
        "行政机关对应当依法移交司法机关追究刑事责任的案件不移交，以行政处罚代替刑事处罚，由上级行政机关或者有关机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予处分；情节严重构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "行政机关对应当依法移交司法机关追究刑事责任的案件不移交，以行政处罚代替刑事处罚时，触发由上级行政机关或者有关机关责令改正，与对直接负责的主管人员和其他直接责任人员依法给予处分；情节严重构成犯罪时另触发依法追究刑事责任。"
     scopeNote := "只核第82条责令改正、依法给予处分、依法追究刑事责任三项，依次为第一至第三项结论；案件应当依法移交、不移交、以行政处罚代替刑事处罚逐项独立入参，情节严重与构成犯罪未定时只影响第三项。"
     externalFacts := ["案件是否应当依法移交司法机关追究刑事责任", "行政机关是否不移交", "行政机关是否以行政处罚代替刑事处罚", "是否情节严重", "是否构成犯罪"] },
   fun shouldTransferToJudicialOrgan failsToTransfer substitutesAdminForCriminal seriousCircumstances constitutesCrime =>
     ⟨((shouldTransferToJudicialOrgan.and failsToTransfer).and substitutesAdminForCriminal), ((shouldTransferToJudicialOrgan.and failsToTransfer).and substitutesAdminForCriminal), ((((shouldTransferToJudicialOrgan.and failsToTransfer).and substitutesAdminForCriminal).and seriousCircumstances).and constitutesCrime)⟩⟩

theorem article82_established :
    (article82.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article82.expected .established .established .established .established .established).secondTrigger = .established ∧
      (article82.expected .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article82_gates :
    (article82.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article82.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article82.expected .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article82.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article82.expected .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article82.expected .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article82_characterization (shouldTransferToJudicialOrgan : FactStatus) (failsToTransfer : FactStatus) (substitutesAdminForCriminal : FactStatus) (seriousCircumstances : FactStatus) (constitutesCrime : FactStatus) :
    ((article82.expected shouldTransferToJudicialOrgan failsToTransfer substitutesAdminForCriminal seriousCircumstances constitutesCrime).firstTrigger = .established ↔
        ((shouldTransferToJudicialOrgan = .established ∧ failsToTransfer = .established) ∧ substitutesAdminForCriminal = .established)) ∧
      ((article82.expected shouldTransferToJudicialOrgan failsToTransfer substitutesAdminForCriminal seriousCircumstances constitutesCrime).secondTrigger = .established ↔
        ((shouldTransferToJudicialOrgan = .established ∧ failsToTransfer = .established) ∧ substitutesAdminForCriminal = .established)) ∧
      ((article82.expected shouldTransferToJudicialOrgan failsToTransfer substitutesAdminForCriminal seriousCircumstances constitutesCrime).thirdTrigger = .established ↔
        ((((shouldTransferToJudicialOrgan = .established ∧ failsToTransfer = .established) ∧ substitutesAdminForCriminal = .established) ∧ seriousCircumstances = .established) ∧ constitutesCrime = .established)) := by
  simp [article82, factStatus_and_established_iff]

@[legal_model] def article83 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := .inEdition ⟨"cn_04_026", "2021-07-15"⟩ 83 "1"
        "行政机关对应当予以制止和处罚的违法行为不予制止、处罚，致使公民、法人或者其他组织的合法权益、公共利益和社会秩序遭受损害的，对直接负责的主管人员和其他直接责任人员依法给予处分；情节严重构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "行政机关对应当予以制止和处罚的违法行为不予制止或者不予处罚，致使公民、法人或者其他组织的合法权益、公共利益或者社会秩序遭受损害时，触发对直接负责的主管人员和其他直接责任人员依法给予处分；情节严重构成犯罪时另触发依法追究刑事责任。"
     scopeNote := "只核第83条依法给予处分、依法追究刑事责任两项，依次为第一、第二项结论；不予制止与不予处罚、公民合法权益损害、法人合法权益损害、其他组织合法权益损害、公共利益损害、社会秩序损害逐项独立入参，情节严重与构成犯罪未定时只影响第二项。"
     externalFacts := ["违法行为是否应当予以制止和处罚", "行政机关是否不予制止", "行政机关是否不予处罚", "是否致使公民的合法权益遭受损害", "是否致使法人的合法权益遭受损害", "是否致使其他组织的合法权益遭受损害", "是否致使公共利益遭受损害", "是否致使社会秩序遭受损害", "是否情节严重", "是否构成犯罪"] },
   fun actShouldBeStoppedAndPunished failsToStop failsToPunish harmCitizenRights harmLegalPersonRights harmOtherOrganizationRights harmPublicInterest harmSocialOrder seriousCircumstances constitutesCrime =>
     ⟨((actShouldBeStoppedAndPunished.and (failsToStop.or failsToPunish)).and ((((harmCitizenRights.or harmLegalPersonRights).or harmOtherOrganizationRights).or harmPublicInterest).or harmSocialOrder)), ((((actShouldBeStoppedAndPunished.and (failsToStop.or failsToPunish)).and ((((harmCitizenRights.or harmLegalPersonRights).or harmOtherOrganizationRights).or harmPublicInterest).or harmSocialOrder)).and seriousCircumstances).and constitutesCrime)⟩⟩

theorem article83_established :
    (article83.expected .established .established .established .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article83.expected .established .established .established .established .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article83_gates :
    (article83.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article83.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article83.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article83.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article83_characterization (actShouldBeStoppedAndPunished : FactStatus) (failsToStop : FactStatus) (failsToPunish : FactStatus) (harmCitizenRights : FactStatus) (harmLegalPersonRights : FactStatus) (harmOtherOrganizationRights : FactStatus) (harmPublicInterest : FactStatus) (harmSocialOrder : FactStatus) (seriousCircumstances : FactStatus) (constitutesCrime : FactStatus) :
    ((article83.expected actShouldBeStoppedAndPunished failsToStop failsToPunish harmCitizenRights harmLegalPersonRights harmOtherOrganizationRights harmPublicInterest harmSocialOrder seriousCircumstances constitutesCrime).firstTrigger = .established ↔
        ((actShouldBeStoppedAndPunished = .established ∧ (failsToStop = .established ∨ failsToPunish = .established)) ∧ ((((harmCitizenRights = .established ∨ harmLegalPersonRights = .established) ∨ harmOtherOrganizationRights = .established) ∨ harmPublicInterest = .established) ∨ harmSocialOrder = .established))) ∧
      ((article83.expected actShouldBeStoppedAndPunished failsToStop failsToPunish harmCitizenRights harmLegalPersonRights harmOtherOrganizationRights harmPublicInterest harmSocialOrder seriousCircumstances constitutesCrime).secondTrigger = .established ↔
        ((((actShouldBeStoppedAndPunished = .established ∧ (failsToStop = .established ∨ failsToPunish = .established)) ∧ ((((harmCitizenRights = .established ∨ harmLegalPersonRights = .established) ∨ harmOtherOrganizationRights = .established) ∨ harmPublicInterest = .established) ∨ harmSocialOrder = .established)) ∧ seriousCircumstances = .established) ∧ constitutesCrime = .established)) := by
  simp [article83, factStatus_or_established_iff, factStatus_and_established_iff]

end CnLaw.Semantics.Administrative.AdministrativePenalty.LiabilityTriggers
