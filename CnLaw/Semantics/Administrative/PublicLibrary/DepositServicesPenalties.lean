import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国公共图书馆法》第26、34、37、42、49、51、52、54条 · 出版物交存、特殊群体服务、活动禁止、服务监督与法律责任触发

2017年11月4日通过、2018年1月1日施行，2018年10月26日修正
（版本键 2018-10-26），全法共55条。原文逐字核对仓库固定镜像的
逐条规范层（CnLawNational.N.Administrative.S067）。

本专题只核八条：第26条出版单位向国家图书馆和所在地省级
公共图书馆交存正式出版物的义务；第34条有条件的地区可以
单独设立少年儿童图书馆的资格，以及政府设立的公共图书馆
为老年人、残疾人等群体提供适合其需要的文献信息、无障碍
设施设备和服务的义务；第37条第2款公共图书馆不得从事
或者允许其他组织、个人在馆内从事危害国家安全、损害社会
公共利益和其他违反法律法规的活动（第1款在镜像引文中仅存
末句「不得向未成年人提供内容不适宜的文献信息」、前句缺失，
本专题不建模第1款）；第42条公共图书馆改善服务条件、提高
服务水平，定期公告服务开展情况，听取读者意见，建立投诉
渠道、完善反馈机制、接受社会监督的义务；第49条公共图书馆
从事或者允许其他组织、个人在馆内从事危害国家安全、损害
社会公共利益活动的责令改正、没收违法所得，情节严重时
可以责令停业整顿、关闭，以及对直接负责的主管人员和其他
直接责任人员依法追究法律责任；第51条出版单位未按照国家
有关规定交存正式出版物时由出版主管部门依照有关出版管理的
法律、行政法规规定给予处罚；第52条文化主管部门或者其他
有关部门及其工作人员在公共图书馆管理工作中滥用职权、
玩忽职守、徇私舞弊时对直接负责的主管人员和其他直接责任
人员依法给予处分；第54条违反本法规定构成违反治安管理
行为时依法给予治安管理处罚、构成犯罪时依法追究刑事责任。
既有登记第15、16、17、20、24、28、29、33、38、43、44、50、
53条不重证；第55条施行不在本专题内，施行条款不另写本地
日期比较。

并列主体、并列行为、并列处置逐项独立入参；析取为强克莱尼
语义，任一分支确立时析取即确立，未定只在可能影响结果时
传播、不塌陷为否定、也不污染无关结论。「可以单独设立」
「可以责令停业整顿、关闭」只核资格或处置条件成立，不编码
为必须设立或必须停业整顿、关闭。多项结论依次对应各模型
结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.PublicLibrary.DepositServicesPenalties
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

/-- 4项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerQuad where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供附加事实门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_model] def article26 :
    LegalModel (FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_067", "2018-10-26", 26, "1"⟩, "出版单位应当按照国家有关规定向国家图书馆和所在地省级公共图书馆交存正式出版物。"⟩
     methods := [.literal]
     conclusion := "主体为出版单位时，触发按照国家有关规定向国家图书馆交存正式出版物的义务，并触发按照国家有关规定向所在地省级公共图书馆交存正式出版物的义务。"
     scopeNote := "只核第26条向国家图书馆交存正式出版物义务（第一项结论）与向所在地省级公共图书馆交存正式出版物义务（第二项结论）的触发；主体是否为出版单位为单一入参，国家有关规定的交存范围、份数与期限不在本结论内，未交存的处罚另由 article51 核对。"
     externalFacts := ["主体是否为出版单位"] },
   fun isPublishingUnit => ⟨isPublishingUnit, isPublishingUnit⟩⟩

theorem article26_established :
    (article26.expected .established).firstTrigger = .established ∧
      (article26.expected .established).secondTrigger = .established := by
  decide

theorem article26_gates :
    (article26.expected .undetermined).firstTrigger = .undetermined ∧
      (article26.expected .undetermined).secondTrigger = .undetermined ∧
      (article26.expected .negated).firstTrigger = .negated ∧
      (article26.expected .negated).secondTrigger = .negated := by
  decide

theorem article26_characterization (isPublishingUnit : FactStatus) :
    ((article26.expected isPublishingUnit).firstTrigger = .established ↔
        isPublishingUnit = .established) ∧
      ((article26.expected isPublishingUnit).secondTrigger = .established ↔
        isPublishingUnit = .established) := by
  simp [article26]

@[legal_model] def article34Children :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_067", "2018-10-26", 34, "1"⟩, "有条件的地区可以单独设立少年儿童图书馆。"⟩
     methods := [.literal]
     conclusion := "地区有条件时，单独设立少年儿童图书馆的资格条件成立。"
     scopeNote := "只核第34条第1款可以单独设立少年儿童图书馆的资格条件；地区是否有条件为单一入参，「可以」为裁量授权、本结论不编码为该地区必须单独设立少年儿童图书馆，条件的具体标准不在本结论内。"
     externalFacts := ["地区是否有条件单独设立少年儿童图书馆"] },
   fun regionHasConditions => regionHasConditions⟩

theorem article34Children_established :
    article34Children.expected .established = .established := by
  decide

theorem article34Children_gates :
    article34Children.expected .undetermined = .undetermined ∧
      article34Children.expected .negated = .negated := by
  decide

theorem article34Children_characterization (regionHasConditions : FactStatus) :
    article34Children.expected regionHasConditions = .established ↔
      regionHasConditions = .established := by
  simp [article34Children]

@[legal_model] def article34 :
    LegalModel (FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_067", "2018-10-26", 34, "2"⟩, "政府设立的公共图书馆应当考虑老年人、残疾人等群体的特点，积极创造条件，提供适合其需要的文献信息、无障碍设施设备和服务等。"⟩
     methods := [.literal]
     conclusion := "主体为政府设立的公共图书馆时，触发考虑老年人、残疾人等群体的特点并积极创造条件、提供适合其需要的文献信息的义务，触发提供适合其需要的无障碍设施设备的义务，并触发提供适合其需要的服务的义务。"
     scopeNote := "只核第34条第2款提供适合老年人、残疾人等群体需要的文献信息义务（第一项结论）、无障碍设施设备义务（第二项结论）与服务义务（第三项结论）的触发；主体是否为政府设立的公共图书馆为单一入参，「等」所涵盖的其他群体与适合需要的具体标准不在本结论内，非政府设立的公共图书馆不在本条义务主体内、不由本结论推出其无此义务。"
     externalFacts := ["主体是否为政府设立的公共图书馆"] },
   fun isGovernmentLibrary =>
     ⟨isGovernmentLibrary, isGovernmentLibrary, isGovernmentLibrary⟩⟩

theorem article34_established :
    (article34.expected .established).firstTrigger = .established ∧
      (article34.expected .established).secondTrigger = .established ∧
      (article34.expected .established).thirdTrigger = .established := by
  decide

theorem article34_gates :
    (article34.expected .undetermined).firstTrigger = .undetermined ∧
      (article34.expected .undetermined).secondTrigger = .undetermined ∧
      (article34.expected .undetermined).thirdTrigger = .undetermined ∧
      (article34.expected .negated).firstTrigger = .negated ∧
      (article34.expected .negated).thirdTrigger = .negated := by
  decide

theorem article34_characterization (isGovernmentLibrary : FactStatus) :
    ((article34.expected isGovernmentLibrary).firstTrigger = .established ↔
        isGovernmentLibrary = .established) ∧
      ((article34.expected isGovernmentLibrary).secondTrigger = .established ↔
        isGovernmentLibrary = .established) ∧
      ((article34.expected isGovernmentLibrary).thirdTrigger = .established ↔
        isGovernmentLibrary = .established) := by
  simp [article34]

@[legal_model] def article37 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_067", "2018-10-26", 37, "2"⟩, "公共图书馆不得从事或者允许其他组织、个人在馆内从事危害国家安全、损害社会公共利益和其他违反法律法规的活动。"⟩
     methods := [.literal]
     conclusion := "公共图书馆从事危害国家安全、损害社会公共利益和其他违反法律法规的活动时，该从事行为落入第37条第2款禁止范围；公共图书馆允许其他组织、个人在馆内从事该类活动时，该允许行为落入同一禁止范围，两分支互不依赖。"
     scopeNote := "只核第37条第2款禁止范围对从事分支（第一项结论）与允许分支（第二项结论）的覆盖；主体是否为公共图书馆、是否从事危害国家安全、损害社会公共利益和其他违反法律法规的活动、是否允许其他组织、个人在馆内从事该类活动逐项独立入参，第1款在仓库固定镜像引文中仅存末句、前句缺失，故第1款不在本专题内，违反本款中危害国家安全、损害社会公共利益活动的处罚另由 article49 核对、其他违反法律法规活动的处罚不在本结论内。"
     externalFacts := ["主体是否为公共图书馆",
       "是否从事危害国家安全、损害社会公共利益和其他违反法律法规的活动",
       "是否允许其他组织、个人在馆内从事危害国家安全、损害社会公共利益和其他违反法律法规的活动"] },
   fun isPublicLibrary engagesInProhibitedActivity allowsProhibitedActivity =>
     ⟨(isPublicLibrary.and engagesInProhibitedActivity),
       (isPublicLibrary.and allowsProhibitedActivity)⟩⟩

theorem article37_established :
    (article37.expected .established .established .negated).firstTrigger =
        .established ∧
      (article37.expected .established .negated .established).secondTrigger =
        .established := by
  decide

theorem article37_gates :
    (article37.expected .established .established .undetermined).firstTrigger =
        .established ∧
      (article37.expected .established .established .undetermined).secondTrigger =
        .undetermined ∧
      (article37.expected .established .undetermined .established).firstTrigger =
        .undetermined ∧
      (article37.expected .established .undetermined .established).secondTrigger =
        .established ∧
      (article37.expected .negated .established .established).firstTrigger =
        .negated ∧
      (article37.expected .negated .established .established).secondTrigger =
        .negated := by
  decide

theorem article37_characterization
    (isPublicLibrary engagesInProhibitedActivity
      allowsProhibitedActivity : FactStatus) :
    ((article37.expected isPublicLibrary engagesInProhibitedActivity
        allowsProhibitedActivity).firstTrigger = .established ↔
        (isPublicLibrary = .established ∧
          engagesInProhibitedActivity = .established)) ∧
      ((article37.expected isPublicLibrary engagesInProhibitedActivity
          allowsProhibitedActivity).secondTrigger = .established ↔
        (isPublicLibrary = .established ∧
          allowsProhibitedActivity = .established)) := by
  simp [article37, factStatus_and_established_iff]

@[legal_model] def article42 :
    LegalModel (FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_04_067", "2018-10-26", 42, "1"⟩, "公共图书馆应当改善服务条件、提高服务水平，定期公告服务开展情况，听取读者意见，建立投诉渠道，完善反馈机制，接受社会监督。"⟩
     methods := [.literal]
     conclusion := "主体为公共图书馆时，触发改善服务条件、提高服务水平的义务，触发定期公告服务开展情况的义务，触发听取读者意见的义务，并触发建立投诉渠道、完善反馈机制、接受社会监督的义务。"
     scopeNote := "只核第42条改善服务条件、提高服务水平义务（第一项结论）、定期公告服务开展情况义务（第二项结论）、听取读者意见义务（第三项结论）与建立投诉渠道、完善反馈机制、接受社会监督义务（第四项结论）的触发；主体是否为公共图书馆为单一入参，公告的周期与方式、投诉渠道与反馈机制的具体形式不在本结论内。"
     externalFacts := ["主体是否为公共图书馆"] },
   fun isPublicLibrary =>
     ⟨isPublicLibrary, isPublicLibrary, isPublicLibrary, isPublicLibrary⟩⟩

theorem article42_established :
    (article42.expected .established).firstTrigger = .established ∧
      (article42.expected .established).secondTrigger = .established ∧
      (article42.expected .established).thirdTrigger = .established ∧
      (article42.expected .established).fourthTrigger = .established := by
  decide

theorem article42_gates :
    (article42.expected .undetermined).firstTrigger = .undetermined ∧
      (article42.expected .undetermined).secondTrigger = .undetermined ∧
      (article42.expected .undetermined).thirdTrigger = .undetermined ∧
      (article42.expected .undetermined).fourthTrigger = .undetermined ∧
      (article42.expected .negated).firstTrigger = .negated ∧
      (article42.expected .negated).fourthTrigger = .negated := by
  decide

theorem article42_characterization (isPublicLibrary : FactStatus) :
    ((article42.expected isPublicLibrary).firstTrigger = .established ↔
        isPublicLibrary = .established) ∧
      ((article42.expected isPublicLibrary).secondTrigger = .established ↔
        isPublicLibrary = .established) ∧
      ((article42.expected isPublicLibrary).thirdTrigger = .established ↔
        isPublicLibrary = .established) ∧
      ((article42.expected isPublicLibrary).fourthTrigger = .established ↔
        isPublicLibrary = .established) := by
  simp [article42]

@[legal_model] def article49 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerQuad) :=
  ⟨{ source := ⟨⟨.registered "cn_04_067", "2018-10-26", 49, "1"⟩, "公共图书馆从事或者允许其他组织、个人在馆内从事危害国家安全、损害社会公共利益活动的，由文化主管部门责令改正，没收违法所得；情节严重的，可以责令停业整顿、关闭；对直接负责的主管人员和其他直接责任人员依法追究法律责任。"⟩
     methods := [.literal]
     conclusion := "公共图书馆从事或者允许其他组织、个人在馆内从事危害国家安全、损害社会公共利益活动时，触发由文化主管部门责令改正，并触发没收违法所得；情节严重时，另触发可以责令停业整顿、关闭的处置条件；并触发对直接负责的主管人员和其他直接责任人员依法追究法律责任。任一行为分支确立时前两项与第四项即确立，另一分支未定不污染。"
     scopeNote := "只核第49条责令改正（第一项结论）、没收违法所得（第二项结论）、情节严重时可以责令停业整顿、关闭（第三项结论）与对直接负责的主管人员和其他直接责任人员依法追究法律责任（第四项结论）的触发；主体是否为公共图书馆、是否从事危害国家安全、损害社会公共利益活动、是否允许其他组织、个人在馆内从事该类活动、是否情节严重逐项独立入参，「可以」为裁量处置、本结论不编码为必须停业整顿或关闭，违法所得的数额与没收范围、法律责任的种类不在本结论内，本条不含第37条第2款「其他违反法律法规的活动」、该类活动的处罚不在本结论内。"
     externalFacts := ["主体是否为公共图书馆",
       "是否从事危害国家安全、损害社会公共利益活动",
       "是否允许其他组织、个人在馆内从事危害国家安全、损害社会公共利益活动",
       "是否情节严重"] },
   fun isPublicLibrary engagesInHarmfulActivity allowsHarmfulActivity
       seriousCircumstances =>
     let base := (isPublicLibrary.and
       (engagesInHarmfulActivity.or allowsHarmfulActivity))
     ⟨base, base, (base.and seriousCircumstances), base⟩⟩

theorem article49_established :
    (article49.expected .established .established .negated
        .established).firstTrigger = .established ∧
      (article49.expected .established .negated .established
        .established).secondTrigger = .established ∧
      (article49.expected .established .established .negated
        .established).thirdTrigger = .established ∧
      (article49.expected .established .negated .established
        .negated).fourthTrigger = .established := by
  decide

theorem article49_gates :
    (article49.expected .established .established .undetermined
        .undetermined).firstTrigger = .established ∧
      (article49.expected .established .established .undetermined
        .undetermined).secondTrigger = .established ∧
      (article49.expected .established .established .undetermined
        .undetermined).thirdTrigger = .undetermined ∧
      (article49.expected .established .established .undetermined
        .undetermined).fourthTrigger = .established ∧
      (article49.expected .established .undetermined .undetermined
        .established).firstTrigger = .undetermined ∧
      (article49.expected .established .negated .negated
        .established).firstTrigger = .negated ∧
      (article49.expected .established .negated .negated
        .established).thirdTrigger = .negated ∧
      (article49.expected .negated .established .established
        .established).fourthTrigger = .negated := by
  decide

theorem article49_characterization
    (isPublicLibrary engagesInHarmfulActivity allowsHarmfulActivity
      seriousCircumstances : FactStatus) :
    ((article49.expected isPublicLibrary engagesInHarmfulActivity
        allowsHarmfulActivity seriousCircumstances).firstTrigger =
        .established ↔
        (isPublicLibrary = .established ∧
          (engagesInHarmfulActivity = .established ∨
            allowsHarmfulActivity = .established))) ∧
      ((article49.expected isPublicLibrary engagesInHarmfulActivity
          allowsHarmfulActivity seriousCircumstances).secondTrigger =
          .established ↔
          (isPublicLibrary = .established ∧
            (engagesInHarmfulActivity = .established ∨
              allowsHarmfulActivity = .established))) ∧
      ((article49.expected isPublicLibrary engagesInHarmfulActivity
          allowsHarmfulActivity seriousCircumstances).thirdTrigger =
          .established ↔
          (isPublicLibrary = .established ∧
            (engagesInHarmfulActivity = .established ∨
              allowsHarmfulActivity = .established) ∧
            seriousCircumstances = .established)) ∧
      ((article49.expected isPublicLibrary engagesInHarmfulActivity
          allowsHarmfulActivity seriousCircumstances).fourthTrigger =
          .established ↔
          (isPublicLibrary = .established ∧
            (engagesInHarmfulActivity = .established ∨
              allowsHarmfulActivity = .established))) := by
  simp [article49, factStatus_and_established_iff,
    factStatus_or_established_iff, and_assoc]

@[legal_model] def article51 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_067", "2018-10-26", 51, "1"⟩, "出版单位未按照国家有关规定交存正式出版物的，由出版主管部门依照有关出版管理的法律、行政法规规定给予处罚。"⟩
     methods := [.literal]
     conclusion := "出版单位未按照国家有关规定交存正式出版物时，触发由出版主管部门依照有关出版管理的法律、行政法规规定给予处罚。"
     scopeNote := "只核第51条处罚的触发；主体是否为出版单位、是否未按照国家有关规定交存正式出版物逐项独立入参，处罚的种类与幅度由有关出版管理的法律、行政法规规定、本结论不编码具体处罚，交存义务本身另由 article26 核对。"
     externalFacts := ["主体是否为出版单位",
       "是否未按照国家有关规定交存正式出版物"] },
   fun isPublishingUnit failedToDeposit =>
     (isPublishingUnit.and failedToDeposit)⟩

theorem article51_established :
    article51.expected .established .established = .established := by
  decide

theorem article51_gates :
    article51.expected .established .undetermined = .undetermined ∧
      article51.expected .undetermined .established = .undetermined ∧
      article51.expected .established .negated = .negated ∧
      article51.expected .negated .established = .negated := by
  decide

theorem article51_characterization
    (isPublishingUnit failedToDeposit : FactStatus) :
    article51.expected isPublishingUnit failedToDeposit = .established ↔
      (isPublishingUnit = .established ∧
        failedToDeposit = .established) := by
  simp [article51, factStatus_and_established_iff]

@[legal_model] def article52 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_067", "2018-10-26", 52, "1"⟩, "文化主管部门或者其他有关部门及其工作人员在公共图书馆管理工作中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分。"⟩
     methods := [.literal]
     conclusion := "文化主管部门或者其他有关部门及其工作人员在公共图书馆管理工作中滥用职权、玩忽职守或者徇私舞弊时，触发对直接负责的主管人员和其他直接责任人员依法给予处分；三种行为任一确立时即确立，其余行为未定不污染。"
     scopeNote := "只核第52条依法给予处分的触发；主体是否为文化主管部门或者其他有关部门及其工作人员、是否在公共图书馆管理工作中、是否滥用职权、是否玩忽职守、是否徇私舞弊逐项独立入参，处分的种类与档次不在本结论内。"
     externalFacts := ["主体是否为文化主管部门或者其他有关部门及其工作人员",
       "是否在公共图书馆管理工作中", "是否滥用职权", "是否玩忽职守",
       "是否徇私舞弊"] },
   fun isCompetentDepartmentOrStaff inLibraryManagementWork abuseOfPower
       neglectOfDuty favoritism =>
     ((isCompetentDepartmentOrStaff.and inLibraryManagementWork).and
       ((abuseOfPower.or neglectOfDuty).or favoritism))⟩

theorem article52_established :
    article52.expected .established .established .established .negated
        .negated = .established ∧
      article52.expected .established .established .negated .established
        .negated = .established ∧
      article52.expected .established .established .negated .negated
        .established = .established := by
  decide

theorem article52_gates :
    article52.expected .established .established .established .undetermined
        .undetermined = .established ∧
      article52.expected .established .established .undetermined .undetermined
        .undetermined = .undetermined ∧
      article52.expected .established .established .negated .negated
        .negated = .negated ∧
      article52.expected .established .negated .established .established
        .established = .negated ∧
      article52.expected .negated .established .established .established
        .established = .negated := by
  decide

theorem article52_characterization
    (isCompetentDepartmentOrStaff inLibraryManagementWork abuseOfPower
      neglectOfDuty favoritism : FactStatus) :
    article52.expected isCompetentDepartmentOrStaff inLibraryManagementWork
        abuseOfPower neglectOfDuty favoritism = .established ↔
      (isCompetentDepartmentOrStaff = .established ∧
        inLibraryManagementWork = .established ∧
        (abuseOfPower = .established ∨ neglectOfDuty = .established ∨
          favoritism = .established)) := by
  simp [article52, factStatus_and_established_iff,
    factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article54 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_067", "2018-10-26", 54, "1"⟩, "违反本法规定，构成违反治安管理行为的，依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定并构成违反治安管理行为时，触发依法给予治安管理处罚；违反本法规定并构成犯罪时，触发依法追究刑事责任，两项互不依赖。"
     scopeNote := "只核第54条治安管理处罚（第一项结论）与刑事责任（第二项结论）的触发；是否违反本法规定、是否构成违反治安管理行为、是否构成犯罪逐项独立入参，治安管理处罚的种类与幅度、罪名与刑罚不在本结论内。"
     externalFacts := ["是否违反本法规定", "是否构成违反治安管理行为",
       "是否构成犯罪"] },
   fun violatesThisLaw constitutesPublicSecurityViolation constitutesCrime =>
     ⟨(violatesThisLaw.and constitutesPublicSecurityViolation),
       (violatesThisLaw.and constitutesCrime)⟩⟩

theorem article54_established :
    (article54.expected .established .established .negated).firstTrigger =
        .established ∧
      (article54.expected .established .negated .established).secondTrigger =
        .established := by
  decide

theorem article54_gates :
    (article54.expected .established .established .undetermined).firstTrigger =
        .established ∧
      (article54.expected .established .established .undetermined).secondTrigger =
        .undetermined ∧
      (article54.expected .established .undetermined .established).firstTrigger =
        .undetermined ∧
      (article54.expected .established .undetermined .established).secondTrigger =
        .established ∧
      (article54.expected .negated .established .established).firstTrigger =
        .negated ∧
      (article54.expected .negated .established .established).secondTrigger =
        .negated := by
  decide

theorem article54_characterization
    (violatesThisLaw constitutesPublicSecurityViolation
      constitutesCrime : FactStatus) :
    ((article54.expected violatesThisLaw
        constitutesPublicSecurityViolation constitutesCrime).firstTrigger =
        .established ↔
        (violatesThisLaw = .established ∧
          constitutesPublicSecurityViolation = .established)) ∧
      ((article54.expected violatesThisLaw
          constitutesPublicSecurityViolation constitutesCrime).secondTrigger =
          .established ↔
          (violatesThisLaw = .established ∧
            constitutesCrime = .established)) := by
  simp [article54, factStatus_and_established_iff]

end CnLaw.Semantics.Administrative.PublicLibrary.DepositServicesPenalties
