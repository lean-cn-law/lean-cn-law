import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第3条第1、2款、第7条第2、3款、第17、18、19、25、28条 · 会员与组织设立、财产来源与募捐、财产禁止与监督责任

2017年2月24日修订、2017年5月8日施行（版本键 2017-05-08），
全法共30条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Social.S009）。

本专题只核九个条款单元：第3条第1款承认中国红十字会章程并
缴纳会费的可以自愿参加中国红十字会；第3条第2款企业、事业
单位及有关团体通过申请可以成为红十字会的团体会员；第7条
第2款县级以上地方按行政区域建立地方各级红十字会，根据实际
工作需要配备专职工作人员；第7条第3款全国性行业根据需要
可以建立行业红十字会；第17条红十字会财产的主要来源列举；
第18条国家对红十字会兴办的与其宗旨相符的公益事业给予扶持；
第19条红十字会可以依法进行募捐活动，募捐活动应当符合
《中华人民共和国慈善法》的有关规定；第25条任何组织和个人
不得私分、挪用、截留或者侵占红十字会的财产；第28条各级
人民政府有关部门及其工作人员在实施监督管理中滥用职权、
玩忽职守、徇私舞弊的处分与刑事责任触发。既有登记第8、11、
12、13、14、15、16、20、21、22、23、24、26、27条不重证；
第30条施行不在本专题内，施行条款不另写本地日期比较。

第17条在仓库固定镜像中引文止于冒号，列举的五项来源为会员
会费、境内外捐赠款物、动产和不动产收入、人民政府拨款、
其他合法收入；本专题按该五项逐项入参。「主要来源」列举
不编码为穷尽：五项均否定时只否定落入该列举，不推出该财产
不是红十字会财产或者来源不合法。「可以」只核许可条件
成立，不编码为必须参加、必须成为团体会员或者必须建立
行业红十字会。

并列主体、并列行为、并列处置逐项独立入参；合取与析取为
强克莱尼语义，任一析取分支确立时析取即确立，未定只在可能
影响结果时传播、不塌陷为否定、也不污染无关结论。多项结论
依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Social.RedCross.MembershipPropertyLiability
open CnLaw CnLaw.Organization

/-- 2项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerPair where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供并列要件门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列主体与行为门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_model] def article3Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 3, "1"⟩, "承认中国红十字会章程并缴纳会费的，可以自愿参加中国红十字会。"⟩
     methods := [.literal]
     conclusion := "承认中国红十字会章程并缴纳会费时，触发可以自愿参加中国红十字会的许可条件；两项要件缺一不可。"
     scopeNote := "只核第3条第1款可以自愿参加中国红十字会的许可条件；是否承认中国红十字会章程、是否缴纳会费逐项独立入参，「可以」为许可、本结论不编码为必须参加，章程与会费的具体内容不在本结论内。"
     externalFacts := ["是否承认中国红十字会章程", "是否缴纳会费"] },
   fun acknowledgesCharter paysMembershipFee =>
     (acknowledgesCharter.and paysMembershipFee)⟩

theorem article3Para1_established :
    article3Para1.expected .established .established = .established := by
  decide

theorem article3Para1_gates :
    article3Para1.expected .established .undetermined = .undetermined ∧
      article3Para1.expected .undetermined .established = .undetermined ∧
      article3Para1.expected .negated .established = .negated ∧
      article3Para1.expected .established .negated = .negated := by
  decide

theorem article3Para1_characterization
    (acknowledgesCharter paysMembershipFee : FactStatus) :
    article3Para1.expected acknowledgesCharter paysMembershipFee =
        .established ↔
      (acknowledgesCharter = .established ∧
        paysMembershipFee = .established) := by
  simp [article3Para1, factStatus_and_established_iff]

@[legal_model] def article3Para2 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 3, "2"⟩, "企业、事业单位及有关团体通过申请可以成为红十字会的团体会员。"⟩
     methods := [.literal]
     conclusion := "企业、事业单位或者有关团体通过申请时，触发可以成为红十字会团体会员的许可条件；三类主体中任一类确立并通过申请时即确立，其余主体类别未定不污染。"
     scopeNote := "只核第3条第2款可以成为红十字会团体会员的许可条件；主体是否为企业、是否为事业单位、是否为有关团体、是否通过申请逐项独立入参，「可以」为许可、本结论不编码为必须成为团体会员，申请的程序与审查标准不在本结论内。"
     externalFacts := ["主体是否为企业", "主体是否为事业单位",
       "主体是否为有关团体", "是否通过申请"] },
   fun isEnterprise isInstitution isRelatedGroup applied =>
     (((isEnterprise.or isInstitution).or isRelatedGroup).and applied)⟩

theorem article3Para2_established :
    article3Para2.expected .established .negated .negated .established =
        .established ∧
      article3Para2.expected .negated .established .negated .established =
        .established ∧
      article3Para2.expected .negated .negated .established .established =
        .established := by
  decide

theorem article3Para2_gates :
    article3Para2.expected .established .undetermined .undetermined
        .established = .established ∧
      article3Para2.expected .undetermined .undetermined .undetermined
        .established = .undetermined ∧
      article3Para2.expected .established .negated .negated .undetermined =
        .undetermined ∧
      article3Para2.expected .negated .negated .negated .established =
        .negated ∧
      article3Para2.expected .established .established .established
        .negated = .negated := by
  decide

theorem article3Para2_characterization
    (isEnterprise isInstitution isRelatedGroup applied : FactStatus) :
    article3Para2.expected isEnterprise isInstitution isRelatedGroup
        applied = .established ↔
      ((isEnterprise = .established ∨ isInstitution = .established ∨
          isRelatedGroup = .established) ∧ applied = .established) := by
  simp [article3Para2, factStatus_and_established_iff,
    factStatus_or_established_iff, or_assoc]

@[legal_model] def article7Para2 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 7, "2"⟩, "县级以上地方按行政区域建立地方各级红十字会，根据实际工作需要配备专职工作人员。"⟩
     methods := [.literal]
     conclusion := "地方为县级以上地方时，触发按行政区域建立地方各级红十字会的设立条件；并根据实际工作需要时，触发配备专职工作人员的条件，两项互不替代。"
     scopeNote := "只核第7条第2款按行政区域建立地方各级红十字会（第一项结论）与根据实际工作需要配备专职工作人员（第二项结论）的条件覆盖；地方是否为县级以上地方、是否有配备专职工作人员的实际工作需要逐项独立入参，行政区域的具体划分、专职工作人员的人数与配备标准不在本结论内，非县级以上地方不由本结论推出其设立条件。"
     externalFacts := ["地方是否为县级以上地方",
       "是否有配备专职工作人员的实际工作需要"] },
   fun isCountyLevelOrAbove actualWorkNeed =>
     ⟨isCountyLevelOrAbove,
       (isCountyLevelOrAbove.and actualWorkNeed)⟩⟩

theorem article7Para2_established :
    (article7Para2.expected .established .negated).firstTrigger =
        .established ∧
      (article7Para2.expected .established .established).secondTrigger =
        .established := by
  decide

theorem article7Para2_gates :
    (article7Para2.expected .undetermined .established).firstTrigger =
        .undetermined ∧
      (article7Para2.expected .established .undetermined).secondTrigger =
        .undetermined ∧
      (article7Para2.expected .established .negated).secondTrigger =
        .negated ∧
      (article7Para2.expected .negated .established).firstTrigger =
        .negated ∧
      (article7Para2.expected .negated .established).secondTrigger =
        .negated := by
  decide

theorem article7Para2_characterization
    (isCountyLevelOrAbove actualWorkNeed : FactStatus) :
    ((article7Para2.expected isCountyLevelOrAbove
        actualWorkNeed).firstTrigger = .established ↔
        isCountyLevelOrAbove = .established) ∧
      ((article7Para2.expected isCountyLevelOrAbove
          actualWorkNeed).secondTrigger = .established ↔
          (isCountyLevelOrAbove = .established ∧
            actualWorkNeed = .established)) := by
  simp [article7Para2, factStatus_and_established_iff]

@[legal_model] def article7Para3 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 7, "3"⟩, "全国性行业根据需要可以建立行业红十字会。"⟩
     methods := [.literal]
     conclusion := "全国性行业根据需要时，触发可以建立行业红十字会的许可条件；行业为全国性与有需要两项要件缺一不可。"
     scopeNote := "只核第7条第3款可以建立行业红十字会的许可条件；行业是否为全国性行业、是否有建立行业红十字会的需要逐项独立入参，「可以」为许可、本结论不编码为必须建立，需要的认定标准不在本结论内。"
     externalFacts := ["行业是否为全国性行业",
       "是否有建立行业红十字会的需要"] },
   fun isNationalIndustry hasNeed => (isNationalIndustry.and hasNeed)⟩

theorem article7Para3_established :
    article7Para3.expected .established .established = .established := by
  decide

theorem article7Para3_gates :
    article7Para3.expected .established .undetermined = .undetermined ∧
      article7Para3.expected .undetermined .established = .undetermined ∧
      article7Para3.expected .negated .established = .negated ∧
      article7Para3.expected .established .negated = .negated := by
  decide

theorem article7Para3_characterization
    (isNationalIndustry hasNeed : FactStatus) :
    article7Para3.expected isNationalIndustry hasNeed = .established ↔
      (isNationalIndustry = .established ∧ hasNeed = .established) := by
  simp [article7Para3, factStatus_and_established_iff]

@[legal_model] def article17 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 17, "1"⟩, "红十字会财产的主要来源："⟩
     methods := [.literal]
     conclusion := "财产来源为会员会费、境内外捐赠款物、动产和不动产收入、人民政府拨款或者其他合法收入之一时，该来源落入第17条主要来源列举；五项中任一项确立时即确立，其余未定不污染。"
     scopeNote := "只核第17条主要来源列举的覆盖；来源是否为会员会费、是否为境内外捐赠款物、是否为动产和不动产收入、是否为人民政府拨款、是否为其他合法收入逐项独立入参；本条在仓库固定镜像中引文止于冒号、列举五项按镜像列举字段逐项入参，「主要来源」不编码为穷尽，五项均否定时只否定落入该列举、不推出该财产不是红十字会财产或者来源不合法，各来源的数额与管理不在本结论内。"
     externalFacts := ["来源是否为会员会费", "来源是否为境内外捐赠款物",
       "来源是否为动产和不动产收入", "来源是否为人民政府拨款",
       "来源是否为其他合法收入"] },
   fun isMembershipFee isDonation isPropertyIncome
       isGovernmentAppropriation isOtherLawfulIncome =>
     ((((isMembershipFee.or isDonation).or isPropertyIncome).or
       isGovernmentAppropriation).or isOtherLawfulIncome)⟩

theorem article17_established :
    article17.expected .established .negated .negated .negated .negated =
        .established ∧
      article17.expected .negated .negated .negated .established .negated =
        .established ∧
      article17.expected .negated .negated .negated .negated .established =
        .established := by
  decide

theorem article17_gates :
    article17.expected .established .undetermined .undetermined
        .undetermined .undetermined = .established ∧
      article17.expected .undetermined .undetermined .undetermined
        .undetermined .undetermined = .undetermined ∧
      article17.expected .negated .negated .negated .negated .negated =
        .negated := by
  decide

theorem article17_characterization
    (isMembershipFee isDonation isPropertyIncome
      isGovernmentAppropriation isOtherLawfulIncome : FactStatus) :
    article17.expected isMembershipFee isDonation isPropertyIncome
        isGovernmentAppropriation isOtherLawfulIncome = .established ↔
      (isMembershipFee = .established ∨ isDonation = .established ∨
        isPropertyIncome = .established ∨
        isGovernmentAppropriation = .established ∨
        isOtherLawfulIncome = .established) := by
  simp [article17, factStatus_or_established_iff, or_assoc]

@[legal_model] def article18 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 18, "1"⟩, "国家对红十字会兴办的与其宗旨相符的公益事业给予扶持。"⟩
     methods := [.literal]
     conclusion := "公益事业为红十字会兴办且与其宗旨相符时，触发国家给予扶持的条件；两项要件缺一不可。"
     scopeNote := "只核第18条国家给予扶持的条件覆盖；公益事业是否为红十字会兴办、是否与红十字会宗旨相符逐项独立入参，扶持的方式与程度、宗旨相符的认定标准不在本结论内，非红十字会兴办或者宗旨不相符的公益事业不由本结论推出国家不予扶持。"
     externalFacts := ["公益事业是否为红十字会兴办",
       "公益事业是否与红十字会宗旨相符"] },
   fun isRedCrossPublicWelfare consistentWithPurpose =>
     (isRedCrossPublicWelfare.and consistentWithPurpose)⟩

theorem article18_established :
    article18.expected .established .established = .established := by
  decide

theorem article18_gates :
    article18.expected .established .undetermined = .undetermined ∧
      article18.expected .undetermined .established = .undetermined ∧
      article18.expected .negated .established = .negated ∧
      article18.expected .established .negated = .negated := by
  decide

theorem article18_characterization
    (isRedCrossPublicWelfare consistentWithPurpose : FactStatus) :
    article18.expected isRedCrossPublicWelfare consistentWithPurpose =
        .established ↔
      (isRedCrossPublicWelfare = .established ∧
        consistentWithPurpose = .established) := by
  simp [article18, factStatus_and_established_iff]

@[legal_model] def article19 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 19, "1"⟩, "红十字会可以依法进行募捐活动。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_06_009", "2017-05-08", 19, "1"⟩,
        "募捐活动应当符合《中华人民共和国慈善法》的有关规定。"⟩,
       .relatedProvision, "募捐活动的慈善法合规义务。"⟩]
     conclusion := "主体为红十字会时，触发可以依法进行募捐活动的许可条件；其进行募捐活动时，触发募捐活动应当符合《中华人民共和国慈善法》有关规定的义务，两项互不替代。"
     scopeNote := "只核第19条可以依法进行募捐活动（第一项结论）与募捐活动应当符合《中华人民共和国慈善法》有关规定（第二项结论）的条件覆盖；主体是否为红十字会、是否进行募捐活动逐项独立入参，「可以」为许可、本结论不编码为必须募捐，依法与《中华人民共和国慈善法》有关规定的具体内容不在本结论内。"
     externalFacts := ["主体是否为红十字会", "是否进行募捐活动"] },
   fun isRedCrossSociety conductsFundraising =>
     ⟨isRedCrossSociety,
       (isRedCrossSociety.and conductsFundraising)⟩⟩

theorem article19_established :
    (article19.expected .established .negated).firstTrigger =
        .established ∧
      (article19.expected .established .established).secondTrigger =
        .established := by
  decide

theorem article19_gates :
    (article19.expected .undetermined .established).firstTrigger =
        .undetermined ∧
      (article19.expected .established .undetermined).secondTrigger =
        .undetermined ∧
      (article19.expected .established .negated).secondTrigger = .negated ∧
      (article19.expected .negated .established).firstTrigger = .negated ∧
      (article19.expected .negated .established).secondTrigger = .negated := by
  decide

theorem article19_characterization
    (isRedCrossSociety conductsFundraising : FactStatus) :
    ((article19.expected isRedCrossSociety
        conductsFundraising).firstTrigger = .established ↔
        isRedCrossSociety = .established) ∧
      ((article19.expected isRedCrossSociety
          conductsFundraising).secondTrigger = .established ↔
          (isRedCrossSociety = .established ∧
            conductsFundraising = .established)) := by
  simp [article19, factStatus_and_established_iff]

@[legal_model] def article25 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 25, "1"⟩, "任何组织和个人不得私分、挪用、截留或者侵占红十字会的财产。"⟩
     methods := [.literal]
     conclusion := "组织或者个人私分、挪用、截留或者侵占红十字会的财产时，该行为落入第25条禁止范围；四种行为中任一种确立时即确立，其余未定不污染。"
     scopeNote := "只核第25条禁止范围的覆盖；主体是否为组织或者个人、是否私分红十字会的财产、是否挪用红十字会的财产、是否截留红十字会的财产、是否侵占红十字会的财产逐项独立入参，违反本条的责任由第26、27条等另行规定、不在本结论内。"
     externalFacts := ["主体是否为组织或者个人",
       "是否私分红十字会的财产", "是否挪用红十字会的财产",
       "是否截留红十字会的财产", "是否侵占红十字会的财产"] },
   fun isOrganizationOrIndividual privatelyDivides misappropriates
       intercepts encroaches =>
     (isOrganizationOrIndividual.and
       (((privatelyDivides.or misappropriates).or intercepts).or
         encroaches))⟩

theorem article25_established :
    article25.expected .established .established .negated .negated
        .negated = .established ∧
      article25.expected .established .negated .negated .negated
        .established = .established := by
  decide

theorem article25_gates :
    article25.expected .established .established .undetermined
        .undetermined .undetermined = .established ∧
      article25.expected .established .undetermined .undetermined
        .undetermined .undetermined = .undetermined ∧
      article25.expected .established .negated .negated .negated .negated =
        .negated ∧
      article25.expected .undetermined .established .established
        .established .established = .undetermined ∧
      article25.expected .negated .established .established .established
        .established = .negated := by
  decide

theorem article25_characterization
    (isOrganizationOrIndividual privatelyDivides misappropriates
      intercepts encroaches : FactStatus) :
    article25.expected isOrganizationOrIndividual privatelyDivides
        misappropriates intercepts encroaches = .established ↔
      (isOrganizationOrIndividual = .established ∧
        (privatelyDivides = .established ∨
          misappropriates = .established ∨ intercepts = .established ∨
          encroaches = .established)) := by
  simp [article25, factStatus_and_established_iff,
    factStatus_or_established_iff, or_assoc]

@[legal_model] def article28 :
    LegalModel
      (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
        TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_06_009", "2017-05-08", 28, "1"⟩, "各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员依法给予处分；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "各级人民政府有关部门及其工作人员在实施监督管理中滥用职权、玩忽职守或者徇私舞弊时，触发对直接负责的主管人员和其他直接责任人员依法给予处分；三类行为中任一类确立时即确立，其余未定不污染；并构成犯罪时，触发依法追究刑事责任。"
     scopeNote := "只核第28条依法给予处分（第一项结论）与依法追究刑事责任（第二项结论）的触发；主体是否为各级人民政府有关部门及其工作人员、是否在实施监督管理中滥用职权、是否在实施监督管理中玩忽职守、是否在实施监督管理中徇私舞弊、是否构成犯罪逐项独立入参，刑事责任一项按条文句式以本条监督管理违法行为为共同前提，处分的种类与档次、罪名与刑罚不在本结论内。"
     externalFacts := ["主体是否为各级人民政府有关部门及其工作人员",
       "是否在实施监督管理中滥用职权",
       "是否在实施监督管理中玩忽职守",
       "是否在实施监督管理中徇私舞弊", "是否构成犯罪"] },
   fun isGovernmentDepartmentOrStaff abusesPower neglectsDuty
       practicesFavoritism constitutesCrime =>
     let base := (isGovernmentDepartmentOrStaff.and
       ((abusesPower.or neglectsDuty).or practicesFavoritism))
     ⟨base, (base.and constitutesCrime)⟩⟩

theorem article28_established :
    (article28.expected .established .established .negated .negated
        .negated).firstTrigger = .established ∧
      (article28.expected .established .negated .negated .established
        .established).secondTrigger = .established := by
  decide

theorem article28_gates :
    (article28.expected .established .established .undetermined
        .undetermined .undetermined).firstTrigger = .established ∧
      (article28.expected .established .established .undetermined
        .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article28.expected .established .undetermined .undetermined
        .undetermined .established).firstTrigger = .undetermined ∧
      (article28.expected .established .negated .negated .negated
        .established).firstTrigger = .negated ∧
      (article28.expected .negated .established .established .established
        .established).secondTrigger = .negated := by
  decide

theorem article28_characterization
    (isGovernmentDepartmentOrStaff abusesPower neglectsDuty
      practicesFavoritism constitutesCrime : FactStatus) :
    ((article28.expected isGovernmentDepartmentOrStaff abusesPower
        neglectsDuty practicesFavoritism constitutesCrime).firstTrigger =
        .established ↔
        (isGovernmentDepartmentOrStaff = .established ∧
          (abusesPower = .established ∨ neglectsDuty = .established ∨
            practicesFavoritism = .established))) ∧
      ((article28.expected isGovernmentDepartmentOrStaff abusesPower
          neglectsDuty practicesFavoritism constitutesCrime).secondTrigger =
          .established ↔
          ((isGovernmentDepartmentOrStaff = .established ∧
              (abusesPower = .established ∨ neglectsDuty = .established ∨
                practicesFavoritism = .established)) ∧
            constitutesCrime = .established)) := by
  simp [article28, factStatus_and_established_iff,
    factStatus_or_established_iff, or_assoc]

end CnLaw.Semantics.Social.RedCross.MembershipPropertyLiability
