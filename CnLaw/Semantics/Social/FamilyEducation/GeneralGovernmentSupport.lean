import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国家庭教育促进法》第4、6、7、8、9、10、11、12、13条 · 总则职责与国家支持触发

2021年10月23日通过，2022年1月1日起施行文本（版本键
2022-01-01），全法共55条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Social.S028）。
主干既有登记第19至21、29、31、34、36、42、43、
48至52条不触碰，在审专题第22至28、30、32、33、
35、37、39、40、41、44、45、46、47、53、54条不
重复；本专题接续其未覆盖的第4、6、7、8、9、10、
11、12、13条。第1条立法目的、第2条定义、第3条
根本任务、第5条要求列举、第14至18条家庭实施
不在本专题范围内，其中第5条镜像只载列举引言、
各项未逐项建模，不以引言冒充全条。第38条镜像
引文含损坏字符，不引用、不建模。第55条施行条款
按仓库统一效力事件机制处理，本专题不另写本地
日期比较，待共享效力事件登记覆盖 cn_06_028 后
绑定，故不在本专题范围内。

本专题只核上述九条：第4条实施主体、国家和社会
支持与国家工作人员家风；第6条人民政府及有关
部门职责；第7条规划、公共服务与经费；第8条
人民法院、人民检察院联动；第9条群团组织与基层
自治组织社会支持；第10条鼓励支持公益性服务；
第11条研究、课程、学科与人才培训；第12条捐赠
志愿服务税收优惠与表彰奖励；第13条全国家庭
教育宣传周。每项以主体类别为独立入参门控
（第10至12条以国家鼓励、支持为门控，第13条以
国际家庭日所在周为门控），并列主体、行为与处置
逐项独立入参；合取与析取为强克莱尼语义，任一
析取分支确立时析取即确立，未定只在可能影响
结果时传播、不塌陷为否定、也不污染无关结论。
或者关系不建模为同时必然发生，等字列举不穷尽。
第4条第2款、第6条第2款、第8条的双主体合取
只是两主体职责的整体记录，单方负担的职责不以
另一方已履行为前提，合取否定或者未定不能反推
单方无职责或者已免责。第13条只核国际家庭日、
其所在周与全国家庭教育宣传周三个标签是否同时
被确认的一致性记录，不以是否5月15日当天判定
宣传周，所在周其他日仍属宣传周的认定为外部
事实。各款 characterization 为完整四元组等式，
gates 为整向量混合对照。结论字段依次为第一至第四项职责或者触发状态；
否定只表示本条该项未触发，不表示其他条文无
相应职责，见各模型范围说明。
-/

namespace CnLaw.Semantics.Social.FamilyEducation.GeneralGovernmentSupport
open CnLaw CnLaw.Organization

/-- 总则职责与国家支持触发结论：第一至第四项职责或者触发状态。 -/
@[legal_model] structure FamilyEducationGeneralOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article4Paragraph1 :
    LegalModel (FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 4, "1"⟩, "未成年人的父母或者其他监护人负责实施家庭教育。"⟩
     methods := [.literal]
     conclusion := "未成年人的父母或者其他监护人负责实施家庭教育。"
     scopeNote := "只核第4条第1款：第一项为主体与负责实施家庭教育的合取，第二项为主体地位，第三项为负责实施家庭教育，第四项为主体或者负责实施家庭教育任一的析取；主体认定为外部事实，否定只表示本款该项未触发。"
     externalFacts := ["主体是否为未成年人的父母或者其他监护人", "是否负责实施家庭教育"] },
   fun subject implement => ⟨(subject.and implement), subject, implement, (subject.or implement)⟩⟩


theorem article4Paragraph1_established :
    article4Paragraph1.expected .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article4Paragraph1.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article4Paragraph1.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article4Paragraph1_gates :
    article4Paragraph1.expected .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article4Paragraph1.expected .undetermined .established = ⟨.undetermined, .undetermined, .established, .established⟩ ∧
    article4Paragraph1.expected .established .negated = ⟨.negated, .established, .negated, .established⟩ ∧
    article4Paragraph1.expected .established .undetermined = ⟨.undetermined, .established, .undetermined, .established⟩ := by
  decide

theorem article4Paragraph1_characterization (subject : FactStatus) (implement : FactStatus) :
    article4Paragraph1.expected subject implement = ⟨(subject.and implement), subject, implement, (subject.or implement)⟩ :=
  rfl


@[legal_model] def article4Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 4, "2"⟩, "国家和社会为家庭教育提供指导、支持和服务。"⟩
     methods := [.literal]
     conclusion := "国家和社会为家庭教育提供指导、支持和服务。"
     scopeNote := "只核第4条第2款：第一项为国家、社会与提供指导、支持、服务的合取，第二项为国家、社会与提供指导的合取，第三项为国家、社会与提供指导、支持或者服务任一的合取，第四项为国家、社会与提供服务的合取；国家与社会并列独立入参，双主体合取只是整体记录，单方职责不以另一方已履行为前提，合取否定或者未定不能反推单方无职责或者已免责。"
     externalFacts := ["主体是否为国家", "主体是否为社会", "是否为家庭教育提供指导", "是否为家庭教育提供支持", "是否为家庭教育提供服务"] },
   fun state society guidance support service => ⟨((((state.and society).and guidance).and support).and service), ((state.and society).and guidance), ((state.and society).and ((guidance.or support).or service)), ((state.and society).and service)⟩⟩


theorem article4Paragraph2_established :
    article4Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article4Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article4Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article4Paragraph2_gates :
    article4Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article4Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article4Paragraph2.expected .established .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article4Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article4Paragraph2.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article4Paragraph2.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article4Paragraph2.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article4Paragraph2.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article4Paragraph2_characterization (state : FactStatus) (society : FactStatus) (guidance : FactStatus) (support : FactStatus) (service : FactStatus) :
    article4Paragraph2.expected state society guidance support service = ⟨((((state.and society).and guidance).and support).and service), ((state.and society).and guidance), ((state.and society).and ((guidance.or support).or service)), ((state.and society).and service)⟩ :=
  rfl


@[legal_model] def article4Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 4, "3"⟩, "国家工作人员应当带头树立良好家风，履行家庭教育责任。"⟩
     methods := [.literal]
     conclusion := "国家工作人员应当带头树立良好家风，履行家庭教育责任。"
     scopeNote := "只核第4条第3款：第一项为主体、带头树立良好家风与履行家庭教育责任的合取，第二项为主体与带头树立良好家风的合取，第三项为主体与带头树立良好家风或者履行家庭教育责任任一的合取，第四项为主体与履行家庭教育责任的合取；良好家风的认定为外部事实。"
     externalFacts := ["主体是否为国家工作人员", "是否带头树立良好家风", "是否履行家庭教育责任"] },
   fun subject familyTradition responsibility => ⟨((subject.and familyTradition).and responsibility), (subject.and familyTradition), (subject.and (familyTradition.or responsibility)), (subject.and responsibility)⟩⟩


theorem article4Paragraph3_established :
    article4Paragraph3.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article4Paragraph3.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article4Paragraph3.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article4Paragraph3_gates :
    article4Paragraph3.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article4Paragraph3.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article4Paragraph3.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article4Paragraph3.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article4Paragraph3.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article4Paragraph3.expected .established .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article4Paragraph3.expected .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article4Paragraph3_characterization (subject : FactStatus) (familyTradition : FactStatus) (responsibility : FactStatus) :
    article4Paragraph3.expected subject familyTradition responsibility = ⟨((subject.and familyTradition).and responsibility), (subject.and familyTradition), (subject.and (familyTradition.or responsibility)), (subject.and responsibility)⟩ :=
  rfl


@[legal_model] def article6Paragraph1Governments :
    LegalModel (FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 6, "1"⟩, "各级人民政府指导家庭教育工作，建立健全家庭学校社会协同育人机制。"⟩
     methods := [.literal]
     conclusion := "各级人民政府指导家庭教育工作，建立健全家庭学校社会协同育人机制。"
     scopeNote := "只核第6条第1款第一句：第一项为主体、指导家庭教育工作与建立健全家庭学校社会协同育人机制的合取，第二项为主体与指导家庭教育工作的合取，第三项为主体与指导工作或者建立健全机制任一的合取，第四项为主体与建立健全机制的合取；与同款第二句主体并列独立、另设模型。"
     externalFacts := ["主体是否为各级人民政府", "是否指导家庭教育工作", "是否建立健全家庭学校社会协同育人机制"] },
   fun governments guideWork mechanism => ⟨((governments.and guideWork).and mechanism), (governments.and guideWork), (governments.and (guideWork.or mechanism)), (governments.and mechanism)⟩⟩

theorem article6Paragraph1Governments_established :
    article6Paragraph1Governments.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article6Paragraph1Governments.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6Paragraph1Governments.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6Paragraph1Governments_gates :
    article6Paragraph1Governments.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6Paragraph1Governments.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6Paragraph1Governments.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article6Paragraph1Governments.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article6Paragraph1Governments.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article6Paragraph1Governments.expected .established .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6Paragraph1Governments.expected .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6Paragraph1Governments_characterization (governments : FactStatus) (guideWork : FactStatus) (mechanism : FactStatus) :
    article6Paragraph1Governments.expected governments guideWork mechanism = ⟨((governments.and guideWork).and mechanism), (governments.and guideWork), (governments.and (guideWork.or mechanism)), (governments.and mechanism)⟩ :=
  rfl

@[legal_model] def article6Paragraph1WomenChildrenBody :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 6, "1"⟩, "县级以上人民政府负责妇女儿童工作的机构，组织、协调、指导、督促有关部门做好家庭教育工作。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府负责妇女儿童工作的机构，组织、协调、指导、督促有关部门做好家庭教育工作。"
     scopeNote := "只核第6条第1款第二句：第一项为主体与组织、协调、指导、督促有关部门做好家庭教育工作的合取，第二项为主体与组织的合取，第三项为主体、组织与协调、指导或者督促任一的合取，第四项为主体与督促的合取；与同款第一句主体并列独立、另设模型。"
     externalFacts := ["主体是否为县级以上人民政府负责妇女儿童工作的机构", "是否组织有关部门做好家庭教育工作", "是否协调有关部门做好家庭教育工作", "是否指导有关部门做好家庭教育工作", "是否督促有关部门做好家庭教育工作"] },
   fun womenChildrenBody organize coordinate guideDepartments supervise => ⟨((((womenChildrenBody.and organize).and coordinate).and guideDepartments).and supervise), (womenChildrenBody.and organize), ((womenChildrenBody.and organize).and ((coordinate.or guideDepartments).or supervise)), (womenChildrenBody.and supervise)⟩⟩

theorem article6Paragraph1WomenChildrenBody_established :
    article6Paragraph1WomenChildrenBody.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article6Paragraph1WomenChildrenBody.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6Paragraph1WomenChildrenBody.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6Paragraph1WomenChildrenBody_gates :
    article6Paragraph1WomenChildrenBody.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6Paragraph1WomenChildrenBody.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6Paragraph1WomenChildrenBody.expected .established .negated .established .established .established = ⟨.negated, .negated, .negated, .established⟩ ∧
    article6Paragraph1WomenChildrenBody.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article6Paragraph1WomenChildrenBody.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article6Paragraph1WomenChildrenBody.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article6Paragraph1WomenChildrenBody.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6Paragraph1WomenChildrenBody.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6Paragraph1WomenChildrenBody_characterization (womenChildrenBody : FactStatus) (organize : FactStatus) (coordinate : FactStatus) (guideDepartments : FactStatus) (supervise : FactStatus) :
    article6Paragraph1WomenChildrenBody.expected womenChildrenBody organize coordinate guideDepartments supervise = ⟨((((womenChildrenBody.and organize).and coordinate).and guideDepartments).and supervise), (womenChildrenBody.and organize), ((womenChildrenBody.and organize).and ((coordinate.or guideDepartments).or supervise)), (womenChildrenBody.and supervise)⟩ :=
  rfl

@[legal_model] def article6Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 6, "2"⟩, "教育行政部门、妇女联合会统筹协调社会资源，协同推进覆盖城乡的家庭教育指导服务体系建设，并按照职责分工承担家庭教育工作的日常事务。"⟩
     methods := [.literal]
     conclusion := "教育行政部门、妇女联合会统筹协调社会资源，协同推进覆盖城乡的家庭教育指导服务体系建设，并按照职责分工承担家庭教育工作的日常事务。"
     scopeNote := "只核第6条第2款：第一项为教育行政部门、妇女联合会与统筹协调社会资源、协同推进覆盖城乡的家庭教育指导服务体系建设、按照职责分工承担日常事务的合取，第二项为两主体与统筹协调社会资源的合取，第三项为两主体与三项职责任一的合取，第四项为两主体与承担日常事务的合取；两主体并列独立入参，双主体合取只是整体记录，单方职责不以另一方已履行为前提，合取否定或者未定不能反推单方无职责或者已免责，职责分工为外部事实。"
     externalFacts := ["主体是否为教育行政部门", "主体是否为妇女联合会", "是否统筹协调社会资源", "是否协同推进覆盖城乡的家庭教育指导服务体系建设", "是否按照职责分工承担家庭教育工作的日常事务"] },
   fun educationDepartment womensFederation coordinateResources serviceSystem dailyAffairs => ⟨((((educationDepartment.and womensFederation).and coordinateResources).and serviceSystem).and dailyAffairs), ((educationDepartment.and womensFederation).and coordinateResources), ((educationDepartment.and womensFederation).and ((coordinateResources.or serviceSystem).or dailyAffairs)), ((educationDepartment.and womensFederation).and dailyAffairs)⟩⟩


theorem article6Paragraph2_established :
    article6Paragraph2.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article6Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6Paragraph2.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6Paragraph2_gates :
    article6Paragraph2.expected .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6Paragraph2.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6Paragraph2.expected .established .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6Paragraph2.expected .established .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article6Paragraph2.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article6Paragraph2.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article6Paragraph2.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6Paragraph2.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6Paragraph2_characterization (educationDepartment : FactStatus) (womensFederation : FactStatus) (coordinateResources : FactStatus) (serviceSystem : FactStatus) (dailyAffairs : FactStatus) :
    article6Paragraph2.expected educationDepartment womensFederation coordinateResources serviceSystem dailyAffairs = ⟨((((educationDepartment.and womensFederation).and coordinateResources).and serviceSystem).and dailyAffairs), ((educationDepartment.and womensFederation).and coordinateResources), ((educationDepartment.and womensFederation).and ((coordinateResources.or serviceSystem).or dailyAffairs)), ((educationDepartment.and womensFederation).and dailyAffairs)⟩ :=
  rfl


@[legal_model] def article6Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 6, "3"⟩, "县级以上精神文明建设部门和县级以上人民政府公安、民政、司法行政、人力资源和社会保障、文化和旅游、卫生健康、市场监督管理、广播电视、体育、新闻出版、网信等有关部门在各自的职责范围内做好家庭教育工作。"⟩
     methods := [.literal]
     conclusion := "县级以上精神文明建设部门和县级以上人民政府公安、民政、司法行政、人力资源和社会保障、文化和旅游、卫生健康、市场监督管理、广播电视、体育、新闻出版、网信等有关部门在各自的职责范围内做好家庭教育工作。"
     scopeNote := "只核第6条第3款：第一项为主体、在各自的职责范围内与做好家庭教育工作的合取，第二项为主体与在各自职责范围内的合取，第三项为主体与在职责范围内或者做好家庭教育工作任一的合取，第四项为主体与做好家庭教育工作的合取；等有关部门不穷尽，各自职责范围为外部事实。"
     externalFacts := ["主体是否为县级以上精神文明建设部门或者县级以上人民政府公安、民政、司法行政、人力资源和社会保障、文化和旅游、卫生健康、市场监督管理、广播电视、体育、新闻出版、网信等有关部门", "是否在各自的职责范围内", "是否做好家庭教育工作"] },
   fun subject withinDuties doWork => ⟨((subject.and withinDuties).and doWork), (subject.and withinDuties), (subject.and (withinDuties.or doWork)), (subject.and doWork)⟩⟩


theorem article6Paragraph3_established :
    article6Paragraph3.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article6Paragraph3.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6Paragraph3.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6Paragraph3_gates :
    article6Paragraph3.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6Paragraph3.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article6Paragraph3.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article6Paragraph3.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article6Paragraph3.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article6Paragraph3.expected .established .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article6Paragraph3.expected .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article6Paragraph3_characterization (subject : FactStatus) (withinDuties : FactStatus) (doWork : FactStatus) :
    article6Paragraph3.expected subject withinDuties doWork = ⟨((subject.and withinDuties).and doWork), (subject.and withinDuties), (subject.and (withinDuties.or doWork)), (subject.and doWork)⟩ :=
  rfl


@[legal_model] def article7 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 7, "1"⟩, "县级以上人民政府应当制定家庭教育工作专项规划，将家庭教育指导服务纳入城乡公共服务体系和政府购买服务目录，将相关经费列入财政预算，鼓励和支持以政府购买服务的方式提供家庭教育指导。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府应当制定家庭教育工作专项规划，将家庭教育指导服务纳入城乡公共服务体系和政府购买服务目录，将相关经费列入财政预算，鼓励和支持以政府购买服务的方式提供家庭教育指导。"
     scopeNote := "只核第7条：第一项为主体、制定专项规划、纳入城乡公共服务体系、纳入政府购买服务目录、相关经费列入财政预算、鼓励和支持以政府购买服务方式提供指导的合取，第二项为主体与制定专项规划的合取，第三项为主体与纳入公共服务体系、纳入购买服务目录或者经费列入预算任一的合取，第四项为主体与鼓励和支持政府购买服务的合取；鼓励与支持并列独立入参。"
     externalFacts := ["主体是否为县级以上人民政府", "是否制定家庭教育工作专项规划", "是否将家庭教育指导服务纳入城乡公共服务体系", "是否将家庭教育指导服务纳入政府购买服务目录", "是否将相关经费列入财政预算", "是否鼓励以政府购买服务的方式提供家庭教育指导", "是否支持以政府购买服务的方式提供家庭教育指导"] },
   fun subject plan publicServiceSystem purchaseCatalogue budget encouragePurchase supportPurchase => ⟨((((((subject.and plan).and publicServiceSystem).and purchaseCatalogue).and budget).and encouragePurchase).and supportPurchase), (subject.and plan), (subject.and ((publicServiceSystem.or purchaseCatalogue).or budget)), (subject.and (encouragePurchase.and supportPurchase))⟩⟩


theorem article7_established :
    article7.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article7.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article7.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article7_gates :
    article7.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article7.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article7.expected .established .negated .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article7.expected .established .established .established .negated .established .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article7.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article7.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article7.expected .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article7.expected .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article7_characterization (subject : FactStatus) (plan : FactStatus) (publicServiceSystem : FactStatus) (purchaseCatalogue : FactStatus) (budget : FactStatus) (encouragePurchase : FactStatus) (supportPurchase : FactStatus) :
    article7.expected subject plan publicServiceSystem purchaseCatalogue budget encouragePurchase supportPurchase = ⟨((((((subject.and plan).and publicServiceSystem).and purchaseCatalogue).and budget).and encouragePurchase).and supportPurchase), (subject.and plan), (subject.and ((publicServiceSystem.or purchaseCatalogue).or budget)), (subject.and (encouragePurchase.and supportPurchase))⟩ :=
  rfl


@[legal_model] def article8 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 8, "1"⟩, "人民法院、人民检察院发挥职能作用，配合同级人民政府及其有关部门建立家庭教育工作联动机制，共同做好家庭教育工作。"⟩
     methods := [.literal]
     conclusion := "人民法院、人民检察院发挥职能作用，配合同级人民政府及其有关部门建立家庭教育工作联动机制，共同做好家庭教育工作。"
     scopeNote := "只核第8条：第一项为人民法院、人民检察院与发挥职能作用、配合同级人民政府及其有关部门、建立家庭教育工作联动机制、共同做好家庭教育工作的合取，第二项为两主体与发挥职能作用的合取，第三项为两主体与配合、建立联动机制或者共同做好工作任一的合取，第四项为两主体与共同做好工作的合取；两主体并列独立入参，双主体合取只是整体记录，单方职责不以另一方已履行为前提，合取否定或者未定不能反推单方无职责或者已免责。"
     externalFacts := ["主体是否为人民法院", "主体是否为人民检察院", "是否发挥职能作用", "是否配合同级人民政府及其有关部门", "是否建立家庭教育工作联动机制", "是否共同做好家庭教育工作"] },
   fun court procuratorate functions cooperate linkageMechanism jointWork => ⟨(((((court.and procuratorate).and functions).and cooperate).and linkageMechanism).and jointWork), ((court.and procuratorate).and functions), ((court.and procuratorate).and ((cooperate.or linkageMechanism).or jointWork)), ((court.and procuratorate).and jointWork)⟩⟩


theorem article8_established :
    article8.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article8.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article8.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article8_gates :
    article8.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article8.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article8.expected .established .negated .established .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article8.expected .established .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article8.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article8.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article8.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article8.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article8_characterization (court : FactStatus) (procuratorate : FactStatus) (functions : FactStatus) (cooperate : FactStatus) (linkageMechanism : FactStatus) (jointWork : FactStatus) :
    article8.expected court procuratorate functions cooperate linkageMechanism jointWork = ⟨(((((court.and procuratorate).and functions).and cooperate).and linkageMechanism).and jointWork), ((court.and procuratorate).and functions), ((court.and procuratorate).and ((cooperate.or linkageMechanism).or jointWork)), ((court.and procuratorate).and jointWork)⟩ :=
  rfl


@[legal_model] def article9 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 9, "1"⟩, "工会、共产主义青年团、残疾人联合会、科学技术协会、关心下一代工作委员会以及居民委员会、村民委员会等应当结合自身工作，积极开展家庭教育工作，为家庭教育提供社会支持。"⟩
     methods := [.literal]
     conclusion := "工会、共产主义青年团、残疾人联合会、科学技术协会、关心下一代工作委员会以及居民委员会、村民委员会等应当结合自身工作，积极开展家庭教育工作，为家庭教育提供社会支持。"
     scopeNote := "只核第9条：第一项为主体、结合自身工作、积极开展家庭教育工作与为家庭教育提供社会支持的合取，第二项为主体与结合自身工作的合取，第三项为主体与积极开展工作或者提供社会支持任一的合取，第四项为主体与提供社会支持的合取；等字所涵盖的其他主体不穷尽。"
     externalFacts := ["主体是否为工会、共产主义青年团、残疾人联合会、科学技术协会、关心下一代工作委员会以及居民委员会、村民委员会等", "是否结合自身工作", "是否积极开展家庭教育工作", "是否为家庭教育提供社会支持"] },
   fun subject ownWork carryOut socialSupport => ⟨(((subject.and ownWork).and carryOut).and socialSupport), (subject.and ownWork), (subject.and (carryOut.or socialSupport)), (subject.and socialSupport)⟩⟩


theorem article9_established :
    article9.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article9.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article9.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article9_gates :
    article9.expected .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article9.expected .undetermined .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article9.expected .established .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article9.expected .established .established .negated .established = ⟨.negated, .established, .established, .established⟩ ∧
    article9.expected .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article9.expected .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article9.expected .established .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article9.expected .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article9_characterization (subject : FactStatus) (ownWork : FactStatus) (carryOut : FactStatus) (socialSupport : FactStatus) :
    article9.expected subject ownWork carryOut socialSupport = ⟨(((subject.and ownWork).and carryOut).and socialSupport), (subject.and ownWork), (subject.and (carryOut.or socialSupport)), (subject.and socialSupport)⟩ :=
  rfl


@[legal_model] def article10 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 10, "1"⟩, "国家鼓励和支持企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动。"⟩
     methods := [.literal]
     conclusion := "国家鼓励和支持企业事业单位、社会组织及个人依法开展公益性家庭教育服务活动。"
     scopeNote := "只核第10条：第一项为国家鼓励、国家支持、主体为企业事业单位、社会组织或者个人任一、依法开展与开展公益性家庭教育服务活动的合取，第二项为鼓励、支持与任一类主体的合取，第三项为任一类主体与依法开展的合取，第四项为任一类主体与开展公益性活动的合取；三类主体并列独立入参、或者不建模为同时必然发生，鼓励与支持并列独立入参。"
     externalFacts := ["国家是否鼓励", "国家是否支持", "主体是否为企业事业单位", "主体是否为社会组织", "主体是否为个人", "是否依法开展", "是否开展公益性家庭教育服务活动"] },
   fun encourage support enterprises socialOrganizations individuals lawful publicWelfareActivity => ⟨((((encourage.and support).and ((enterprises.or socialOrganizations).or individuals)).and lawful).and publicWelfareActivity), ((encourage.and support).and ((enterprises.or socialOrganizations).or individuals)), (((enterprises.or socialOrganizations).or individuals).and lawful), (((enterprises.or socialOrganizations).or individuals).and publicWelfareActivity)⟩⟩


theorem article10_established :
    article10.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article10.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article10.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article10_gates :
    article10.expected .negated .established .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article10.expected .undetermined .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .established, .established⟩ ∧
    article10.expected .established .negated .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article10.expected .established .established .established .negated .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article10.expected .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article10.expected .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article10.expected .established .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article10.expected .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article10_characterization (encourage : FactStatus) (support : FactStatus) (enterprises : FactStatus) (socialOrganizations : FactStatus) (individuals : FactStatus) (lawful : FactStatus) (publicWelfareActivity : FactStatus) :
    article10.expected encourage support enterprises socialOrganizations individuals lawful publicWelfareActivity = ⟨((((encourage.and support).and ((enterprises.or socialOrganizations).or individuals)).and lawful).and publicWelfareActivity), ((encourage.and support).and ((enterprises.or socialOrganizations).or individuals)), (((enterprises.or socialOrganizations).or individuals).and lawful), (((enterprises.or socialOrganizations).or individuals).and publicWelfareActivity)⟩ :=
  rfl


@[legal_model] def article11 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 11, "1"⟩, "国家鼓励开展家庭教育研究，鼓励高等学校开设家庭教育专业课程，支持师范院校和有条件的高等学校加强家庭教育学科建设，培养家庭教育服务专业人才，开展家庭教育服务人员培训。"⟩
     methods := [.literal]
     conclusion := "国家鼓励开展家庭教育研究，鼓励高等学校开设家庭教育专业课程，支持师范院校和有条件的高等学校加强家庭教育学科建设，培养家庭教育服务专业人才，开展家庭教育服务人员培训。"
     scopeNote := "只核第11条：第一项为鼓励开展研究、鼓励高等学校开设专业课程、支持师范院校和有条件的高等学校加强学科建设、培养专业人才与开展服务人员培训的合取，第二项为两项鼓励的合取，第三项为两项鼓励或者支持学科建设任一的析取，第四项为培养专业人才与开展培训的合取；有条件的高等学校认定为外部事实，鼓励与支持并列独立入参。"
     externalFacts := ["国家是否鼓励开展家庭教育研究", "国家是否鼓励高等学校开设家庭教育专业课程", "国家是否支持师范院校和有条件的高等学校加强家庭教育学科建设", "是否培养家庭教育服务专业人才", "是否开展家庭教育服务人员培训"] },
   fun encourageResearch encourageCourses supportDiscipline trainProfessionals trainStaff => ⟨((((encourageResearch.and encourageCourses).and supportDiscipline).and trainProfessionals).and trainStaff), (encourageResearch.and encourageCourses), ((encourageResearch.or encourageCourses).or supportDiscipline), (trainProfessionals.and trainStaff)⟩⟩


theorem article11_established :
    article11.expected .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article11.expected .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article11.expected .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article11_gates :
    article11.expected .negated .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article11.expected .undetermined .established .established .established .established = ⟨.undetermined, .undetermined, .established, .established⟩ ∧
    article11.expected .established .negated .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article11.expected .established .established .negated .established .established = ⟨.negated, .established, .established, .established⟩ ∧
    article11.expected .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article11.expected .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article11.expected .established .negated .negated .negated .negated = ⟨.negated, .negated, .established, .negated⟩ ∧
    article11.expected .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article11_characterization (encourageResearch : FactStatus) (encourageCourses : FactStatus) (supportDiscipline : FactStatus) (trainProfessionals : FactStatus) (trainStaff : FactStatus) :
    article11.expected encourageResearch encourageCourses supportDiscipline trainProfessionals trainStaff = ⟨((((encourageResearch.and encourageCourses).and supportDiscipline).and trainProfessionals).and trainStaff), (encourageResearch.and encourageCourses), ((encourageResearch.or encourageCourses).or supportDiscipline), (trainProfessionals.and trainStaff)⟩ :=
  rfl


@[legal_model] def article12Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 12, "1"⟩, "国家鼓励和支持自然人、法人和非法人组织为家庭教育事业进行捐赠或者提供志愿服务，对符合条件的，依法给予税收优惠。"⟩
     methods := [.literal]
     conclusion := "国家鼓励和支持自然人、法人和非法人组织为家庭教育事业进行捐赠或者提供志愿服务，对符合条件的，依法给予税收优惠。"
     scopeNote := "只核第12条第1款：第一项为国家鼓励、国家支持、主体为自然人、法人或者非法人组织任一、进行捐赠或者提供志愿服务任一、符合条件与依法给予税收优惠的合取，第二项为鼓励、支持与任一类主体的合取，第三项为任一类主体与捐赠或者志愿服务任一的合取，第四项为符合条件与依法给予税收优惠的合取；三类主体与捐赠、志愿服务均并列独立入参、或者不建模为同时必然发生，符合条件的认定为外部事实。"
     externalFacts := ["国家是否鼓励", "国家是否支持", "主体是否为自然人", "主体是否为法人", "主体是否为非法人组织", "是否为家庭教育事业进行捐赠", "是否为家庭教育事业提供志愿服务", "是否符合税收优惠条件", "是否依法给予税收优惠"] },
   fun encourage support naturalPersons legalPersons unincorporated donate volunteer qualified taxPreference => ⟨(((((encourage.and support).and ((naturalPersons.or legalPersons).or unincorporated)).and (donate.or volunteer)).and qualified).and taxPreference), ((encourage.and support).and ((naturalPersons.or legalPersons).or unincorporated)), (((naturalPersons.or legalPersons).or unincorporated).and (donate.or volunteer)), (qualified.and taxPreference)⟩⟩


theorem article12Paragraph1_established :
    article12Paragraph1.expected .established .established .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article12Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article12Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article12Paragraph1_gates :
    article12Paragraph1.expected .negated .established .established .established .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article12Paragraph1.expected .undetermined .established .established .established .established .established .established .established .established = ⟨.undetermined, .undetermined, .established, .established⟩ ∧
    article12Paragraph1.expected .established .negated .established .established .established .established .established .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article12Paragraph1.expected .established .established .established .established .negated .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article12Paragraph1.expected .established .established .established .established .established .established .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article12Paragraph1.expected .established .established .established .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article12Paragraph1.expected .established .negated .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article12Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article12Paragraph1_characterization (encourage : FactStatus) (support : FactStatus) (naturalPersons : FactStatus) (legalPersons : FactStatus) (unincorporated : FactStatus) (donate : FactStatus) (volunteer : FactStatus) (qualified : FactStatus) (taxPreference : FactStatus) :
    article12Paragraph1.expected encourage support naturalPersons legalPersons unincorporated donate volunteer qualified taxPreference = ⟨(((((encourage.and support).and ((naturalPersons.or legalPersons).or unincorporated)).and (donate.or volunteer)).and qualified).and taxPreference), ((encourage.and support).and ((naturalPersons.or legalPersons).or unincorporated)), (((naturalPersons.or legalPersons).or unincorporated).and (donate.or volunteer)), (qualified.and taxPreference)⟩ :=
  rfl


@[legal_model] def article12Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 12, "2"⟩, "国家对在家庭教育工作中做出突出贡献的组织和个人，按照有关规定给予表彰、奖励。"⟩
     methods := [.literal]
     conclusion := "国家对在家庭教育工作中做出突出贡献的组织和个人，按照有关规定给予表彰、奖励。"
     scopeNote := "只核第12条第2款：第一项为在家庭教育工作中做出突出贡献、对象为组织或者个人任一、按照有关规定、给予表彰与给予奖励的合取，第二项为突出贡献与任一类对象的合取，第三项为突出贡献与按照有关规定的合取，第四项为给予表彰或者给予奖励任一的析取；组织与个人、表彰与奖励并列独立入参，突出贡献的认定为外部事实。"
     externalFacts := ["是否在家庭教育工作中做出突出贡献", "对象是否为组织", "对象是否为个人", "是否按照有关规定", "是否给予表彰", "是否给予奖励"] },
   fun outstandingContribution organizations individuals accordingToRules commendation reward => ⟨((((outstandingContribution.and (organizations.or individuals)).and accordingToRules).and commendation).and reward), (outstandingContribution.and (organizations.or individuals)), (outstandingContribution.and accordingToRules), (commendation.or reward)⟩⟩


theorem article12Paragraph2_established :
    article12Paragraph2.expected .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article12Paragraph2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article12Paragraph2.expected .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article12Paragraph2_gates :
    article12Paragraph2.expected .negated .established .established .established .established .established = ⟨.negated, .negated, .negated, .established⟩ ∧
    article12Paragraph2.expected .undetermined .established .established .established .established .established = ⟨.undetermined, .undetermined, .undetermined, .established⟩ ∧
    article12Paragraph2.expected .established .negated .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article12Paragraph2.expected .established .established .established .negated .established .established = ⟨.negated, .established, .negated, .established⟩ ∧
    article12Paragraph2.expected .established .established .established .established .established .negated = ⟨.negated, .established, .established, .established⟩ ∧
    article12Paragraph2.expected .established .established .established .established .established .undetermined = ⟨.undetermined, .established, .established, .established⟩ ∧
    article12Paragraph2.expected .established .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article12Paragraph2.expected .negated .negated .negated .negated .negated .established = ⟨.negated, .negated, .negated, .established⟩ := by
  decide

theorem article12Paragraph2_characterization (outstandingContribution : FactStatus) (organizations : FactStatus) (individuals : FactStatus) (accordingToRules : FactStatus) (commendation : FactStatus) (reward : FactStatus) :
    article12Paragraph2.expected outstandingContribution organizations individuals accordingToRules commendation reward = ⟨((((outstandingContribution.and (organizations.or individuals)).and accordingToRules).and commendation).and reward), (outstandingContribution.and (organizations.or individuals)), (outstandingContribution.and accordingToRules), (commendation.or reward)⟩ :=
  rfl


@[legal_model] def article13 :
    LegalModel (FactStatus → FactStatus → FactStatus → FamilyEducationGeneralOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_06_028", "2022-01-01", 13, "1"⟩, "每年5月15日国际家庭日所在周为全国家庭教育宣传周。"⟩
     methods := [.literal]
     conclusion := "每年5月15日国际家庭日所在周为全国家庭教育宣传周。"
     scopeNote := "只核第13条：第一项为5月15日国际家庭日、其所在周与全国家庭教育宣传周的合取，第二项为国际家庭日与其所在周的合取，第三项为所在周或者宣传周任一的析取，第四项为全国家庭教育宣传周；本模型只核国际家庭日、其所在周与宣传周三个标签是否同时被确认的一致性记录，不以是否5月15日当天判定宣传周，所在周其他日仍属宣传周，所在周的起止认定为外部事实，本条不另建模公历日期比较。"
     externalFacts := ["是否为5月15日国际家庭日", "是否为国际家庭日所在周", "是否为全国家庭教育宣传周"] },
   fun internationalFamilyDay thatWeek publicityWeek => ⟨((internationalFamilyDay.and thatWeek).and publicityWeek), (internationalFamilyDay.and thatWeek), (thatWeek.or publicityWeek), publicityWeek⟩⟩


theorem article13_established :
    article13.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article13.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article13.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article13_gates :
    article13.expected .negated .established .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article13.expected .undetermined .established .established = ⟨.undetermined, .undetermined, .established, .established⟩ ∧
    article13.expected .established .negated .established = ⟨.negated, .negated, .established, .established⟩ ∧
    article13.expected .established .established .negated = ⟨.negated, .established, .established, .negated⟩ ∧
    article13.expected .established .established .undetermined = ⟨.undetermined, .established, .established, .undetermined⟩ ∧
    article13.expected .established .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article13.expected .negated .negated .established = ⟨.negated, .negated, .established, .established⟩ := by
  decide

theorem article13_characterization (internationalFamilyDay : FactStatus) (thatWeek : FactStatus) (publicityWeek : FactStatus) :
    article13.expected internationalFamilyDay thatWeek publicityWeek = ⟨((internationalFamilyDay.and thatWeek).and publicityWeek), (internationalFamilyDay.and thatWeek), (thatWeek.or publicityWeek), publicityWeek⟩ :=
  rfl


end CnLaw.Semantics.Social.FamilyEducation.GeneralGovernmentSupport
