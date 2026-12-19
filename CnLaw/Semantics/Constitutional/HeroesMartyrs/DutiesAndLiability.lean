import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国英雄烈士保护法》第3、4、5、6、7、8、28、29条 · 保护职责、纪念设施与法律责任触发

2018年4月27日通过，2018年5月1日起施行（版本键2018-05-01），
全法共30条。原文逐字核对仓库固定镜像逐条规范层
（CnLawNational.N.Constitutional.S045）。

本专题只核八条：第3条国家与全社会职责；第4条各级人民政府、
负责部门、其他有关部门、军队有关部门与预算；第5条烈士纪念日
仪式、地方与军队活动及遗属代表邀请；第6条清明节和重要纪念日
列举单位纪念活动；第7条纪念设施建立保护与人民英雄纪念碑保护
对象；第8条规划、保护管理、文物保护单位核定公布与中央财政
补助；第28条侵占、破坏、污损纪念设施的责任分流；第29条
有关部门及其工作人员失职处分与刑事责任。既有登记第9、10、17、
22、23、24、25、26、27条不重证；第1、2条立法目的与尊崇铭记、
第7条第2款人民英雄纪念碑象征与永久性纪念设施定义、第11至16、
18至21条祭扫安葬、研究教育、宣传公益与抚恤优待、第30条施行
不在本专题内，施行条款不另写本地日期比较。

第28、29条引文由镜像分句拼合完整原文，各分句均为镜像逐字子串。
并列主体、并列行为、并列对象与并列处置逐项独立入参；合取与
析取为强克莱尼语义，任一析取分支确立时析取即确立，未定只在
可能影响结果时传播、不塌陷为否定、也不污染无关结论。多项结论
依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Constitutional.HeroesMartyrs.DutiesAndLiability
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

/-- 5项触发结论，顺序见各模型结论与范围说明。 -/
@[legal_model] structure TriggerFive where
  firstTrigger : FactStatus
  secondTrigger : FactStatus
  thirdTrigger : FactStatus
  fourthTrigger : FactStatus
  fifthTrigger : FactStatus
  deriving DecidableEq, Repr

@[legal_auxiliary "三值合取确证条件，供并列要件门控的刻画证明"]
theorem factStatus_and_established_iff (a b : FactStatus) :
    (a.and b) = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.and]

@[legal_auxiliary "三值析取确证条件，供并列主体、行为与对象门控的刻画证明"]
theorem factStatus_or_established_iff (a b : FactStatus) :
    (a.or b) = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> simp [FactStatus.or]

@[legal_model] def article3Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 3, "2"⟩, "国家保护英雄烈士，对英雄烈士予以褒扬、纪念，加强对英雄烈士事迹和精神的宣传、教育，维护英雄烈士尊严和合法权益。"⟩
     methods := [.literal]
     conclusion := "国家保护、褒扬纪念、宣传教育与维护尊严和合法权益四项均确立时，本款职责履行确立。"
     scopeNote := "只核第3条第2款四项国家职责，依次合取；具体措施与成效标准不在本结论内。"
     externalFacts := ["是否保护英雄烈士", "是否予以褒扬、纪念", "是否加强事迹和精神宣传、教育", "是否维护尊严和合法权益"] },
   fun protect commend publicity dignity => (((protect.and commend).and publicity).and dignity)⟩

theorem article3Para2_established :
    article3Para2.expected .established .established .established .established = .established := by
  decide

theorem article3Para2_gates :
    article3Para2.expected .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article3Para2.expected .negated .negated .negated .negated = .negated := by
  decide

theorem article3Para2_characterization (protect : FactStatus) (commend : FactStatus) (publicity : FactStatus) (dignity : FactStatus) :
    (article3Para2.expected protect commend publicity dignity = .established ↔ protect = .established ∧ commend = .established ∧ publicity = .established ∧ dignity = .established) := by
  simp [article3Para2, factStatus_and_established_iff, and_assoc]

@[legal_model] def article3Para3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 3, "3"⟩, "全社会都应当崇尚、学习、捍卫英雄烈士。"⟩
     methods := [.literal]
     conclusion := "崇尚、学习、捍卫三项均确立时，本款要求确立。"
     scopeNote := "只核第3条第3款三项要求，依次合取；具体主体与行为认定不在本结论内。"
     externalFacts := ["是否崇尚英雄烈士", "是否学习英雄烈士", "是否捍卫英雄烈士"] },
   fun advocate learn defend => ((advocate.and learn).and defend)⟩

theorem article3Para3_established :
    article3Para3.expected .established .established .established = .established := by
  decide

theorem article3Para3_gates :
    article3Para3.expected .undetermined .undetermined .undetermined = .undetermined ∧
      article3Para3.expected .negated .negated .negated = .negated := by
  decide

theorem article3Para3_characterization (advocate : FactStatus) (learn : FactStatus) (defend : FactStatus) :
    (article3Para3.expected advocate learn defend = .established ↔ advocate = .established ∧ learn = .established ∧ defend = .established) := by
  simp [article3Para3, factStatus_and_established_iff, and_assoc]

@[legal_model] def article4Para1 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 4, "1"⟩, "各级人民政府应当加强对英雄烈士的保护，将宣传、弘扬英雄烈士事迹和精神作为社会主义精神文明建设的重要内容。"⟩
     methods := [.literal]
     conclusion := "各级人民政府加强保护与将宣传弘扬作为精神文明建设重要内容分别核对。"
     scopeNote := "只核第4条第1款两项，依次为第一、第二项结论；政府层级与具体工作成效不在本结论内。"
     externalFacts := ["是否加强对英雄烈士的保护", "是否将宣传、弘扬事迹和精神作为精神文明建设重要内容"] },
   fun strengthen includedContent => ⟨strengthen, includedContent⟩⟩

theorem article4Para1_established :
    (article4Para1.expected .established .established).firstTrigger = .established ∧
      (article4Para1.expected .established .established).secondTrigger = .established := by
  decide

theorem article4Para1_gates :
    (article4Para1.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article4Para1.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article4Para1.expected .negated .negated).firstTrigger = .negated ∧
      (article4Para1.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article4Para1_characterization (strengthen : FactStatus) (includedContent : FactStatus) :
    ((article4Para1.expected strengthen includedContent).firstTrigger = .established ↔ strengthen = .established) ∧
      ((article4Para1.expected strengthen includedContent).secondTrigger = .established ↔ includedContent = .established) := by
  simp [article4Para1]

@[legal_model] def article4Para2 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 4, "2"⟩, "县级以上人民政府负责英雄烈士保护工作的部门和其他有关部门应当依法履行职责，做好英雄烈士保护工作。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府负责英雄烈士保护工作的部门与其他有关部门依法履职分别核对。"
     scopeNote := "只核第4条第2款两类部门，依次为第一、第二项结论；具体职责分工不在本结论内。"
     externalFacts := ["负责英雄烈士保护工作的部门是否依法履行职责", "其他有关部门是否依法履行职责"] },
   fun responsibleDepartment otherDepartment => ⟨responsibleDepartment, otherDepartment⟩⟩

theorem article4Para2_established :
    (article4Para2.expected .established .established).firstTrigger = .established ∧
      (article4Para2.expected .established .established).secondTrigger = .established := by
  decide

theorem article4Para2_gates :
    (article4Para2.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article4Para2.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article4Para2.expected .negated .negated).firstTrigger = .negated ∧
      (article4Para2.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article4Para2_characterization (responsibleDepartment : FactStatus) (otherDepartment : FactStatus) :
    ((article4Para2.expected responsibleDepartment otherDepartment).firstTrigger = .established ↔ responsibleDepartment = .established) ∧
      ((article4Para2.expected responsibleDepartment otherDepartment).secondTrigger = .established ↔ otherDepartment = .established) := by
  simp [article4Para2]

@[legal_model] def article4Para3 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 4, "3"⟩, "军队有关部门按照国务院、中央军事委员会的规定，做好英雄烈士保护工作。"⟩
     methods := [.literal]
     conclusion := "军队有关部门按照国务院、中央军事委员会规定并做好保护工作时，本款要求确立。"
     scopeNote := "只核第4条第3款规定依据与保护工作两项合取；规定内容不在本结论内。"
     externalFacts := ["是否按照国务院、中央军事委员会的规定", "是否做好英雄烈士保护工作"] },
   fun regulation armyWork => (regulation.and armyWork)⟩

theorem article4Para3_established :
    article4Para3.expected .established .established = .established := by
  decide

theorem article4Para3_gates :
    article4Para3.expected .undetermined .undetermined = .undetermined ∧
      article4Para3.expected .negated .negated = .negated := by
  decide

theorem article4Para3_characterization (regulation : FactStatus) (armyWork : FactStatus) :
    (article4Para3.expected regulation armyWork = .established ↔ regulation = .established ∧ armyWork = .established) := by
  simp [article4Para3, factStatus_and_established_iff]

@[legal_model] def article4Para4 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 4, "4"⟩, "县级以上人民政府应当将英雄烈士保护工作经费列入本级预算。"⟩
     methods := [.literal]
     conclusion := "主体为县级以上人民政府且保护工作经费列入本级预算时，本款要求确立。"
     scopeNote := "只核第4条第4款主体层级与预算列入两项合取；经费数额不在本结论内。"
     externalFacts := ["是否为县级以上人民政府", "是否将保护工作经费列入本级预算"] },
   fun countyLevel budgetIncluded => (countyLevel.and budgetIncluded)⟩

theorem article4Para4_established :
    article4Para4.expected .established .established = .established := by
  decide

theorem article4Para4_gates :
    article4Para4.expected .undetermined .undetermined = .undetermined ∧
      article4Para4.expected .negated .negated = .negated := by
  decide

theorem article4Para4_characterization (countyLevel : FactStatus) (budgetIncluded : FactStatus) :
    (article4Para4.expected countyLevel budgetIncluded = .established ↔ countyLevel = .established ∧ budgetIncluded = .established) := by
  simp [article4Para4, factStatus_and_established_iff]

@[legal_model] def article5Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 5, "1"⟩, "每年9月30日为烈士纪念日，国家在首都北京天安门广场人民英雄纪念碑前举行纪念仪式，缅怀英雄烈士。"⟩
     methods := [.literal]
     conclusion := "日期为每年9月30日、国家举行纪念仪式且地点在首都北京天安门广场人民英雄纪念碑前时，本款要求确立。"
     scopeNote := "只核第5条第1款日期、仪式与地点三项合取；仪式程序不在本结论内。"
     externalFacts := ["是否为每年9月30日", "国家是否举行纪念仪式", "地点是否在首都北京天安门广场人民英雄纪念碑前"] },
   fun memorialDate ceremony location => ((memorialDate.and ceremony).and location)⟩

theorem article5Para1_established :
    article5Para1.expected .established .established .established = .established := by
  decide

theorem article5Para1_gates :
    article5Para1.expected .undetermined .undetermined .undetermined = .undetermined ∧
      article5Para1.expected .negated .negated .negated = .negated := by
  decide

theorem article5Para1_characterization (memorialDate : FactStatus) (ceremony : FactStatus) (location : FactStatus) :
    (article5Para1.expected memorialDate ceremony location = .established ↔ memorialDate = .established ∧ ceremony = .established ∧ location = .established) := by
  simp [article5Para1, factStatus_and_established_iff, and_assoc]

@[legal_model] def article5Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 5, "2"⟩, "县级以上地方人民政府、军队有关部门应当在烈士纪念日举行纪念活动。"⟩
     methods := [.literal]
     conclusion := "烈士纪念日分别门控县级以上地方人民政府与军队有关部门举行纪念活动。"
     scopeNote := "只核第5条第2款两类主体，依次为第一、第二项结论；活动形式不在本结论内。"
     externalFacts := ["是否为烈士纪念日", "县级以上地方人民政府是否举行纪念活动", "军队有关部门是否举行纪念活动"] },
   fun memorialDay localGovernment armyDepartment => ⟨(memorialDay.and localGovernment), (memorialDay.and armyDepartment)⟩⟩

theorem article5Para2_established :
    (article5Para2.expected .established .established .established).firstTrigger = .established ∧
      (article5Para2.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article5Para2_gates :
    (article5Para2.expected .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article5Para2.expected .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article5Para2.expected .negated .negated .negated).firstTrigger = .negated ∧
      (article5Para2.expected .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article5Para2_characterization (memorialDay : FactStatus) (localGovernment : FactStatus) (armyDepartment : FactStatus) :
    ((article5Para2.expected memorialDay localGovernment armyDepartment).firstTrigger = .established ↔ memorialDay = .established ∧ localGovernment = .established) ∧
      ((article5Para2.expected memorialDay localGovernment armyDepartment).secondTrigger = .established ↔ memorialDay = .established ∧ armyDepartment = .established) := by
  simp [article5Para2, factStatus_and_established_iff]

@[legal_model] def article5Para3 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 5, "3"⟩, "举行英雄烈士纪念活动，邀请英雄烈士遗属代表参加。"⟩
     methods := [.literal]
     conclusion := "举行纪念活动且邀请英雄烈士遗属代表参加时，本款要求确立。"
     scopeNote := "只核第5条第3款活动与邀请两项合取；代表选定方式不在本结论内。"
     externalFacts := ["是否举行英雄烈士纪念活动", "是否邀请英雄烈士遗属代表参加"] },
   fun activity inviteRelatives => (activity.and inviteRelatives)⟩

theorem article5Para3_established :
    article5Para3.expected .established .established = .established := by
  decide

theorem article5Para3_gates :
    article5Para3.expected .undetermined .undetermined = .undetermined ∧
      article5Para3.expected .negated .negated = .negated := by
  decide

theorem article5Para3_characterization (activity : FactStatus) (inviteRelatives : FactStatus) :
    (article5Para3.expected activity inviteRelatives = .established ↔ activity = .established ∧ inviteRelatives = .established) := by
  simp [article5Para3, factStatus_and_established_iff]

@[legal_model] def article6 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 6, "1"⟩, "在清明节和重要纪念日，机关、团体、乡村、社区、学校、企业事业单位和军队有关单位根据实际情况，组织开展英雄烈士纪念活动。"⟩
     methods := [.literal]
     conclusion := "在清明节或者重要纪念日，列举单位任一确立、根据实际情况并组织开展纪念活动时，本条要求确立。"
     scopeNote := "只核第6条时机、列举单位、实际情况与组织活动；机关、团体、乡村、社区、学校、企业事业单位、军队有关单位逐项独立入参，实际情况标准不在本结论内。"
     externalFacts := ["是否在清明节或者重要纪念日", "是否根据实际情况", "是否为机关", "是否为团体", "是否为乡村", "是否为社区", "是否为学校", "是否为企业事业单位", "是否为军队有关单位", "是否组织开展纪念活动"] },
   fun occasion actualCircumstances organ group village community school enterprise armyUnit activity => ((occasion.and actualCircumstances).and activity).and ((((((organ.or group).or village).or community).or school).or enterprise).or armyUnit)⟩

theorem article6_established :
    article6.expected .established .established .established .established .established .established .established .established .established .established = .established := by
  decide

theorem article6_gates :
    article6.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article6.expected .negated .negated .negated .negated .negated .negated .negated .negated .negated .negated = .negated := by
  decide

theorem article6_characterization (occasion : FactStatus) (actualCircumstances : FactStatus) (organ : FactStatus) (group : FactStatus) (village : FactStatus) (community : FactStatus) (school : FactStatus) (enterprise : FactStatus) (armyUnit : FactStatus) (activity : FactStatus) :
    (article6.expected occasion actualCircumstances organ group village community school enterprise armyUnit activity = .established ↔ occasion = .established ∧ actualCircumstances = .established ∧ activity = .established ∧ (organ = .established ∨ group = .established ∨ village = .established ∨ community = .established ∨ school = .established ∨ enterprise = .established ∨ armyUnit = .established)) := by
  simp [article6, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article7Para1 :
    LegalModel (FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 7, "1"⟩, "国家建立并保护英雄烈士纪念设施，纪念、缅怀英雄烈士。"⟩
     methods := [.literal]
     conclusion := "国家建立与保护英雄烈士纪念设施分别核对。"
     scopeNote := "只核第7条第1款建立、保护两项，依次为第一、第二项结论；设施范围不在本结论内。"
     externalFacts := ["国家是否建立英雄烈士纪念设施", "国家是否保护英雄烈士纪念设施"] },
   fun establish protectFacility => ⟨establish, protectFacility⟩⟩

theorem article7Para1_established :
    (article7Para1.expected .established .established).firstTrigger = .established ∧
      (article7Para1.expected .established .established).secondTrigger = .established := by
  decide

theorem article7Para1_gates :
    (article7Para1.expected .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article7Para1.expected .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article7Para1.expected .negated .negated).firstTrigger = .negated ∧
      (article7Para1.expected .negated .negated).secondTrigger = .negated := by
  decide

theorem article7Para1_characterization (establish : FactStatus) (protectFacility : FactStatus) :
    ((article7Para1.expected establish protectFacility).firstTrigger = .established ↔ establish = .established) ∧
      ((article7Para1.expected establish protectFacility).secondTrigger = .established ↔ protectFacility = .established) := by
  simp [article7Para1]

@[legal_model] def article7Para3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 7, "3"⟩, "人民英雄纪念碑及其名称、碑题、碑文、浮雕、图形、标志等受法律保护。"⟩
     methods := [.literal]
     conclusion := "人民英雄纪念碑本身或者其名称、碑题、碑文、浮雕、图形、标志等任一对象确立时，受法律保护结论确立。"
     scopeNote := "只核第7条第3款保护对象；碑体与名称、碑题、碑文、浮雕、图形、标志、其他等项逐项独立入参，保护方式不在本结论内。"
     externalFacts := ["对象是否为人民英雄纪念碑", "对象是否为其名称", "对象是否为碑题", "对象是否为碑文", "对象是否为浮雕", "对象是否为图形", "对象是否为标志", "对象是否为其他等项"] },
   fun monument name title inscription relief graphic logo other => (((((((monument.or name).or title).or inscription).or relief).or graphic).or logo).or other)⟩

theorem article7Para3_established :
    article7Para3.expected .established .established .established .established .established .established .established .established = .established := by
  decide

theorem article7Para3_gates :
    article7Para3.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article7Para3.expected .negated .negated .negated .negated .negated .negated .negated .negated = .negated := by
  decide

theorem article7Para3_characterization (monument : FactStatus) (name : FactStatus) (title : FactStatus) (inscription : FactStatus) (relief : FactStatus) (graphic : FactStatus) (logo : FactStatus) (other : FactStatus) :
    (article7Para3.expected monument name title inscription relief graphic logo other = .established ↔ monument = .established ∨ name = .established ∨ title = .established ∨ inscription = .established ∨ relief = .established ∨ graphic = .established ∨ logo = .established ∨ other = .established) := by
  simp [article7Para3, factStatus_or_established_iff, or_assoc]

@[legal_model] def article8Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 8, "1"⟩, "县级以上人民政府应当将英雄烈士纪念设施建设和保护纳入国民经济和社会发展规划、城乡规划，加强对英雄烈士纪念设施的保护和管理；对具有重要纪念意义、教育意义的英雄烈士纪念设施依照《中华人民共和国文物保护法》的规定，核定公布为文物保护单位。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府纳入两类规划、加强保护管理、重要设施核定公布为文物保护单位分别核对。"
     scopeNote := "只核第8条第1款三项，依次为纳入国民经济和社会发展规划与城乡规划、加强保护和管理、重要纪念或者教育意义设施核定公布；重要性认定与文物保护法程序不在本结论内。"
     externalFacts := ["是否为县级以上人民政府", "是否纳入国民经济和社会发展规划", "是否纳入城乡规划", "是否加强保护", "是否加强管理", "设施是否具有重要纪念意义或者教育意义", "是否核定公布为文物保护单位"] },
   fun countyLevel economicPlan urbanPlan protection management important designation => ⟨((countyLevel.and economicPlan).and urbanPlan), ((countyLevel.and protection).and management), ((countyLevel.and important).and designation)⟩⟩

theorem article8Para1_established :
    (article8Para1.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article8Para1.expected .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article8Para1.expected .established .established .established .established .established .established .established).thirdTrigger = .established := by
  decide

theorem article8Para1_gates :
    (article8Para1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article8Para1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article8Para1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article8Para1.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article8Para1.expected .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article8Para1.expected .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated := by
  decide

theorem article8Para1_characterization (countyLevel : FactStatus) (economicPlan : FactStatus) (urbanPlan : FactStatus) (protection : FactStatus) (management : FactStatus) (important : FactStatus) (designation : FactStatus) :
    ((article8Para1.expected countyLevel economicPlan urbanPlan protection management important designation).firstTrigger = .established ↔ countyLevel = .established ∧ economicPlan = .established ∧ urbanPlan = .established) ∧
      ((article8Para1.expected countyLevel economicPlan urbanPlan protection management important designation).secondTrigger = .established ↔ countyLevel = .established ∧ protection = .established ∧ management = .established) ∧
      ((article8Para1.expected countyLevel economicPlan urbanPlan protection management important designation).thirdTrigger = .established ↔ countyLevel = .established ∧ important = .established ∧ designation = .established) := by
  simp [article8Para1, factStatus_and_established_iff, and_assoc]

@[legal_model] def article8Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 8, "2"⟩, "中央财政对革命老区、民族地区、边疆地区、贫困地区英雄烈士纪念设施的修缮保护，应当按照国家规定予以补助。"⟩
     methods := [.literal]
     conclusion := "地区属于革命老区、民族地区、边疆地区或者贫困地区任一，且涉及纪念设施修缮保护并按照国家规定时，中央财政补助触发。"
     scopeNote := "只核第8条第2款补助触发；四类地区逐项独立入参，补助数额与国家规定内容不在本结论内。"
     externalFacts := ["是否革命老区", "是否民族地区", "是否边疆地区", "是否贫困地区", "是否纪念设施修缮保护", "是否按照国家规定"] },
   fun oldRevolutionary ethnic border poor repair stateRegulation => ((((oldRevolutionary.or ethnic).or border).or poor).and repair).and stateRegulation⟩

theorem article8Para2_established :
    article8Para2.expected .established .established .established .established .established .established = .established := by
  decide

theorem article8Para2_gates :
    article8Para2.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article8Para2.expected .negated .negated .negated .negated .negated .negated = .negated := by
  decide

theorem article8Para2_characterization (oldRevolutionary : FactStatus) (ethnic : FactStatus) (border : FactStatus) (poor : FactStatus) (repair : FactStatus) (stateRegulation : FactStatus) :
    (article8Para2.expected oldRevolutionary ethnic border poor repair stateRegulation = .established ↔ (oldRevolutionary = .established ∨ ethnic = .established ∨ border = .established ∨ poor = .established) ∧ repair = .established ∧ stateRegulation = .established) := by
  simp [article8Para2, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

@[legal_model] def article28 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerFive) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 28, "1"⟩, "侵占、破坏、污损英雄烈士纪念设施的，由县级以上人民政府负责英雄烈士保护工作的部门责令改正；造成损失的，依法承担民事责任；被侵占、破坏、污损的纪念设施属于文物保护单位的，依照《中华人民共和国文物保护法》的规定处罚；构成违反治安管理行为的，由公安机关依法给予治安管理处罚；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "侵占、破坏或者污损任一确立触发责令改正；造成损失、属于文物保护单位、构成违反治安管理行为、构成犯罪分别另行触发民事责任、文物保护法处罚、治安管理处罚与刑事责任。"
     scopeNote := "只核第28条五项，依次为责令改正、民事责任、文物保护法处罚、治安管理处罚、刑事责任；侵占、破坏、污损逐项独立入参，损失与各责任构成认定不在本结论内；引文由镜像五分句拼合，各分句均为逐字子串。"
     externalFacts := ["是否侵占纪念设施", "是否破坏纪念设施", "是否污损纪念设施", "是否造成损失", "纪念设施是否属于文物保护单位", "是否构成违反治安管理行为", "是否构成犯罪"] },
   fun encroach damage deface loss culturalRelic publicSecurity crime => ⟨((encroach.or damage).or deface), (((encroach.or damage).or deface).and loss), (((encroach.or damage).or deface).and culturalRelic), (((encroach.or damage).or deface).and publicSecurity), (((encroach.or damage).or deface).and crime)⟩⟩

theorem article28_established :
    (article28.expected .established .established .established .established .established .established .established).firstTrigger = .established ∧
      (article28.expected .established .established .established .established .established .established .established).secondTrigger = .established ∧
      (article28.expected .established .established .established .established .established .established .established).thirdTrigger = .established ∧
      (article28.expected .established .established .established .established .established .established .established).fourthTrigger = .established ∧
      (article28.expected .established .established .established .established .established .established .established).fifthTrigger = .established := by
  decide

theorem article28_gates :
    (article28.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article28.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article28.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).thirdTrigger = .undetermined ∧
      (article28.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fourthTrigger = .undetermined ∧
      (article28.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).fifthTrigger = .undetermined ∧
      (article28.expected .negated .negated .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article28.expected .negated .negated .negated .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article28.expected .negated .negated .negated .negated .negated .negated .negated).thirdTrigger = .negated ∧
      (article28.expected .negated .negated .negated .negated .negated .negated .negated).fourthTrigger = .negated ∧
      (article28.expected .negated .negated .negated .negated .negated .negated .negated).fifthTrigger = .negated := by
  decide

theorem article28_characterization (encroach : FactStatus) (damage : FactStatus) (deface : FactStatus) (loss : FactStatus) (culturalRelic : FactStatus) (publicSecurity : FactStatus) (crime : FactStatus) :
    ((article28.expected encroach damage deface loss culturalRelic publicSecurity crime).firstTrigger = .established ↔ encroach = .established ∨ damage = .established ∨ deface = .established) ∧
      ((article28.expected encroach damage deface loss culturalRelic publicSecurity crime).secondTrigger = .established ↔ (encroach = .established ∨ damage = .established ∨ deface = .established) ∧ loss = .established) ∧
      ((article28.expected encroach damage deface loss culturalRelic publicSecurity crime).thirdTrigger = .established ↔ (encroach = .established ∨ damage = .established ∨ deface = .established) ∧ culturalRelic = .established) ∧
      ((article28.expected encroach damage deface loss culturalRelic publicSecurity crime).fourthTrigger = .established ↔ (encroach = .established ∨ damage = .established ∨ deface = .established) ∧ publicSecurity = .established) ∧
      ((article28.expected encroach damage deface loss culturalRelic publicSecurity crime).fifthTrigger = .established ↔ (encroach = .established ∨ damage = .established ∨ deface = .established) ∧ crime = .established) := by
  simp [article28, factStatus_and_established_iff, factStatus_or_established_iff, or_assoc]

@[legal_model] def article29 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_02_045", "2018-05-01", 29, "1"⟩, "县级以上人民政府有关部门及其工作人员在英雄烈士保护工作中滥用职权、玩忽职守、徇私舞弊的，对直接负责的主管人员和其他直接责任人员，依法给予处分；构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府有关部门及其工作人员在保护工作中滥用职权、玩忽职守或者徇私舞弊任一确立，触发直接负责的主管人员和其他直接责任人员处分；构成犯罪另触发刑事责任。"
     scopeNote := "只核第29条处分与刑事责任两项，依次为第一、第二项结论；滥用职权、玩忽职守、徇私舞弊逐项独立入参，处分档次与罪名刑罚不在本结论内；引文由镜像两分句拼合，各分句均为逐字子串。"
     externalFacts := ["是否为县级以上人民政府有关部门及其工作人员且在英雄烈士保护工作中", "是否滥用职权", "是否玩忽职守", "是否徇私舞弊", "是否构成犯罪"] },
   fun subject abuse dereliction favoritism crime => ⟨(subject.and ((abuse.or dereliction).or favoritism)), ((subject.and ((abuse.or dereliction).or favoritism)).and crime)⟩⟩

theorem article29_established :
    (article29.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article29.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article29_gates :
    (article29.expected .undetermined .undetermined .undetermined .undetermined .undetermined).firstTrigger = .undetermined ∧
      (article29.expected .undetermined .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article29.expected .negated .negated .negated .negated .negated).firstTrigger = .negated ∧
      (article29.expected .negated .negated .negated .negated .negated).secondTrigger = .negated := by
  decide

theorem article29_characterization (subject : FactStatus) (abuse : FactStatus) (dereliction : FactStatus) (favoritism : FactStatus) (crime : FactStatus) :
    ((article29.expected subject abuse dereliction favoritism crime).firstTrigger = .established ↔ subject = .established ∧ (abuse = .established ∨ dereliction = .established ∨ favoritism = .established)) ∧
      ((article29.expected subject abuse dereliction favoritism crime).secondTrigger = .established ↔ subject = .established ∧ (abuse = .established ∨ dereliction = .established ∨ favoritism = .established) ∧ crime = .established) := by
  simp [article29, factStatus_and_established_iff, factStatus_or_established_iff, and_assoc, or_assoc]

end CnLaw.Semantics.Constitutional.HeroesMartyrs.DutiesAndLiability
