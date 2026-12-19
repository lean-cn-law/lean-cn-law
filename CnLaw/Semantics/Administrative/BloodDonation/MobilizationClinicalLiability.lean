import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第3、4、5、6、7、8、12、15、16、17、21、23条 · 动员组织与宣传教育、临床用血合规与奖励、血站与监督责任分流

1997年12月29日通过并公布、1998年10月1日施行（版本键
1998-10-01），全法共24条。原文逐字核对仓库固定镜像的逐条
规范层（CnLawNational.N.Administrative.S032）。

本专题只核十二个条款单元：第3条地方各级人民政府领导与
组织协调；第4条卫生行政部门监督管理与红十字会依法参与
推动；第5条政府宣传教育与新闻媒介公益宣传；第6条六类
主体动员组织与现役军人办法制定主体；第7条发给无偿献血
证书与有关单位可以给予适当补贴；第8条国家鼓励三类主体
率先献血；第12条临床用血包装、储存、运输合规；第15条
提倡指导自身储血、动员互助献血与应急临时采集；第16条
用血计划、合理科学原则与成份输血；第17条鼓励新技术研究
推广与给予奖励的两种读法；第21条血站提供不符合标准血液
的责令改正、限期整顿与行政处分；第23条监督管理玩忽职守
的刑事责任与行政处分分流。既有登记第2、9、10、11、13、
14、18、19、20、22条不重证；第24条施行不在本专题内，
施行条款不另写本地日期比较。

第15条第1款、第16条、第17条引文在仓库固定镜像中无句号
或者分段给出，本专题按镜像原文逐字引用并在各模型范围
说明中写明分段入参。第17条第2款三组并列项以「和」字连接，
析取读法与合取读法在只有部分并列项确立时结论分歧，
本专题并列呈现两种读法交法学复核，不擅自选定。「可以」
只核许可条件成立，不编码为必须；「鼓励」「提倡」「动员」
不编码为义务。

并列主体、并列行为、并列处置逐项独立入参；合取与析取为
强克莱尼语义，任一析取分支确立时析取即确立，未定只在
可能影响结果时传播、不塌陷为否定、也不污染无关结论。
多项结论依次对应各模型结论与范围说明列明的顺序。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.MobilizationClinicalLiability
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


@[legal_model] def article3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 3, "1"⟩, "地方各级人民政府领导本行政区域内的献血工作，统一规划并负责组织、协调有关部门共同做好献血工作。"⟩
     methods := [.literal]
     conclusion := "地方各级人民政府领导本行政区域内的献血工作、统一规划并负责组织协调有关部门共同做好献血工作时，四项要件同时确立才触发本条的领导与组织协调职责。"
     scopeNote := "只核第3条地方各级人民政府领导、统一规划与组织协调职责的触发条件；主体、领导、统一规划、组织协调逐项独立入参，规划与协调的具体内容不在本结论内。"
     externalFacts := ["主体是否为地方各级人民政府", "是否领导本行政区域内的献血工作", "是否统一规划", "是否负责组织、协调有关部门共同做好献血工作"] },
   fun isLocalGovernment leadsWork unifiedPlanning organizesCoordination => (((isLocalGovernment.and leadsWork).and unifiedPlanning).and organizesCoordination)⟩

theorem article3_established :
    article3.expected .established .established .established .established = .established := by
  decide

theorem article3_gates :
    article3.expected .established .established .established .undetermined = .undetermined ∧
      article3.expected .established .established .undetermined .established = .undetermined ∧
      article3.expected .negated .established .established .established = .negated ∧
      article3.expected .established .established .established .negated = .negated := by
  decide

theorem article3_characterization
    (isLocalGovernment leadsWork unifiedPlanning organizesCoordination : FactStatus) :
    article3.expected isLocalGovernment leadsWork unifiedPlanning organizesCoordination = .established ↔
      isLocalGovernment = .established ∧ leadsWork = .established ∧ unifiedPlanning = .established ∧ organizesCoordination = .established := by
  cases isLocalGovernment <;> cases leadsWork <;> cases unifiedPlanning <;> cases organizesCoordination <;> decide


@[legal_model] def article4 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 4, "1"⟩, "县级以上各级人民政府卫生行政部门监督管理献血工作。各级红十字会依法参与、推动献血工作。"⟩
     methods := [.literal]
     conclusion := "主体为县级以上各级人民政府卫生行政部门时触发监督管理献血工作的职责；主体为各级红十字会并依法参与、推动献血工作时触发参与推动职责，两项职责互不替代。"
     scopeNote := "只核第4条两款职责的触发条件，结论依次为卫生行政部门监督管理、红十字会依法参与推动；两类主体与参与、推动逐项独立入参，监督管理的具体方式不在本结论内。"
     externalFacts := ["主体是否为县级以上各级人民政府卫生行政部门", "主体是否为各级红十字会", "是否依法参与献血工作", "是否推动献血工作"] },
   fun isHealthAuthority isRedCross participatesLawfully promotesWork => ⟨isHealthAuthority, ((isRedCross.and participatesLawfully).and promotesWork)⟩⟩

theorem article4_established :
    (article4.expected .established .established .established .established).firstTrigger = .established ∧
      (article4.expected .established .established .established .established).secondTrigger = .established := by
  decide

theorem article4_gates :
    (article4.expected .undetermined .established .established .established).firstTrigger = .undetermined ∧ (article4.expected .undetermined .established .established .established).secondTrigger = .established ∧
      (article4.expected .established .established .undetermined .established).firstTrigger = .established ∧ (article4.expected .established .established .undetermined .established).secondTrigger = .undetermined ∧
      (article4.expected .negated .negated .established .established).firstTrigger = .negated ∧ (article4.expected .negated .negated .established .established).secondTrigger = .negated ∧
      (article4.expected .established .established .established .negated).firstTrigger = .established ∧ (article4.expected .established .established .established .negated).secondTrigger = .negated := by
  decide

theorem article4_characterization
    (isHealthAuthority isRedCross participatesLawfully promotesWork : FactStatus) :
    ((article4.expected isHealthAuthority isRedCross participatesLawfully promotesWork).firstTrigger = .established ∧
      (article4.expected isHealthAuthority isRedCross participatesLawfully promotesWork).secondTrigger = .established) ↔
      isHealthAuthority = .established ∧ (isRedCross = .established ∧ participatesLawfully = .established ∧ promotesWork = .established) := by
  cases isHealthAuthority <;> cases isRedCross <;> cases participatesLawfully <;> cases promotesWork <;> decide


@[legal_model] def article5 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 5, "1"⟩, "各级人民政府采取措施广泛宣传献血的意义，普及献血的科学知识，开展预防和控制经血液途径传播的疾病的教育。新闻媒介应当开展献血的社会公益性宣传。"⟩
     methods := [.literal]
     conclusion := "各级人民政府采取措施广泛宣传献血意义、普及献血科学知识并开展经血液途径传播疾病的预防控制教育时触发政府宣传教育职责；主体为新闻媒介时触发开展献血社会公益性宣传的义务，两项互不替代。"
     scopeNote := "只核第5条两款宣传教育职责的触发条件，结论依次为政府宣传教育、新闻媒介公益宣传；政府三项宣传教育内容与新闻媒介主体逐项独立入参，宣传的具体形式不在本结论内。"
     externalFacts := ["主体是否为各级人民政府", "是否采取措施广泛宣传献血的意义", "是否普及献血的科学知识", "是否开展预防和控制经血液途径传播的疾病的教育", "主体是否为新闻媒介"] },
   fun isGovernment publicizesSignificance popularizesKnowledge diseaseEducation isNewsMedia => ⟨(((isGovernment.and publicizesSignificance).and popularizesKnowledge).and diseaseEducation), isNewsMedia⟩⟩

theorem article5_established :
    (article5.expected .established .established .established .established .established).firstTrigger = .established ∧
      (article5.expected .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article5_gates :
    (article5.expected .established .established .undetermined .established .established).firstTrigger = .undetermined ∧ (article5.expected .established .established .undetermined .established .established).secondTrigger = .established ∧
      (article5.expected .established .established .established .established .undetermined).firstTrigger = .established ∧ (article5.expected .established .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article5.expected .negated .established .established .established .negated).firstTrigger = .negated ∧ (article5.expected .negated .established .established .established .negated).secondTrigger = .negated ∧
      (article5.expected .established .negated .established .established .established).firstTrigger = .negated ∧ (article5.expected .established .negated .established .established .established).secondTrigger = .established := by
  decide

theorem article5_characterization
    (isGovernment publicizesSignificance popularizesKnowledge diseaseEducation isNewsMedia : FactStatus) :
    ((article5.expected isGovernment publicizesSignificance popularizesKnowledge diseaseEducation isNewsMedia).firstTrigger = .established ∧
      (article5.expected isGovernment publicizesSignificance popularizesKnowledge diseaseEducation isNewsMedia).secondTrigger = .established) ↔
      (isGovernment = .established ∧ publicizesSignificance = .established ∧ popularizesKnowledge = .established ∧ diseaseEducation = .established) ∧ isNewsMedia = .established := by
  cases isGovernment <;> cases publicizesSignificance <;> cases popularizesKnowledge <;> cases diseaseEducation <;> cases isNewsMedia <;> decide


@[legal_model] def article6Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 6, "1"⟩, "国家机关、军队、社会团体、企业事业组织、居民委员会、村民委员会，应当动员和组织本单位或者本居住区的适龄公民参加献血。"⟩
     methods := [.literal]
     conclusion := "六类主体中任一类确立，并动员和组织本单位或者本居住区的适龄公民参加献血时，触发第6条第1款的动员组织义务；其余主体类别或者另一动员范围未定不污染已确立的触发。"
     scopeNote := "只核第6条第1款动员组织义务的触发条件；六类主体与本单位、本居住区两个动员范围逐项独立入参，适龄的具体标准与动员组织方式不在本结论内。"
     externalFacts := ["主体是否为国家机关", "主体是否为军队", "主体是否为社会团体", "主体是否为企业事业组织", "主体是否为居民委员会", "主体是否为村民委员会", "是否动员和组织本单位适龄公民参加献血", "是否动员和组织本居住区适龄公民参加献血"] },
   fun isStateOrgan isMilitary isSocialGroup isEnterpriseInstitution isResidentsCommittee isVillagersCommittee mobilizesUnit mobilizesResidence => ((((((isStateOrgan.or isMilitary).or isSocialGroup).or isEnterpriseInstitution).or isResidentsCommittee).or isVillagersCommittee).and (mobilizesUnit.or mobilizesResidence))⟩

theorem article6Para1_established :
    article6Para1.expected .established .negated .negated .negated .negated .negated .established .negated = .established := by
  decide

theorem article6Para1_gates :
    article6Para1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .established .negated = .undetermined ∧
      article6Para1.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined ∧
      article6Para1.expected .negated .negated .negated .negated .negated .negated .established .established = .negated ∧
      article6Para1.expected .established .negated .negated .negated .negated .negated .negated .negated = .negated := by
  decide

theorem article6Para1_characterization
    (isStateOrgan isMilitary isSocialGroup isEnterpriseInstitution isResidentsCommittee isVillagersCommittee mobilizesUnit mobilizesResidence : FactStatus) :
    article6Para1.expected isStateOrgan isMilitary isSocialGroup isEnterpriseInstitution isResidentsCommittee isVillagersCommittee mobilizesUnit mobilizesResidence = .established ↔
      (isStateOrgan = .established ∨ isMilitary = .established ∨ isSocialGroup = .established ∨ isEnterpriseInstitution = .established ∨ isResidentsCommittee = .established ∨ isVillagersCommittee = .established) ∧ (mobilizesUnit = .established ∨ mobilizesResidence = .established) := by
  cases isStateOrgan <;> cases isMilitary <;> cases isSocialGroup <;> cases isEnterpriseInstitution <;> cases isResidentsCommittee <;> cases isVillagersCommittee <;> cases mobilizesUnit <;> cases mobilizesResidence <;> decide


@[legal_model] def article6Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 6, "2"⟩, "现役军人献血的动员和组织办法，由中国人民解放军卫生主管部门制定。"⟩
     methods := [.literal]
     conclusion := "现役军人献血的动员和组织办法由中国人民解放军卫生主管部门制定时，触发本款的办法制定主体条件；两项要件缺一不可。"
     scopeNote := "只核第6条第2款现役军人献血动员和组织办法的制定主体条件；制定主体与办法对象逐项独立入参，办法的具体内容不在本结论内。"
     externalFacts := ["制定主体是否为中国人民解放军卫生主管部门", "办法是否针对现役军人献血的动员和组织"] },
   fun isPlaHealthAuthority concernsActiveService => (isPlaHealthAuthority.and concernsActiveService)⟩

theorem article6Para2_established :
    article6Para2.expected .established .established = .established := by
  decide

theorem article6Para2_gates :
    article6Para2.expected .established .undetermined = .undetermined ∧
      article6Para2.expected .undetermined .established = .undetermined ∧
      article6Para2.expected .negated .established = .negated ∧
      article6Para2.expected .established .negated = .negated := by
  decide

theorem article6Para2_characterization
    (isPlaHealthAuthority concernsActiveService : FactStatus) :
    article6Para2.expected isPlaHealthAuthority concernsActiveService = .established ↔
      isPlaHealthAuthority = .established ∧ concernsActiveService = .established := by
  cases isPlaHealthAuthority <;> cases concernsActiveService <;> decide


@[legal_model] def article7 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 7, "1"⟩, "对献血者，发给国务院卫生行政部门制作的无偿献血证书，有关单位可以给予适当补贴。"⟩
     methods := [.literal]
     conclusion := "对象为献血者时触发发给国务院卫生行政部门制作的无偿献血证书；对象为献血者且有关单位给予补贴时触发可以给予适当补贴的许可条件，两项互不替代，「可以」不编码为必须补贴。"
     scopeNote := "只核第7条发给无偿献血证书与有关单位可以给予适当补贴的触发条件，结论依次为发给证书、可以补贴；献血者、证书制作主体、有关单位逐项独立入参，补贴的数额与形式不在本结论内。"
     externalFacts := ["对象是否为献血者", "证书是否为国务院卫生行政部门制作的无偿献血证书", "给予补贴的主体是否为有关单位"] },
   fun isDonor certificateByStateCouncilAuthority isRelatedUnit => ⟨(isDonor.and certificateByStateCouncilAuthority), (isDonor.and isRelatedUnit)⟩⟩

theorem article7_established :
    (article7.expected .established .established .established).firstTrigger = .established ∧
      (article7.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article7_gates :
    (article7.expected .established .undetermined .established).firstTrigger = .undetermined ∧ (article7.expected .established .undetermined .established).secondTrigger = .established ∧
      (article7.expected .established .established .undetermined).firstTrigger = .established ∧ (article7.expected .established .established .undetermined).secondTrigger = .undetermined ∧
      (article7.expected .negated .established .established).firstTrigger = .negated ∧ (article7.expected .negated .established .established).secondTrigger = .negated ∧
      (article7.expected .established .negated .negated).firstTrigger = .negated ∧ (article7.expected .established .negated .negated).secondTrigger = .negated := by
  decide

theorem article7_characterization
    (isDonor certificateByStateCouncilAuthority isRelatedUnit : FactStatus) :
    ((article7.expected isDonor certificateByStateCouncilAuthority isRelatedUnit).firstTrigger = .established ∧
      (article7.expected isDonor certificateByStateCouncilAuthority isRelatedUnit).secondTrigger = .established) ↔
      (isDonor = .established ∧ certificateByStateCouncilAuthority = .established) ∧ (isDonor = .established ∧ isRelatedUnit = .established) := by
  cases isDonor <;> cases certificateByStateCouncilAuthority <;> cases isRelatedUnit <;> decide


@[legal_model] def article8 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 8, "1"⟩, "国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血，为树立社会新风尚作表率。"⟩
     methods := [.literal]
     conclusion := "国家工作人员、现役军人或者高等学校在校学生率先献血时，落入国家鼓励率先献血、为树立社会新风尚作表率的范围；三类主体任一类确立时即确立，其余主体类别未定不污染，鼓励不编码为必须献血。"
     scopeNote := "只核第8条国家鼓励三类主体率先献血的范围；三类主体与率先献血逐项独立入参，鼓励不编码为献血义务，表率的评价标准不在本结论内。"
     externalFacts := ["主体是否为国家工作人员", "主体是否为现役军人", "主体是否为高等学校在校学生", "是否率先献血"] },
   fun isStateStaff isActiveService isUniversityStudent donatesFirst => (((isStateStaff.or isActiveService).or isUniversityStudent).and donatesFirst)⟩

theorem article8_established :
    article8.expected .negated .established .negated .established = .established := by
  decide

theorem article8_gates :
    article8.expected .undetermined .undetermined .undetermined .established = .undetermined ∧
      article8.expected .established .undetermined .undetermined .undetermined = .undetermined ∧
      article8.expected .negated .negated .negated .established = .negated ∧
      article8.expected .established .negated .negated .negated = .negated := by
  decide

theorem article8_characterization
    (isStateStaff isActiveService isUniversityStudent donatesFirst : FactStatus) :
    article8.expected isStateStaff isActiveService isUniversityStudent donatesFirst = .established ↔
      (isStateStaff = .established ∨ isActiveService = .established ∨ isUniversityStudent = .established) ∧ donatesFirst = .established := by
  cases isStateStaff <;> cases isActiveService <;> cases isUniversityStudent <;> cases donatesFirst <;> decide


@[legal_model] def article12 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 12, "1"⟩, "临床用血的包装、储存、运输，必须符合国家规定的卫生标准和要求。"⟩
     methods := [.literal]
     conclusion := "临床用血的包装、储存、运输均符合国家规定的卫生标准和要求时，三环节同时确立才满足第12条的合规条件；任一环节未定而其余确立时合规结论保留未定，不塌陷为否定。"
     scopeNote := "只核第12条包装、储存、运输三环节符合国家规定卫生标准和要求的合规条件；三环节逐项独立入参，卫生标准和要求的具体内容与违反的责任衔接不在本结论内。"
     externalFacts := ["临床用血的包装是否符合国家规定的卫生标准和要求", "临床用血的储存是否符合国家规定的卫生标准和要求", "临床用血的运输是否符合国家规定的卫生标准和要求"] },
   fun packagingComplies storageComplies transportComplies => ((packagingComplies.and storageComplies).and transportComplies)⟩

theorem article12_established :
    article12.expected .established .established .established = .established := by
  decide

theorem article12_gates :
    article12.expected .established .established .undetermined = .undetermined ∧
      article12.expected .undetermined .established .established = .undetermined ∧
      article12.expected .negated .established .established = .negated ∧
      article12.expected .established .established .negated = .negated := by
  decide

theorem article12_characterization
    (packagingComplies storageComplies transportComplies : FactStatus) :
    article12.expected packagingComplies storageComplies transportComplies = .established ↔
      packagingComplies = .established ∧ storageComplies = .established ∧ transportComplies = .established := by
  cases packagingComplies <;> cases storageComplies <;> cases transportComplies <;> decide


@[legal_model] def article15Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 15, "1"⟩, "为保障公民临床急救用血的需要，国家提倡并指导择期手术的患者自身储血，动员家庭、亲友、所在单位以及社会互助献血"⟩
     methods := [.literal]
     conclusion := "择期手术的患者自身储血时落入国家提倡并指导自身储血的范围；家庭、亲友、所在单位或者社会互助献血任一项确立时落入动员互助献血的范围，两项互不替代，提倡与动员不编码为必须储血或者必须互助献血。"
     scopeNote := "只核第15条第1款提倡指导择期手术患者自身储血与动员互助献血的范围，结论依次为自身储血、互助献血；患者与自身储血、家庭、亲友、所在单位、社会四类互助来源逐项独立入参，临床急救用血需要的认定不在本结论内。引文在仓库固定镜像中止于「互助献血」无句号。"
     externalFacts := ["对象是否为择期手术的患者", "是否为患者自身储血", "是否家庭互助献血", "是否亲友互助献血", "是否所在单位互助献血", "是否社会互助献血"] },
   fun isElectiveSurgeryPatient selfStorage familyHelps relativesFriendsHelp unitHelps societyHelps => ⟨(isElectiveSurgeryPatient.and selfStorage), (((familyHelps.or relativesFriendsHelp).or unitHelps).or societyHelps)⟩⟩

theorem article15Para1_established :
    (article15Para1.expected .established .established .negated .negated .negated .established).firstTrigger = .established ∧
      (article15Para1.expected .established .established .negated .negated .negated .established).secondTrigger = .established := by
  decide

theorem article15Para1_gates :
    (article15Para1.expected .established .undetermined .established .negated .negated .negated).firstTrigger = .undetermined ∧ (article15Para1.expected .established .undetermined .established .negated .negated .negated).secondTrigger = .established ∧
      (article15Para1.expected .established .established .undetermined .undetermined .undetermined .undetermined).firstTrigger = .established ∧ (article15Para1.expected .established .established .undetermined .undetermined .undetermined .undetermined).secondTrigger = .undetermined ∧
      (article15Para1.expected .negated .established .negated .negated .negated .negated).firstTrigger = .negated ∧ (article15Para1.expected .negated .established .negated .negated .negated .negated).secondTrigger = .negated ∧
      (article15Para1.expected .established .negated .negated .established .negated .negated).firstTrigger = .negated ∧ (article15Para1.expected .established .negated .negated .established .negated .negated).secondTrigger = .established := by
  decide

theorem article15Para1_characterization
    (isElectiveSurgeryPatient selfStorage familyHelps relativesFriendsHelp unitHelps societyHelps : FactStatus) :
    ((article15Para1.expected isElectiveSurgeryPatient selfStorage familyHelps relativesFriendsHelp unitHelps societyHelps).firstTrigger = .established ∧
      (article15Para1.expected isElectiveSurgeryPatient selfStorage familyHelps relativesFriendsHelp unitHelps societyHelps).secondTrigger = .established) ↔
      (isElectiveSurgeryPatient = .established ∧ selfStorage = .established) ∧ (familyHelps = .established ∨ relativesFriendsHelp = .established ∨ unitHelps = .established ∨ societyHelps = .established) := by
  cases isElectiveSurgeryPatient <;> cases selfStorage <;> cases familyHelps <;> cases relativesFriendsHelp <;> cases unitHelps <;> cases societyHelps <;> decide


@[legal_model] def article15Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 15, "2"⟩, "为保证应急用血，医疗机构可以临时采集血液"⟩
     methods := [.literal]
     conclusion := "为保证应急用血时，医疗机构触发可以临时采集血液的许可条件；医疗机构依照本法规定确保采血用血安全时触发安全保障义务，两项互不替代，「可以」不编码为必须临时采集。"
     scopeNote := "只核第15条第2款应急用血临时采集的许可与安全保障义务，结论依次为可以临时采集、确保采血用血安全；应急需要、医疗机构主体、确保安全逐项独立入参，应急的认定标准不在本结论内。引文在仓库固定镜像中分两段给出，本专题引第一段、安全义务按第二段「但应当依照本法规定，确保采血用血安全」入参。"
     externalFacts := ["是否为保证应急用血", "主体是否为医疗机构", "是否依照本法规定确保采血用血安全"] },
   fun emergencyNeed isMedicalInstitution ensuresSafety => ⟨((emergencyNeed.and isMedicalInstitution)), (isMedicalInstitution.and ensuresSafety)⟩⟩

theorem article15Para2_established :
    (article15Para2.expected .established .established .established).firstTrigger = .established ∧
      (article15Para2.expected .established .established .established).secondTrigger = .established := by
  decide

theorem article15Para2_gates :
    (article15Para2.expected .undetermined .established .established).firstTrigger = .undetermined ∧ (article15Para2.expected .undetermined .established .established).secondTrigger = .established ∧
      (article15Para2.expected .established .established .undetermined).firstTrigger = .established ∧ (article15Para2.expected .established .established .undetermined).secondTrigger = .undetermined ∧
      (article15Para2.expected .negated .established .established).firstTrigger = .negated ∧ (article15Para2.expected .negated .established .established).secondTrigger = .established ∧
      (article15Para2.expected .established .negated .established).firstTrigger = .negated ∧ (article15Para2.expected .established .negated .established).secondTrigger = .negated := by
  decide

theorem article15Para2_characterization
    (emergencyNeed isMedicalInstitution ensuresSafety : FactStatus) :
    ((article15Para2.expected emergencyNeed isMedicalInstitution ensuresSafety).firstTrigger = .established ∧
      (article15Para2.expected emergencyNeed isMedicalInstitution ensuresSafety).secondTrigger = .established) ↔
      (emergencyNeed = .established ∧ isMedicalInstitution = .established) ∧ (isMedicalInstitution = .established ∧ ensuresSafety = .established) := by
  cases emergencyNeed <;> cases isMedicalInstitution <;> cases ensuresSafety <;> decide


@[legal_model] def article16 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 16, "1"⟩, "医疗机构临床用血应当制定用血计划，遵循合理、科学的原则"⟩
     methods := [.literal]
     conclusion := "医疗机构临床用血制定用血计划并遵循合理、科学原则时满足第16条第1款的计划与原则条件；积极推行按血液成份针对医疗实际需要输血且具体管理办法由国务院卫生行政部门制定时满足第2款条件，两项互不替代。"
     scopeNote := "只核第16条两款的触发条件，结论依次为制定用血计划并遵循合理科学原则、积极推行成份输血且管理办法由国务院卫生行政部门制定；主体、计划、合理、科学、成份输血、办法制定主体逐项独立入参，计划与办法的具体内容不在本结论内。引文在仓库固定镜像中第1款止于「原则」无句号，第2款按「医疗机构应当积极推行按血液成份针对医疗实际需要输血」「具体管理办法由国务院卫生行政部门制定」两段入参。"
     externalFacts := ["主体是否为医疗机构", "临床用血是否制定用血计划", "是否遵循合理原则", "是否遵循科学原则", "是否积极推行按血液成份针对医疗实际需要输血", "具体管理办法是否由国务院卫生行政部门制定"] },
   fun isMedicalInstitution hasBloodUsePlan reasonable scientific promotesComponentTransfusion measuresByStateCouncilAuthority => ⟨(((isMedicalInstitution.and hasBloodUsePlan).and reasonable).and scientific), (promotesComponentTransfusion.and measuresByStateCouncilAuthority)⟩⟩

theorem article16_established :
    (article16.expected .established .established .established .established .established .established).firstTrigger = .established ∧
      (article16.expected .established .established .established .established .established .established).secondTrigger = .established := by
  decide

theorem article16_gates :
    (article16.expected .established .established .undetermined .established .established .established).firstTrigger = .undetermined ∧ (article16.expected .established .established .undetermined .established .established .established).secondTrigger = .established ∧
      (article16.expected .established .established .established .established .established .undetermined).firstTrigger = .established ∧ (article16.expected .established .established .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article16.expected .negated .established .established .established .negated .established).firstTrigger = .negated ∧ (article16.expected .negated .established .established .established .negated .established).secondTrigger = .negated ∧
      (article16.expected .established .negated .established .established .established .negated).firstTrigger = .negated ∧ (article16.expected .established .negated .established .established .established .negated).secondTrigger = .negated := by
  decide

theorem article16_characterization
    (isMedicalInstitution hasBloodUsePlan reasonable scientific promotesComponentTransfusion measuresByStateCouncilAuthority : FactStatus) :
    ((article16.expected isMedicalInstitution hasBloodUsePlan reasonable scientific promotesComponentTransfusion measuresByStateCouncilAuthority).firstTrigger = .established ∧
      (article16.expected isMedicalInstitution hasBloodUsePlan reasonable scientific promotesComponentTransfusion measuresByStateCouncilAuthority).secondTrigger = .established) ↔
      (isMedicalInstitution = .established ∧ hasBloodUsePlan = .established ∧ reasonable = .established ∧ scientific = .established) ∧ (promotesComponentTransfusion = .established ∧ measuresByStateCouncilAuthority = .established) := by
  cases isMedicalInstitution <;> cases hasBloodUsePlan <;> cases reasonable <;> cases scientific <;> cases promotesComponentTransfusion <;> cases measuresByStateCouncilAuthority <;> decide


@[legal_model] def article17Para1 :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 17, "1"⟩, "国家鼓励临床用血新技术的研究和推广"⟩
     methods := [.literal]
     conclusion := "临床用血新技术的研究和推广同时确立时，落入国家鼓励的范围；只确立研究或者只确立推广时不满足「研究和推广」的合取表述，鼓励不编码为必须研究或者必须推广。"
     scopeNote := "只核第17条第1款国家鼓励临床用血新技术研究和推广的范围；研究与推广逐项独立入参并按引文「和」字合取，鼓励不编码为义务，新技术的认定不在本结论内。引文在仓库固定镜像中无句号。"
     externalFacts := ["是否为临床用血新技术的研究", "是否为临床用血新技术的推广"] },
   fun newTechnologyResearch newTechnologyPromotion => (newTechnologyResearch.and newTechnologyPromotion)⟩

theorem article17Para1_established :
    article17Para1.expected .established .established = .established := by
  decide

theorem article17Para1_gates :
    article17Para1.expected .established .undetermined = .undetermined ∧
      article17Para1.expected .undetermined .established = .undetermined ∧
      article17Para1.expected .negated .established = .negated ∧
      article17Para1.expected .established .negated = .negated := by
  decide

theorem article17Para1_characterization
    (newTechnologyResearch newTechnologyPromotion : FactStatus) :
    article17Para1.expected newTechnologyResearch newTechnologyPromotion = .established ↔
      newTechnologyResearch = .established ∧ newTechnologyPromotion = .established := by
  cases newTechnologyResearch <;> cases newTechnologyPromotion <;> decide


@[legal_model] def article17Para2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 17, "2"⟩, "各级人民政府和红十字会对积极参加献血和在献血工作中做出显著成绩的单位和个人，给予奖励"⟩
     methods := [.literal]
     conclusion := "奖励主体、受奖事由与受奖对象三组并列项按析取读法任一项确立时触发给予奖励；按引文「和」字合取读法则三组各项须同时确立才触发。两种读法在只有部分并列项确立时结论分歧，本专题并列呈现交法学复核，不擅自选定。"
     scopeNote := "只核第17条第2款给予奖励的触发条件，结论依次为并列项析取读法、引文「和」字合取读法；各级人民政府、红十字会、积极参加献血、显著成绩、单位、个人逐项独立入参，奖励的种类与标准不在本结论内。引文在仓库固定镜像中无句号。"
     externalFacts := ["奖励主体是否为各级人民政府", "奖励主体是否为红十字会", "是否积极参加献血", "是否在献血工作中做出显著成绩", "对象是否为单位", "对象是否为个人"] },
   fun isGovernment isRedCross activeDonation outstandingAchievement isUnit isIndividual => ⟨(((isGovernment.or isRedCross).and (activeDonation.or outstandingAchievement)).and (isUnit.or isIndividual)), (((isGovernment.and isRedCross).and (activeDonation.and outstandingAchievement)).and (isUnit.and isIndividual))⟩⟩

theorem article17Para2_established :
    (article17Para2.expected .established .negated .established .negated .established .negated).firstTrigger = .established ∧
      (article17Para2.expected .established .negated .established .negated .established .negated).secondTrigger = .negated := by
  decide

theorem article17Para2_gates :
    (article17Para2.expected .established .negated .established .negated .established .negated).firstTrigger = .established ∧ (article17Para2.expected .established .negated .established .negated .established .negated).secondTrigger = .negated ∧
      (article17Para2.expected .established .established .established .established .established .established).firstTrigger = .established ∧ (article17Para2.expected .established .established .established .established .established .established).secondTrigger = .established ∧
      (article17Para2.expected .undetermined .undetermined .established .negated .established .negated).firstTrigger = .undetermined ∧ (article17Para2.expected .undetermined .undetermined .established .negated .established .negated).secondTrigger = .negated ∧
      (article17Para2.expected .negated .negated .established .established .established .established).firstTrigger = .negated ∧ (article17Para2.expected .negated .negated .established .established .established .established).secondTrigger = .negated := by
  decide

theorem article17Para2_characterization
    (isGovernment isRedCross activeDonation outstandingAchievement isUnit isIndividual : FactStatus) :
    ((article17Para2.expected isGovernment isRedCross activeDonation outstandingAchievement isUnit isIndividual).firstTrigger = .established ∧
      (article17Para2.expected isGovernment isRedCross activeDonation outstandingAchievement isUnit isIndividual).secondTrigger = .established) ↔
      (((isGovernment = .established ∨ isRedCross = .established) ∧ (activeDonation = .established ∨ outstandingAchievement = .established) ∧ (isUnit = .established ∨ isIndividual = .established)) ∧ ((isGovernment = .established ∧ isRedCross = .established) ∧ (activeDonation = .established ∧ outstandingAchievement = .established) ∧ (isUnit = .established ∧ isIndividual = .established))) := by
  cases isGovernment <;> cases isRedCross <;> cases activeDonation <;> cases outstandingAchievement <;> cases isUnit <;> cases isIndividual <;> decide


@[legal_model] def article21 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → TriggerTriple) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 21, "1"⟩, "血站违反本法的规定，向医疗机构提供不符合国家规定标准的血液；由县级以上人民政府卫生行政部门责令改正；情节严重，造成经血液途径传播的疾病传播或者有传播严重危险的，限期整顿；对直接负责的主管人员和其他直接责任人员，依法给予行政处分。"⟩
     methods := [.literal]
     conclusion := "血站违反本法规定向医疗机构提供不符合国家规定标准的血液时，触发县级以上人民政府卫生行政部门责令改正，并触发对直接负责的主管人员和其他直接责任人员依法给予行政处分；在此基础上情节严重并造成经血液途径传播的疾病传播或者有传播严重危险时，另触发限期整顿。情节严重未定时责令改正与处分不被污染、限期整顿保留未定。"
     scopeNote := "只核第21条责令改正、限期整顿与行政处分的触发条件，结论依次为责令改正、限期整顿、行政处分；血站主体、违反本法、提供不符合标准血液、情节严重、造成传播、传播严重危险逐项独立入参，处分的档次与整顿期限不在本结论内。引文按仓库固定镜像三段以分号连接逐字核对。"
     externalFacts := ["主体是否为血站", "是否违反本法的规定", "是否向医疗机构提供不符合国家规定标准的血液", "是否情节严重", "是否造成经血液途径传播的疾病传播", "是否有传播严重危险"] },
   fun isBloodStation violatesLaw providesSubstandardBlood seriousCircumstances causedSpread seriousDanger => ⟨((isBloodStation.and violatesLaw).and providesSubstandardBlood), ((((isBloodStation.and violatesLaw).and providesSubstandardBlood).and seriousCircumstances).and (causedSpread.or seriousDanger)), ((isBloodStation.and violatesLaw).and providesSubstandardBlood)⟩⟩

theorem article21_established :
    (article21.expected .established .established .established .negated .negated .negated).firstTrigger = .established ∧
      (article21.expected .established .established .established .negated .negated .negated).secondTrigger = .negated ∧
      (article21.expected .established .established .established .negated .negated .negated).thirdTrigger = .established := by
  decide

theorem article21_gates :
    (article21.expected .established .established .established .undetermined .established .negated).firstTrigger = .established ∧ (article21.expected .established .established .established .undetermined .established .negated).secondTrigger = .undetermined ∧ (article21.expected .established .established .established .undetermined .established .negated).thirdTrigger = .established ∧
      (article21.expected .established .established .established .established .undetermined .undetermined).firstTrigger = .established ∧ (article21.expected .established .established .established .established .undetermined .undetermined).secondTrigger = .undetermined ∧ (article21.expected .established .established .established .established .undetermined .undetermined).thirdTrigger = .established ∧
      (article21.expected .negated .established .established .established .established .negated).firstTrigger = .negated ∧ (article21.expected .negated .established .established .established .established .negated).secondTrigger = .negated ∧ (article21.expected .negated .established .established .established .established .negated).thirdTrigger = .negated ∧
      (article21.expected .established .established .negated .established .established .established).firstTrigger = .negated ∧ (article21.expected .established .established .negated .established .established .established).secondTrigger = .negated ∧ (article21.expected .established .established .negated .established .established .established).thirdTrigger = .negated := by
  decide

theorem article21_characterization
    (isBloodStation violatesLaw providesSubstandardBlood seriousCircumstances causedSpread seriousDanger : FactStatus) :
    ((article21.expected isBloodStation violatesLaw providesSubstandardBlood seriousCircumstances causedSpread seriousDanger).firstTrigger = .established ∧
      (article21.expected isBloodStation violatesLaw providesSubstandardBlood seriousCircumstances causedSpread seriousDanger).secondTrigger = .established ∧
      (article21.expected isBloodStation violatesLaw providesSubstandardBlood seriousCircumstances causedSpread seriousDanger).thirdTrigger = .established) ↔
      ((isBloodStation = .established ∧ violatesLaw = .established ∧ providesSubstandardBlood = .established) ∧ ((isBloodStation = .established ∧ violatesLaw = .established ∧ providesSubstandardBlood = .established ∧ seriousCircumstances = .established) ∧ (causedSpread = .established ∨ seriousDanger = .established)) ∧ (isBloodStation = .established ∧ violatesLaw = .established ∧ providesSubstandardBlood = .established)) := by
  cases isBloodStation <;> cases violatesLaw <;> cases providesSubstandardBlood <;> cases seriousCircumstances <;> cases causedSpread <;> cases seriousDanger <;> decide


@[legal_model] def article23 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → TriggerPair) :=
  ⟨{ source := ⟨⟨.registered "cn_04_032", "1998-10-01", 23, "1"⟩, "卫生行政部门及其工作人员在献血、用血的监督管理工作中，玩忽职守，造成严重后果，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"⟩
     methods := [.literal]
     conclusion := "卫生行政部门及其工作人员在献血、用血监督管理工作中玩忽职守、造成严重后果并构成犯罪时触发依法追究刑事责任；尚不构成犯罪时触发依法给予行政处分。构成犯罪未定时两路均保留未定，不塌陷为任一路的否定。"
     scopeNote := "只核第23条刑事责任与行政处分的分流触发，结论依次为依法追究刑事责任、依法给予行政处分；主体、玩忽职守、严重后果、构成犯罪逐项独立入参，罪名刑罚与处分档次不在本结论内。引文按仓库固定镜像两段以分号连接逐字核对。"
     externalFacts := ["主体是否为卫生行政部门及其工作人员", "是否在献血、用血的监督管理工作中玩忽职守", "是否造成严重后果", "是否构成犯罪"] },
   fun isHealthAuthorityOrStaff neglectOfDuty seriousConsequences constitutesCrime => ⟨(((isHealthAuthorityOrStaff.and neglectOfDuty).and seriousConsequences).and constitutesCrime), (((isHealthAuthorityOrStaff.and neglectOfDuty).and seriousConsequences).and constitutesCrime.not)⟩⟩

theorem article23_established :
    (article23.expected .established .established .established .established).firstTrigger = .established ∧
      (article23.expected .established .established .established .established).secondTrigger = .negated := by
  decide

theorem article23_gates :
    (article23.expected .established .established .established .undetermined).firstTrigger = .undetermined ∧ (article23.expected .established .established .established .undetermined).secondTrigger = .undetermined ∧
      (article23.expected .established .established .established .negated).firstTrigger = .negated ∧ (article23.expected .established .established .established .negated).secondTrigger = .established ∧
      (article23.expected .negated .established .established .established).firstTrigger = .negated ∧ (article23.expected .negated .established .established .established).secondTrigger = .negated ∧
      (article23.expected .established .established .undetermined .established).firstTrigger = .undetermined ∧ (article23.expected .established .established .undetermined .established).secondTrigger = .negated := by
  decide

theorem article23_characterization
    (isHealthAuthorityOrStaff neglectOfDuty seriousConsequences constitutesCrime : FactStatus) :
    ((article23.expected isHealthAuthorityOrStaff neglectOfDuty seriousConsequences constitutesCrime).firstTrigger = .established ∧
      (article23.expected isHealthAuthorityOrStaff neglectOfDuty seriousConsequences constitutesCrime).secondTrigger = .established) ↔
      ((isHealthAuthorityOrStaff = .established ∧ neglectOfDuty = .established ∧ seriousConsequences = .established ∧ constitutesCrime = .established) ∧ (isHealthAuthorityOrStaff = .established ∧ neglectOfDuty = .established ∧ seriousConsequences = .established ∧ constitutesCrime = .negated)) := by
  cases isHealthAuthorityOrStaff <;> cases neglectOfDuty <;> cases seriousConsequences <;> cases constitutesCrime <;> decide


end CnLaw.Semantics.Administrative.BloodDonation.MobilizationClinicalLiability
