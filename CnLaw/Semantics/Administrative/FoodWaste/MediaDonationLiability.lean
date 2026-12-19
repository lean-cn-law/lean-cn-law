import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反食品浪费法》第22至27、30、31条 · 媒体监督、捐赠对接、源头减量、支持政策、举报与广播音视频责任

2021年4月29日通过、公布并施行文本（版本键
2021-04-29），全法共32条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S074）。
主干既有登记第8、28、29条不触碰；本专题接续其
未覆盖的第22至27、30、31条。第32条施行条款按
仓库统一效力事件机制处理，本专题不另写本地日期
比较，待共享效力事件登记覆盖 cn_04_074 后绑定，
故不在本专题范围内。第30条引文半角逗号照录镜像；第27条引文为镜像两句拼接、各句均为镜像子串。

本专题只核上述八条：第22条新闻媒体宣传监督、禁止
制作发布传播浪费食品节目或者音视频信息与网络音
视频服务提供者停止传输、停止提供信息服务；第23条
捐赠需求对接机制与网络信息服务提供者搭建平台
许可；第24条厨余垃圾源头减量义务；第25条营养
监测普及与科学饮食习惯；第26条支持科学研究技术
开发、政府采购与税收政策；第27条举报权利与及时
依法处理；第30条责令改正警告、一万元以上十万元
以下罚款与可以暂停整顿；第31条地方制定具体办法
主体范围。并列主体、行为与处置逐项独立入参；合取
与析取为强克莱尼语义，任一析取分支确立时析取即
确立，未定只在可能影响结果时传播、不塌陷为否定、
也不污染无关结论。或者关系不建模为同时必然发生，
可以系裁量许可、不建模为必然。罚款以整数分入参，
恰一万元与恰十万元在内。结论字段依次为第一至
第四项义务、许可、禁止或者触发状态，未设该项者
记为否定；否定只表示本条该项未触发，不表示其他
条文无相应义务或者许可，见各模型范围说明。
-/

namespace CnLaw.Semantics.Administrative.FoodWaste.MediaDonationLiability
open CnLaw CnLaw.Organization

/-- 媒体监督、捐赠对接与广播音视频责任结论：第一至第四项义务、许可、禁止或者触发状态；未设该项者记为否定。 -/
@[legal_model] structure MediaDonationLiabilityOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def article22Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 22, "1"⟩, "新闻媒体应当开展反食品浪费法律、法规以及相关标准和知识的公益宣传，报道先进典型，曝光浪费现象，引导公众树立正确饮食消费观念，对食品浪费行为进行舆论监督。有关反食品浪费的宣传报道应当真实、公正。"⟩
     methods := [.literal]
     conclusion := "新闻媒体应当开展反食品浪费法律、法规以及相关标准和知识的公益宣传，报道先进典型，曝光浪费现象，引导公众树立正确饮食消费观念，对食品浪费行为进行舆论监督。有关反食品浪费的宣传报道应当真实、公正。"
     scopeNote := "只核第22条第1款新闻媒体宣传监督与报道真实公正：第一项为公益宣传、报道先进典型、曝光浪费现象、引导公众树立正确饮食消费观念、舆论监督、报道真实与公正的合取，第二项为前五项宣传监督事项的合取，第三项为报道真实与公正的合取，第四项为公益宣传本身；并列事项逐项独立入参。"
     externalFacts := ["新闻媒体是否开展反食品浪费公益宣传", "是否报道先进典型", "是否曝光浪费现象", "是否引导公众树立正确饮食消费观念", "是否对食品浪费行为进行舆论监督", "有关宣传报道是否真实", "有关宣传报道是否公正"] },
   fun publicity reportsTypical exposesWaste guidesConcept supervision truthful impartial => ⟨((((((publicity.and reportsTypical).and exposesWaste).and guidesConcept).and supervision).and truthful).and impartial), ((((publicity.and reportsTypical).and exposesWaste).and guidesConcept).and supervision), (truthful.and impartial), publicity⟩⟩

theorem article22Paragraph1_established :
    article22Paragraph1.expected .established .established .established .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article22Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article22Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article22Paragraph1_gates :
    (article22Paragraph1.expected .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article22Paragraph1.expected .negated .negated .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article22Paragraph1_characterization (publicity : FactStatus) (reportsTypical : FactStatus) (exposesWaste : FactStatus) (guidesConcept : FactStatus) (supervision : FactStatus) (truthful : FactStatus) (impartial : FactStatus) :
    (article22Paragraph1.expected publicity reportsTypical exposesWaste guidesConcept supervision truthful impartial).first = ((((((publicity.and reportsTypical).and exposesWaste).and guidesConcept).and supervision).and truthful).and impartial) :=
  rfl

@[legal_model] def article22Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 22, "2"⟩, "禁止制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息。"⟩
     methods := [.literal]
     conclusion := "禁止制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息。"
     scopeNote := "只核第22条第2款禁止制作发布传播浪费食品节目或者音视频信息：第一项为制作、发布、传播任一行为与内容宣扬量大多吃暴饮暴食等浪费食品的合取，第二项为制作或者发布与该内容的合取，第三项为传播与该内容的合取，第四项为内容本身；制作、发布、传播并列独立入参，等字开放列举不穷尽，内容认定为外部事实。"
     externalFacts := ["是否制作相关节目或者音视频信息", "是否发布相关节目或者音视频信息", "是否传播相关节目或者音视频信息", "内容是否宣扬量大多吃、暴饮暴食等浪费食品"] },
   fun makes publishes spreads wastefulContent => ⟨(((makes.or publishes).or spreads).and wastefulContent), ((makes.or publishes).and wastefulContent), (spreads.and wastefulContent), wastefulContent⟩⟩

theorem article22Paragraph2_established :
    article22Paragraph2.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article22Paragraph2.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article22Paragraph2.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article22Paragraph2_gates :
    (article22Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article22Paragraph2.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article22Paragraph2_characterization (makes : FactStatus) (publishes : FactStatus) (spreads : FactStatus) (wastefulContent : FactStatus) :
    (article22Paragraph2.expected makes publishes spreads wastefulContent).first = (((makes.or publishes).or spreads).and wastefulContent) :=
  rfl

@[legal_model] def article22Paragraph3 :
    LegalModel (FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 22, "3"⟩, "网络音视频服务提供者发现用户有违反前款规定行为的，应当立即停止传输相关信息；情节严重的，应当停止提供信息服务。"⟩
     methods := [.literal]
     conclusion := "网络音视频服务提供者发现用户有违反前款规定行为的，应当立即停止传输相关信息；情节严重的，应当停止提供信息服务。"
     scopeNote := "只核第22条第3款网络音视频服务提供者处置：第一项为发现用户有违反前款规定行为对应的立即停止传输触发，第二项为该发现与情节严重的合取对应的停止提供信息服务触发，第三项为情节严重本身；情节严重未定不污染立即停止传输触发。"
     externalFacts := ["网络音视频服务提供者是否发现用户有违反前款规定行为", "情节是否严重"] },
   fun userViolationFound seriousCircumstances => ⟨userViolationFound, (userViolationFound.and seriousCircumstances), seriousCircumstances, .negated⟩⟩

theorem article22Paragraph3_established :
    article22Paragraph3.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article22Paragraph3.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article22Paragraph3.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article22Paragraph3_gates :
    (article22Paragraph3.expected .undetermined .undetermined).first = .undetermined ∧
    (article22Paragraph3.expected .negated .negated).first = .negated := by
  decide

theorem article22Paragraph3_characterization (userViolationFound : FactStatus) (seriousCircumstances : FactStatus) :
    (article22Paragraph3.expected userViolationFound seriousCircumstances).first = userViolationFound :=
  rfl

@[legal_model] def article23Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 23, "1"⟩, "县级以上地方人民政府民政、市场监督管理部门等建立捐赠需求对接机制，引导食品生产经营者等在保证食品安全的前提下向有关社会组织、福利机构、救助机构等组织或者个人捐赠食品。有关组织根据需要，及时接收、分发食品。"⟩
     methods := [.literal]
     conclusion := "县级以上地方人民政府民政、市场监督管理部门等建立捐赠需求对接机制，引导食品生产经营者等在保证食品安全的前提下向有关社会组织、福利机构、救助机构等组织或者个人捐赠食品。有关组织根据需要，及时接收、分发食品。"
     scopeNote := "只核第23条第1款捐赠需求对接机制、引导捐赠、食品安全前提与及时接收分发：第一项为建立机制、引导捐赠、保证食品安全与及时接收分发的合取，第二项为建立机制与引导捐赠的合取，第三项为保证食品安全本身，第四项为及时接收分发本身；等字开放列举不穷尽，部门与受赠对象认定为外部事实。"
     externalFacts := ["是否建立捐赠需求对接机制", "是否引导食品生产经营者等捐赠食品", "是否保证食品安全", "有关组织是否根据需要及时接收、分发食品"] },
   fun mechanismEstablished guidesDonation foodSafetyEnsured timelyReceiveDistribute => ⟨(((mechanismEstablished.and guidesDonation).and foodSafetyEnsured).and timelyReceiveDistribute), (mechanismEstablished.and guidesDonation), foodSafetyEnsured, timelyReceiveDistribute⟩⟩

theorem article23Paragraph1_established :
    article23Paragraph1.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article23Paragraph1.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article23Paragraph1.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article23Paragraph1_gates :
    (article23Paragraph1.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article23Paragraph1.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article23Paragraph1_characterization (mechanismEstablished : FactStatus) (guidesDonation : FactStatus) (foodSafetyEnsured : FactStatus) (timelyReceiveDistribute : FactStatus) :
    (article23Paragraph1.expected mechanismEstablished guidesDonation foodSafetyEnsured timelyReceiveDistribute).first = (((mechanismEstablished.and guidesDonation).and foodSafetyEnsured).and timelyReceiveDistribute) :=
  rfl

@[legal_model] def article23Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 23, "2"⟩, "网络信息服务提供者可以搭建平台，为食品捐赠等提供服务。"⟩
     methods := [.literal]
     conclusion := "网络信息服务提供者可以搭建平台，为食品捐赠等提供服务。"
     scopeNote := "只核第23条第2款网络信息服务提供者搭建平台许可：第一项为主体为网络信息服务提供者本身的许可门控，第二项为搭建平台与为食品捐赠等提供服务的合取，第三项、第四项分别为搭建平台与提供服务本身；可以系裁量许可、不建模为必然搭建，等字开放列举不穷尽。"
     externalFacts := ["主体是否为网络信息服务提供者", "是否搭建平台", "是否为食品捐赠等提供服务"] },
   fun isNetworkProvider platformBuilt providesDonationService => ⟨isNetworkProvider, (platformBuilt.and providesDonationService), platformBuilt, providesDonationService⟩⟩

theorem article23Paragraph2_established :
    article23Paragraph2.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article23Paragraph2.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article23Paragraph2.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article23Paragraph2_gates :
    (article23Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article23Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article23Paragraph2_characterization (isNetworkProvider : FactStatus) (platformBuilt : FactStatus) (providesDonationService : FactStatus) :
    (article23Paragraph2.expected isNetworkProvider platformBuilt providesDonationService).first = isNetworkProvider :=
  rfl

@[legal_model] def article24 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 24, "1"⟩, "产生厨余垃圾的单位、家庭和个人应当依法履行厨余垃圾源头减量义务。"⟩
     methods := [.literal]
     conclusion := "产生厨余垃圾的单位、家庭和个人应当依法履行厨余垃圾源头减量义务。"
     scopeNote := "只核第24条厨余垃圾源头减量义务：第一项为产生厨余垃圾的主体类别与依法履行源头减量义务的合取，第二项为单位、家庭、个人任一主体类别，第三项为依法履行源头减量义务本身；三类主体并列独立入参。"
     externalFacts := ["主体是否为产生厨余垃圾的单位", "主体是否为产生厨余垃圾的家庭", "主体是否为产生厨余垃圾的个人", "是否依法履行厨余垃圾源头减量义务"] },
   fun isUnit isHousehold isIndividual fulfillsReductionDuty => ⟨(((isUnit.or isHousehold).or isIndividual).and fulfillsReductionDuty), ((isUnit.or isHousehold).or isIndividual), fulfillsReductionDuty, .negated⟩⟩

theorem article24_established :
    article24.expected .established .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article24.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article24.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article24_gates :
    (article24.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article24.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article24_characterization (isUnit : FactStatus) (isHousehold : FactStatus) (isIndividual : FactStatus) (fulfillsReductionDuty : FactStatus) :
    (article24.expected isUnit isHousehold isIndividual fulfillsReductionDuty).first = (((isUnit.or isHousehold).or isIndividual).and fulfillsReductionDuty) :=
  rfl

@[legal_model] def article25 :
    LegalModel (FactStatus → FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 25, "1"⟩, "国家组织开展营养状况监测、营养知识普及，引导公民形成科学的饮食习惯，减少不健康饮食引起的疾病风险。"⟩
     methods := [.literal]
     conclusion := "国家组织开展营养状况监测、营养知识普及，引导公民形成科学的饮食习惯，减少不健康饮食引起的疾病风险。"
     scopeNote := "只核第25条营养监测普及与引导科学饮食习惯：第一项为组织开展营养状况监测、营养知识普及与引导公民形成科学饮食习惯的合取，第二项为监测与普及的合取，第三项为引导科学饮食习惯本身；减少疾病风险为目的表述、不建模为结果保证。"
     externalFacts := ["国家是否组织开展营养状况监测", "国家是否组织开展营养知识普及", "是否引导公民形成科学的饮食习惯"] },
   fun nutritionMonitoring nutritionPopularization guidesHealthyDiet => ⟨((nutritionMonitoring.and nutritionPopularization).and guidesHealthyDiet), (nutritionMonitoring.and nutritionPopularization), guidesHealthyDiet, .negated⟩⟩

theorem article25_established :
    article25.expected .established .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article25.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article25.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article25_gates :
    (article25.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article25.expected .negated .negated .negated).first = .negated := by
  decide

theorem article25_characterization (nutritionMonitoring : FactStatus) (nutritionPopularization : FactStatus) (guidesHealthyDiet : FactStatus) :
    (article25.expected nutritionMonitoring nutritionPopularization guidesHealthyDiet).first = ((nutritionMonitoring.and nutritionPopularization).and guidesHealthyDiet) :=
  rfl

@[legal_model] def article26Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 26, "1"⟩, "县级以上人民政府应当采取措施，对防止食品浪费的科学研究、技术开发等活动予以支持。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府应当采取措施，对防止食品浪费的科学研究、技术开发等活动予以支持。"
     scopeNote := "只核第26条第1款支持防止食品浪费科学研究技术开发等活动：第一项为科学研究或者技术开发活动与采取措施予以支持的合取，第二项、第三项分别为科学研究、技术开发与支持的合取，第四项为采取措施予以支持本身；等字开放列举不穷尽。"
     externalFacts := ["活动是否为防止食品浪费的科学研究", "活动是否为防止食品浪费的技术开发", "县级以上人民政府是否采取措施予以支持"] },
   fun scientificResearch technologyDevelopment supportMeasures => ⟨((scientificResearch.or technologyDevelopment).and supportMeasures), (scientificResearch.and supportMeasures), (technologyDevelopment.and supportMeasures), supportMeasures⟩⟩

theorem article26Paragraph1_established :
    article26Paragraph1.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article26Paragraph1.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article26Paragraph1.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article26Paragraph1_gates :
    (article26Paragraph1.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article26Paragraph1.expected .negated .negated .negated).first = .negated := by
  decide

theorem article26Paragraph1_characterization (scientificResearch : FactStatus) (technologyDevelopment : FactStatus) (supportMeasures : FactStatus) :
    (article26Paragraph1.expected scientificResearch technologyDevelopment supportMeasures).first = ((scientificResearch.or technologyDevelopment).and supportMeasures) :=
  rfl

@[legal_model] def article26Paragraph2 :
    LegalModel (FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 26, "2"⟩, "政府采购有关商品和服务，应当有利于防止食品浪费。"⟩
     methods := [.literal]
     conclusion := "政府采购有关商品和服务，应当有利于防止食品浪费。"
     scopeNote := "只核第26条第2款政府采购有利于防止食品浪费：第一项为政府采购有关商品和服务与有利于防止食品浪费的合取，第二项、第三项分别为两项本身。"
     externalFacts := ["是否为政府采购有关商品和服务", "是否有利于防止食品浪费"] },
   fun governmentProcurement favorableToPrevention => ⟨(governmentProcurement.and favorableToPrevention), governmentProcurement, favorableToPrevention, .negated⟩⟩

theorem article26Paragraph2_established :
    article26Paragraph2.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article26Paragraph2.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article26Paragraph2.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article26Paragraph2_gates :
    (article26Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article26Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article26Paragraph2_characterization (governmentProcurement : FactStatus) (favorableToPrevention : FactStatus) :
    (article26Paragraph2.expected governmentProcurement favorableToPrevention).first = (governmentProcurement.and favorableToPrevention) :=
  rfl

@[legal_model] def article26Paragraph3 :
    LegalModel (FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 26, "3"⟩, "国家实行有利于防止食品浪费的税收政策。"⟩
     methods := [.literal]
     conclusion := "国家实行有利于防止食品浪费的税收政策。"
     scopeNote := "只核第26条第3款有利于防止食品浪费的税收政策：第一项为国家实行税收政策与有利于防止食品浪费的合取，第二项、第三项分别为两项本身；税收政策具体内容为外部事实。"
     externalFacts := ["国家是否实行税收政策", "税收政策是否有利于防止食品浪费"] },
   fun taxPolicyImplemented favorableToPrevention => ⟨(taxPolicyImplemented.and favorableToPrevention), taxPolicyImplemented, favorableToPrevention, .negated⟩⟩

theorem article26Paragraph3_established :
    article26Paragraph3.expected .established .established = ⟨.established, .established, .established, .negated⟩ ∧
    article26Paragraph3.expected .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ ∧
    article26Paragraph3.expected .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article26Paragraph3_gates :
    (article26Paragraph3.expected .undetermined .undetermined).first = .undetermined ∧
    (article26Paragraph3.expected .negated .negated).first = .negated := by
  decide

theorem article26Paragraph3_characterization (taxPolicyImplemented : FactStatus) (favorableToPrevention : FactStatus) :
    (article26Paragraph3.expected taxPolicyImplemented favorableToPrevention).first = (taxPolicyImplemented.and favorableToPrevention) :=
  rfl

@[legal_model] def article27 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 27, "1"⟩, "任何单位和个人发现食品生产经营者等有食品浪费行为的，有权向有关部门和机关举报。接到举报的部门和机关应当及时依法处理。"⟩
     methods := [.literal]
     conclusion := "任何单位和个人发现食品生产经营者等有食品浪费行为的，有权向有关部门和机关举报。接到举报的部门和机关应当及时依法处理。"
     scopeNote := "只核第27条举报权利与接到举报及时依法处理：第一项为发现食品生产经营者等有食品浪费行为对应的举报权利触发，第二项为接到举报、及时处理与依法处理的合取，第三项为接到举报本身，第四项为及时处理与依法处理的合取；等字开放列举不穷尽，举报权利不以实际举报为前提。"
     externalFacts := ["是否发现食品生产经营者等有食品浪费行为", "有关部门和机关是否接到举报", "是否及时处理", "是否依法处理"] },
   fun wasteDiscovered reportReceived timelyHandling lawfulHandling => ⟨wasteDiscovered, ((reportReceived.and timelyHandling).and lawfulHandling), reportReceived, (timelyHandling.and lawfulHandling)⟩⟩

theorem article27_established :
    article27.expected .established .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article27.expected .undetermined .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article27.expected .negated .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article27_gates :
    (article27.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article27.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article27_characterization (wasteDiscovered : FactStatus) (reportReceived : FactStatus) (timelyHandling : FactStatus) (lawfulHandling : FactStatus) :
    (article27.expected wasteDiscovered reportReceived timelyHandling lawfulHandling).first = wasteDiscovered :=
  rfl

@[legal_model] def article30 :
    LegalModel (FactStatus → FactStatus → FactStatus → Int → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 30, "1"⟩, "违反本法规定，广播电台、电视台、网络音视频服务提供者制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息的，由广播电视、网信等部门按照各自职责责令改正，给予警告；拒不改正或者情节严重的，处一万元以上十万元以下罚款，并可以责令暂停相关业务、停业整顿,对直接负责的主管人员和其他直接责任人员依法追究法律责任。"⟩
     methods := [.literal]
     conclusion := "违反本法规定，广播电台、电视台、网络音视频服务提供者制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息的，由广播电视、网信等部门按照各自职责责令改正，给予警告；拒不改正或者情节严重的，处一万元以上十万元以下罚款，并可以责令暂停相关业务、停业整顿,对直接负责的主管人员和其他直接责任人员依法追究法律责任。"
     scopeNote := "只核第30条制作发布传播浪费食品节目或者音视频信息的责令改正警告、罚款与可以暂停整顿触发：第一项为违法行为本身对应的责令改正给予警告触发，第二项为违法行为与拒不改正或者情节严重的合取对应的罚款触发，第三项为罚款触发确立时拟定罚款在一万元以上十万元以下区间的合规状态，罚款触发未定时保留未定、否定时不作区间结论，第四项为同一合取对应的可以责令暂停相关业务停业整顿门控；拒不改正与情节严重并列独立入参，可以系裁量不建模为必然，罚款以整数分入参，恰一万元与恰十万元在内，负数在触发确立时不合规，触发未确立时金额不影响结论；引文半角逗号照录镜像。"
     externalFacts := ["是否制作、发布、传播宣扬量大多吃、暴饮暴食等浪费食品的节目或者音视频信息", "是否拒不改正", "情节是否严重", "拟定罚款金额（分）"] },
   fun wastefulBroadcast refusesCorrection seriousCircumstances proposedFineCents => ⟨wastefulBroadcast, (wastefulBroadcast.and (refusesCorrection.or seriousCircumstances)), (match (wastefulBroadcast.and (refusesCorrection.or seriousCircumstances)) with | .established => if 1000000 ≤ proposedFineCents ∧ proposedFineCents ≤ 10000000 then .established else .negated | .undetermined => .undetermined | .negated => .undetermined), (wastefulBroadcast.and (refusesCorrection.or seriousCircumstances))⟩⟩

theorem article30_established :
    article30.expected .established .established .established 1000000 = ⟨.established, .established, .established, .established⟩ ∧
    article30.expected .undetermined .undetermined .undetermined 1000000 = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article30.expected .negated .negated .negated 1000000 = ⟨.negated, .negated, .undetermined, .negated⟩ := by
  decide

theorem article30_gates :
    (article30.expected .undetermined .undetermined .undetermined 1000000).first = .undetermined ∧
    (article30.expected .negated .negated .negated 1000000).first = .negated := by
  decide

theorem article30_characterization (wastefulBroadcast : FactStatus) (refusesCorrection : FactStatus) (seriousCircumstances : FactStatus) (proposedFineCents : Int) :
    (article30.expected wastefulBroadcast refusesCorrection seriousCircumstances proposedFineCents).first = wastefulBroadcast :=
  rfl

@[legal_model] def article31 :
    LegalModel (FactStatus → FactStatus → FactStatus → MediaDonationLiabilityOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_074", "2021-04-29", 31, "1"⟩, "省、自治区、直辖市或者设区的市、自治州根据具体情况和实际需要，制定本地方反食品浪费的具体办法。"⟩
     methods := [.literal]
     conclusion := "省、自治区、直辖市或者设区的市、自治州根据具体情况和实际需要，制定本地方反食品浪费的具体办法。"
     scopeNote := "只核第31条地方制定反食品浪费具体办法的主体范围：第一项为省自治区直辖市或者设区的市自治州任一主体类别，第二项为该主体类别与制定本地方具体办法的合取，第三项、第四项分别为两类主体本身；两类主体并列独立入参，具体情况和实际需要认定为外部事实、不另设门控。"
     externalFacts := ["主体是否为省、自治区、直辖市", "主体是否为设区的市、自治州", "是否制定本地方反食品浪费的具体办法"] },
   fun isProvinceLevel isCityLevel formulatesLocalMeasures => ⟨(isProvinceLevel.or isCityLevel), ((isProvinceLevel.or isCityLevel).and formulatesLocalMeasures), isProvinceLevel, isCityLevel⟩⟩

theorem article31_established :
    article31.expected .established .established .established = ⟨.established, .established, .established, .established⟩ ∧
    article31.expected .undetermined .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .undetermined⟩ ∧
    article31.expected .negated .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article31_gates :
    (article31.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article31.expected .negated .negated .negated).first = .negated := by
  decide

theorem article31_characterization (isProvinceLevel : FactStatus) (isCityLevel : FactStatus) (formulatesLocalMeasures : FactStatus) :
    (article31.expected isProvinceLevel isCityLevel formulatesLocalMeasures).first = (isProvinceLevel.or isCityLevel) :=
  rfl

theorem article30_fine_range_iff (proposedFineCents : Int) :
    (article30.expected .established .established .negated proposedFineCents).third = .established ↔
      1000000 ≤ proposedFineCents ∧ proposedFineCents ≤ 10000000 := by
  by_cases h : 1000000 ≤ proposedFineCents ∧ proposedFineCents ≤ 10000000 <;>
    simp [article30, FactStatus.and, FactStatus.or, h]

theorem article30_fine_boundaries :
    (article30.expected .established .negated .established 999999).third = .negated ∧
    (article30.expected .established .negated .established 1000000).third = .established ∧
    (article30.expected .established .negated .established 10000000).third = .established ∧
    (article30.expected .established .negated .established 10000001).third = .negated ∧
    (article30.expected .established .negated .established (-1)).third = .negated ∧
    (article30.expected .negated .negated .negated (-1)).third = .undetermined ∧
    (article30.expected .undetermined .undetermined .undetermined 1000000).third = .undetermined := by
  decide
