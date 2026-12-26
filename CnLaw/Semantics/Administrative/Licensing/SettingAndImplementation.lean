import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政许可法》第9—31条 · 行政许可的设定、实施机关与申请受理
2003-08-27 第十届全国人民代表大会常务委员会第四次会议通过；2019-04-23 第十三届全国人民
代表大会常务委员会第十次会议修正并施行，共 83 条。edition 与 effective 均为 2019-04-23，
与 corpus/national/cn_04_043/source.json 及 reports/national_300_skeleton_index.json
（83 条、130 款、effective_date 2019-04-23）一致，本区间无旧版条号位移。
官方法条全文与仓库固定镜像 CnLawNational.N.Administrative.S043
（i_12—i_50 对应 s_9—s_31，130 款规范节点／183 条霍菲尔德规范）
及 corpus/national/cn_04_043/articles 逐条双向核对；source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Administrative/Licensing，覆盖第二章行政许可的设定
第9—21条（许可转让禁止与法定例外、监督制度、可设定事项与替代方式、法律／行政法规／国务院决定／
地方性法规／省级规章的设定权顺位与禁止、具体规定权、设定要素、起草听取意见、评价与停止实施），
第三章行政许可的实施机关第22—28条（法定职权、授权组织、委托、集中行使、统一受理与联合办理、
不正当要求与工作人员禁止、专业技术组织结论责任），以及第四章申请与受理第29—31条
（申请义务、格式文本、代理与提出方式、公示与说明义务、如实提交与技术转让禁止）。
同法既有登记分片覆盖第 32、37—48、82 条，本专题 9—31 条区间与之零重叠；第 1—8 条与
第 32—83 条不在本专题范围。第 11 条倡导性设定原则与第 28 条前段「应当逐步由」的
渐进转致按规范经济性门槛不立实质语义模型，已在范围说明中披露。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，设定权顺位、授权、批准、
认定与必要条作失败关闭门控且未获确证不越级，开放列举与兜底由外部事实核定，范围外保持未定。
第 12 条六类事项与第 13 条四类替代方式、第 14 条「必要」「及时」、第 15 条「实施满一年」
与临时性事项、第 18 条四要素、第 19 条「等形式」、第 20 条「定期」「适时」、
第 21 条「有关经济事务」、第 26 条办理方式、第 29 条「等方式」、第 30 条公示清单与
第 31 条「实质内容」「无关」「直接或者间接」均由外部核定，
本模块不硬编码天数、金额、比例或技术清单；多分量输出逐分量锁死，术语相对性按法按条按款限定作用域。
-/

namespace CnLaw.Semantics.Administrative.Licensing.SettingAndImplementation
open CnLaw CnLaw.Organization

/-- 依法取得的行政许可，除法律、法规规定依照法定条件和程序可以转让的外，不得转让。 -/
@[legal_model] def art9TransferBarAndStatutoryException : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 9) "1"
       "依法取得的行政许可，除法律、法规规定依照法定条件和程序可以转让的外，不得转让。"
     methods := [.literal, .systematic]
     conclusion := "依法取得的行政许可，除法律、法规规定依照法定条件和程序可以转让的外，不得转让。"
     scopeNote := "两分量逐分量锁死、禁止规范作恒等映射不以 .not 倒置：第一分量以依法取得行政许可且无法律法规例外而转让为共同必要条失败关闭，禁止转让成立由该事实恒等传播，不出现「无转让反而禁止成立」的语义倒置；第二分量为法律、法规规定依照法定条件和程序可以转让的法定例外，作为独立授权分量，其条件与程序由外部核定。两分量按规范性质分列，不互相推导，例外未获确证时保持未定、不编码为禁止或准予。"
     externalFacts := ["是否依法取得行政许可", "是否存在法律法规规定依照法定条件和程序可以转让的例外", "转让是否满足法定条件与程序"] },
   fun lawfullyObtainedLicense transferWithoutStatutoryBasis statutoryExceptionWithConditions => (if (lawfullyObtainedLicense).and (transferWithoutStatutoryBasis) = .established then transferWithoutStatutoryBasis else .undetermined, if statutoryExceptionWithConditions = .established then statutoryExceptionWithConditions else .undetermined)⟩

/-- 县级以上人民政府应当建立健全对行政机关实施行政许可的监督制度，加强对行政机关实施行政许可的监督检查。 -/
@[legal_model] def art10GovernmentSupervisionDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 10) "1"
       "县级以上人民政府应当建立健全对行政机关实施行政许可的监督制度，加强对行政机关实施行政许可的监督检查。"
     methods := [.literal, .systematic]
     conclusion := "县级以上人民政府应当建立健全对行政机关实施行政许可的监督制度，加强对行政机关实施行政许可的监督检查。"
     scopeNote := "县级以上人民政府建立健全监督制度并加强监督检查为羁束义务恒等映射，以该主体实施监督制度建设为必要条失败关闭；监督制度的建立健全标准与监督检查强度由外部核定，不与第10条第2款行政机关对相对人活动的监督互推（主体术语相对性按款分列）。"
     externalFacts := ["县级以上人民政府是否建立健全监督制度并加强监督检查"] },
   fun countyLevelGovernmentSupervisionSystem => if countyLevelGovernmentSupervisionSystem = .established then countyLevelGovernmentSupervisionSystem else .undetermined⟩

/-- 行政机关应当对公民、法人或者其他组织从事行政许可事项的活动实施有效监督。 -/
@[legal_model] def art10AuthorityActivitySupervision : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 10) "2"
       "行政机关应当对公民、法人或者其他组织从事行政许可事项的活动实施有效监督。"
     methods := [.literal, .systematic]
     conclusion := "行政机关应当对公民、法人或者其他组织从事行政许可事项的活动实施有效监督。"
     scopeNote := "行政机关对公民、法人或者其他组织从事行政许可事项的活动实施有效监督为羁束义务恒等映射；「有效监督」与被监督主体范围为开放概念由外部核定，不与第10条第1款县级以上人民政府对行政机关的监督制度互推，术语相对性按款与主体限定作用域。"
     externalFacts := ["行政机关是否对被许可人从事行政许可事项的活动实施有效监督"] },
   fun authoritySupervisionOfLicensedActivity => if authoritySupervisionOfLicensedActivity = .established then authoritySupervisionOfLicensedActivity else .undetermined⟩

/-- 下列事项可以设定行政许可： -/
@[legal_model] def art12SettableMattersDiscretion : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 12) "1"
       "下列事项可以设定行政许可："
     methods := [.literal, .systematic]
     conclusion := "下列事项可以设定行政许可："
     scopeNote := "「可以设定行政许可」为裁量授权恒等传播，不推导为必须设定的羁束义务；第12条第（一）至（六）项六类可设定事项与第（六）项「法律、行政法规规定可以设定行政许可的其他事项」为开放列举，由外部事实核定，不臆断穷尽，也不把引导句编码为对全部列举项的强制设定。"
     externalFacts := ["是否属于第12条所列可设定行政许可的事项", "六类事项与第（六）项其他事项的具体归属"] },
   fun mattersListedInArticle12 licenseEstablishment => if mattersListedInArticle12 = .established then licenseEstablishment else .undetermined⟩

/-- 本法第十二条所列事项，通过下列方式能够予以规范的，可以不设行政许可： -/
@[legal_model] def art13AlternativesToLicensing : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 13) "1"
       "本法第十二条所列事项，通过下列方式能够予以规范的，可以不设行政许可："
     methods := [.literal, .systematic]
     conclusion := "本法第十二条所列事项，通过下列方式能够予以规范的，可以不设行政许可："
     scopeNote := "「可以不设行政许可」为裁量授权而非羁束义务；以第12条所列事项与四类替代方式（公民法人或者其他组织自主决定、市场竞争机制有效调节、行业组织或者中介机构自律管理、行政机关事后监督等其他行政管理方式）至少一项能够予以规范为合取门控，四类方式作 established 主导择一析取（显式括号逐层构造，不建有限枚举）；门控未获确证时保持未定，不编码为必须设定或禁止设定行政许可。"
     externalFacts := ["事项是否属于第12条所列", "四类替代方式中何者能够予以规范", "规范的充分性由外部核定"] },
   fun article12Matters autonomousDecision marketRegulation selfRegulation exPostSupervision => if (article12Matters).and (((autonomousDecision).or (marketRegulation)).or ((selfRegulation).or (exPostSupervision))) = .established then article12Matters else .undetermined⟩

/-- 本法第十二条所列事项，法律可以设定行政许可。 -/
@[legal_model] def art14LawAndRegulationAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 14) "1"
       "本法第十二条所列事项，法律可以设定行政许可。"
     methods := [.literal, .systematic]
     conclusion := "本法第十二条所列事项，法律可以设定行政许可。"
     scopeNote := "两分量逐分量锁死、设定权顺位门控失败关闭：第一分量为法律对第12条所列事项设定行政许可的裁量授权，以第12条所列事项为必要条；第二分量为尚未制定法律时行政法规可以设定行政许可，须与第12条所列事项及「尚未制定法律」两项合取门控，未制定法律未获确证时保持未定、不越级认定行政法规设定权。两分量按法源位阶术语相对性分列，均不推导为必须设定的羁束义务。"
     externalFacts := ["是否属于第12条所列事项", "法律是否设定行政许可", "是否尚未制定法律", "行政法规是否设定行政许可"] },
   fun article12Matters lawEstablishesLicense noLawEnacted regulationEstablishesLicense => (if article12Matters = .established then lawEstablishesLicense else .undetermined, if (article12Matters).and (noLawEnacted) = .established then regulationEstablishesLicense else .undetermined)⟩

/-- 必要时，国务院可以采用发布决定的方式设定行政许可。 -/
@[legal_model] def art14StateCouncilDecisionAuthority : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 14) "2"
       "必要时，国务院可以采用发布决定的方式设定行政许可。"
     methods := [.literal, .systematic]
     conclusion := "必要时，国务院可以采用发布决定的方式设定行政许可。"
     scopeNote := "「必要时」为必要条失败关闭，国务院采用发布决定的方式设定行政许可是裁量授权恒等传播，不推导为必须发布决定；「必要」的认定与决定设定的具体事项由外部核定，不与第14条第1款法律、行政法规设定权或第15条地方性法规设定权互推。"
     externalFacts := ["是否具备必要性", "国务院是否采用发布决定的方式设定行政许可"] },
   fun necessity stateCouncilDecisionEstablishesLicense => if necessity = .established then stateCouncilDecisionEstablishesLicense else .undetermined⟩

/-- 实施后，除临时性行政许可事项外，国务院应当及时提请全国人民代表大会及其常务委员会制定法律，或者自行制定行政法规。 -/
@[legal_model] def art14StateCouncilFollowUpDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 14) "2"
       "实施后，除临时性行政许可事项外，国务院应当及时提请全国人民代表大会及其常务委员会制定法律，或者自行制定行政法规。"
     methods := [.literal, .systematic]
     conclusion := "实施后，除临时性行政许可事项外，国务院应当及时提请全国人民代表大会及其常务委员会制定法律，或者自行制定行政法规。"
     scopeNote := "两分量逐分量锁死：第一分量以行政许可实施且非临时性行政许可事项为合取门控，「及时提请全国人民代表大会及其常务委员会制定法律」与「自行制定行政法规」为 established 主导择一析取的羁束义务，例外以否定排除表达；不编码为两项必须同时履行，也不把临时性事项误判为负担该义务。第二分量为临时性行政许可事项的独立认定分量，保持恒等传播；「及时」「临时性」由外部核定，不硬编码天数。"
     externalFacts := ["行政许可是否已实施", "是否属于临时性行政许可事项", "是否提请全国人大及其常委会制定法律", "是否自行制定行政法规"] },
   fun licenseImplemented temporaryLicenseMatter requestNpcLegislation enactAdminRegulation => (if (licenseImplemented).and ((temporaryLicenseMatter).not) = .established then (requestNpcLegislation).or (enactAdminRegulation) else .undetermined, temporaryLicenseMatter)⟩

/-- 本法第十二条所列事项，尚未制定法律、行政法规的，地方性法规可以设定行政许可； -/
@[legal_model] def art15LocalRegulationAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 15) "1"
       "本法第十二条所列事项，尚未制定法律、行政法规的，地方性法规可以设定行政许可；"
     methods := [.literal, .systematic]
     conclusion := "本法第十二条所列事项，尚未制定法律、行政法规的，地方性法规可以设定行政许可；"
     scopeNote := "地方性法规设定行政许可是裁量授权恒等传播，以第12条所列事项与尚未制定法律、行政法规两项合取为必要条失败关闭；上位法缺失未获确证时保持未定、不越级认定设定权，且不推导为必须设定的羁束义务，与第14条法律、行政法规设定权按位阶术语相对性分列。"
     externalFacts := ["是否属于第12条所列事项", "是否尚未制定法律、行政法规", "地方性法规是否设定行政许可"] },
   fun article12Matters noLawAndRegulation localRegulationEstablishesLicense => if (article12Matters).and (noLawAndRegulation) = .established then localRegulationEstablishesLicense else .undetermined⟩

/-- 尚未制定法律、行政法规和地方性法规的，因行政管理的需要，确需立即实施行政许可的，省、自治区、直辖市人民政府规章可以设定临时性的行政许可。 -/
@[legal_model] def art15ProvisionalRuleAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 15) "1"
       "尚未制定法律、行政法规和地方性法规的，因行政管理的需要，确需立即实施行政许可的，省、自治区、直辖市人民政府规章可以设定临时性的行政许可。"
     methods := [.literal, .systematic]
     conclusion := "尚未制定法律、行政法规和地方性法规的，因行政管理的需要，确需立即实施行政许可的，省、自治区、直辖市人民政府规章可以设定临时性的行政许可。"
     scopeNote := "省、自治区、直辖市人民政府规章设定临时性行政许可是裁量授权恒等传播，以尚未制定法律、行政法规和地方性法规、因行政管理的需要、确需立即实施行政许可三项合取为必要条失败关闭（显式括号逐层构造）；任一项未获确证（未定或明确否定）时输出保持未定，不越级认定设定权，也不推导为必须设定的羁束义务。"
     externalFacts := ["是否尚未制定法律、行政法规和地方性法规", "是否因行政管理的需要", "是否确需立即实施行政许可", "省级人民政府规章是否设定临时性行政许可"] },
   fun noLawRegulationLocalRegulation administrativeNeed immediateImplementationNeeded provincialRuleProvisionalLicense => if ((noLawRegulationLocalRegulation).and (administrativeNeed)).and (immediateImplementationNeeded) = .established then provincialRuleProvisionalLicense else .undetermined⟩

/-- 临时性的行政许可实施满一年需要继续实施的，应当提请本级人民代表大会及其常务委员会制定地方性法规。 -/
@[legal_model] def art15ProvisionalRenewalDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 15) "1"
       "临时性的行政许可实施满一年需要继续实施的，应当提请本级人民代表大会及其常务委员会制定地方性法规。"
     methods := [.literal, .systematic]
     conclusion := "临时性的行政许可实施满一年需要继续实施的，应当提请本级人民代表大会及其常务委员会制定地方性法规。"
     scopeNote := "「实施满一年需要继续实施」为合取必要条失败关闭后，提请本级人民代表大会及其常务委员会制定地方性法规为羁束义务恒等映射；满一年的期间计算与「需要继续实施」的认定由外部核定，本模块不硬编码天数，也不推导为地方性法规必然出台。"
     externalFacts := ["临时性行政许可是否实施满一年", "是否需要继续实施", "是否提请本级人大及其常委会制定地方性法规"] },
   fun provisionalLicenseOneYearImplemented continuedImplementationNeeded requestLocalRegulation => if (provisionalLicenseOneYearImplemented).and (continuedImplementationNeeded) = .established then requestLocalRegulation else .undetermined⟩

/-- 地方性法规和省、自治区、直辖市人民政府规章，不得设定应当由国家统一确定的公民、法人或者其他组织的资格、资质的行政许可； -/
@[legal_model] def art15UniformQualificationAndRegistrationBars : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 15) "2"
       "地方性法规和省、自治区、直辖市人民政府规章，不得设定应当由国家统一确定的公民、法人或者其他组织的资格、资质的行政许可；"
     methods := [.literal, .systematic]
     conclusion := "地方性法规和省、自治区、直辖市人民政府规章，不得设定应当由国家统一确定的公民、法人或者其他组织的资格、资质的行政许可；"
     scopeNote := "两分量逐分量锁死，禁止规范作恒等映射不以 .not 倒置：第一分量为不得设定应当由国家统一确定的资格、资质行政许可，以该设定事实成立为触发恒等传播；第二分量为不得设定企业或者其他组织的设立登记及其前置性行政许可（第15条第2款后段），同样作恒等映射。两项禁止按客体相对性分列，不互相推导；「应当由国家统一确定」与「前置性」由外部核定。"
     externalFacts := ["地方性法规或省级规章是否设定国家统一确定的资格资质许可", "是否设定企业或者其他组织的设立登记及其前置性许可"] },
   fun localRuleSetsUniformQualificationLicense localRuleSetsRegistrationLicense => (if localRuleSetsUniformQualificationLicense = .established then localRuleSetsUniformQualificationLicense else .undetermined, if localRuleSetsRegistrationLicense = .established then localRuleSetsRegistrationLicense else .undetermined)⟩

/-- 其设定的行政许可，不得限制其他地区的个人或者企业到本地区从事生产经营和提供服务， -/
@[legal_model] def art15RegionalRestrictionBars : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 15) "2"
       "其设定的行政许可，不得限制其他地区的个人或者企业到本地区从事生产经营和提供服务，"
     methods := [.literal, .systematic]
     conclusion := "其设定的行政许可，不得限制其他地区的个人或者企业到本地区从事生产经营和提供服务，"
     scopeNote := "两分量逐分量锁死、禁止规范恒等映射不倒置：第一分量为不得限制其他地区的个人或者企业到本地区从事生产经营和提供服务，第二分量为不得限制其他地区的商品进入本地区市场（同款后段），两项按限制客体相对性分列，均以限制事实成立为触发恒等传播；地区、生产经营与提供服务、商品范围的认定由外部核定。"
     externalFacts := ["是否限制其他地区的个人或者企业到本地区从事生产经营和提供服务", "是否限制其他地区的商品进入本地区市场"] },
   fun restrictOutsideIndividualsOrEnterprises restrictOutsideGoods => (if restrictOutsideIndividualsOrEnterprises = .established then restrictOutsideIndividualsOrEnterprises else .undetermined, if restrictOutsideGoods = .established then restrictOutsideGoods else .undetermined)⟩

/-- 行政法规可以在法律设定的行政许可事项范围内，对实施该行政许可作出具体规定。 -/
@[legal_model] def art16AdminRegulationSpecifics : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 16) "1"
       "行政法规可以在法律设定的行政许可事项范围内，对实施该行政许可作出具体规定。"
     methods := [.literal, .systematic]
     conclusion := "行政法规可以在法律设定的行政许可事项范围内，对实施该行政许可作出具体规定。"
     scopeNote := "行政法规对实施行政许可作出具体规定为裁量授权恒等传播，以「在法律设定的行政许可事项范围内」为必要条失败关闭；范围未获确证时保持未定，不推导为必须作出具体规定的羁束义务，与第16条其他款按法源位阶术语相对性分列。"
     externalFacts := ["是否在法律设定的行政许可事项范围内", "行政法规是否对实施该行政许可作出具体规定"] },
   fun withinLawEstablishedScope adminRegulationSpecificProvision => if withinLawEstablishedScope = .established then adminRegulationSpecificProvision else .undetermined⟩

/-- 地方性法规可以在法律、行政法规设定的行政许可事项范围内，对实施该行政许可作出具体规定。 -/
@[legal_model] def art16LocalRegulationSpecifics : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 16) "2"
       "地方性法规可以在法律、行政法规设定的行政许可事项范围内，对实施该行政许可作出具体规定。"
     methods := [.literal, .systematic]
     conclusion := "地方性法规可以在法律、行政法规设定的行政许可事项范围内，对实施该行政许可作出具体规定。"
     scopeNote := "地方性法规作出具体规定为裁量授权恒等传播，以「在法律、行政法规设定的行政许可事项范围内」为必要条失败关闭；范围未获确证时保持未定，不推导为羁束义务，与行政法规、规章具体规定权按位阶分列。"
     externalFacts := ["是否在法律、行政法规设定的行政许可事项范围内", "地方性法规是否对实施该行政许可作出具体规定"] },
   fun withinLawOrRegulationScope localRegulationSpecificProvision => if withinLawOrRegulationScope = .established then localRegulationSpecificProvision else .undetermined⟩

/-- 规章可以在上位法设定的行政许可事项范围内，对实施该行政许可作出具体规定。 -/
@[legal_model] def art16RuleSpecifics : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 16) "3"
       "规章可以在上位法设定的行政许可事项范围内，对实施该行政许可作出具体规定。"
     methods := [.literal, .systematic]
     conclusion := "规章可以在上位法设定的行政许可事项范围内，对实施该行政许可作出具体规定。"
     scopeNote := "规章作出具体规定为裁量授权恒等传播，以「在上位法设定的行政许可事项范围内」为必要条失败关闭；「上位法」的具体所指与范围由外部核定，不与第14、15条设定权互推，也不推导为必须作出具体规定的羁束义务。"
     externalFacts := ["是否在上位法设定的行政许可事项范围内", "规章是否对实施该行政许可作出具体规定"] },
   fun withinUpperLawScope ruleSpecificProvision => if withinUpperLawScope = .established then ruleSpecificProvision else .undetermined⟩

/-- 法规、规章对实施上位法设定的行政许可作出的具体规定，不得增设行政许可； -/
@[legal_model] def art16NoAdditionalLicenseOrConditions : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 16) "4"
       "法规、规章对实施上位法设定的行政许可作出的具体规定，不得增设行政许可；"
     methods := [.literal, .systematic]
     conclusion := "法规、规章对实施上位法设定的行政许可作出的具体规定，不得增设行政许可；"
     scopeNote := "两分量逐分量锁死、禁止规范恒等映射不倒置：第一分量为不得增设行政许可，第二分量为对行政许可条件作出的具体规定不得增设违反上位法的其他条件（同款后段），两项均以相应增设事实成立为触发恒等传播；「增设」「违反上位法」的认定由外部核定，不把具体规定权本身编码为禁止。"
     externalFacts := ["具体规定是否增设行政许可", "对条件的具体规定是否增设违反上位法的其他条件"] },
   fun specificProvisionAddsLicense specificProvisionAddsContraryConditions => (if specificProvisionAddsLicense = .established then specificProvisionAddsLicense else .undetermined, if specificProvisionAddsContraryConditions = .established then specificProvisionAddsContraryConditions else .undetermined)⟩

/-- 除本法第十四条、第十五条规定的外，其他规范性文件一律不得设定行政许可。 -/
@[legal_model] def art17OtherNormativeDocumentsBar : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 17) "1"
       "除本法第十四条、第十五条规定的外，其他规范性文件一律不得设定行政许可。"
     methods := [.literal, .systematic]
     conclusion := "除本法第十四条、第十五条规定的外，其他规范性文件一律不得设定行政许可。"
     scopeNote := "禁止规范作恒等映射不以 .not 倒置：以「除本法第十四条、第十五条规定的外」为必要条失败关闭，其他规范性文件设定行政许可的事实成立时禁止成立恒等传播；第14、15条法定设定主体与文件位阶由外部核定，例外范围内保持未定、不编码为禁止或准予，不与第16条具体规定权互推。"
     externalFacts := ["是否属于第14、15条规定之外的其他规范性文件", "该规范性文件是否设定行政许可"] },
   fun outsideArticles14And15 otherDocumentEstablishesLicense => if outsideArticles14And15 = .established then otherDocumentEstablishesLicense else .undetermined⟩

/-- 设定行政许可，应当规定行政许可的实施机关、条件、程序、期限。 -/
@[legal_model] def art18RequiredSettingElements : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 18) "1"
       "设定行政许可，应当规定行政许可的实施机关、条件、程序、期限。"
     methods := [.literal, .systematic]
     conclusion := "设定行政许可，应当规定行政许可的实施机关、条件、程序、期限。"
     scopeNote := "「应当规定」为羁束义务，以设定行政许可与实施机关、条件、程序、期限四项法定要素齐备的合取门控失败关闭（显式括号逐层构造）；缺任一项未获确证时输出保持未定，不臆断要素已齐备，也不把四要素的实体内容或具体期限硬编码（期限由外部核定）。"
     externalFacts := ["是否设定行政许可", "是否规定实施机关", "是否规定条件", "是否规定程序", "是否规定期限"] },
   fun licenseEstablishment implementationAuthority conditions procedure timeLimit => if (((licenseEstablishment).and (implementationAuthority)).and (conditions)).and ((procedure).and (timeLimit)) = .established then licenseEstablishment else .undetermined⟩

/-- 起草法律草案、法规草案和省、自治区、直辖市人民政府规章草案，拟设定行政许可的，起草单位应当采取听证会、论证会等形式听取意见，并向制定机关说明设定该行政许可的必要性、对经济和社会可能产生的影响以及听取和采纳意见的情况。 -/
@[legal_model] def art19DraftingHearingAndExplanationDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 19) "1"
       "起草法律草案、法规草案和省、自治区、直辖市人民政府规章草案，拟设定行政许可的，起草单位应当采取听证会、论证会等形式听取意见，并向制定机关说明设定该行政许可的必要性、对经济和社会可能产生的影响以及听取和采纳意见的情况。"
     methods := [.literal, .systematic]
     conclusion := "起草法律草案、法规草案和省、自治区、直辖市人民政府规章草案，拟设定行政许可的，起草单位应当采取听证会、论证会等形式听取意见，并向制定机关说明设定该行政许可的必要性、对经济和社会可能产生的影响以及听取和采纳意见的情况。"
     scopeNote := "以「拟设定行政许可」为必要条失败关闭，起草单位采取听证会、论证会等形式听取意见与向制定机关说明三项内容（必要性、对经济和社会可能产生的影响、听取和采纳意见的情况）为羁束义务合取、negated 主导；「等形式」为开放列举由外部核定不臆断穷尽，说明内容的具体认定由外部核定，不与第20条评价或第46条听证程序互推。"
     externalFacts := ["起草草案是否拟设定行政许可", "是否采取听证会、论证会等形式听取意见", "是否向制定机关说明必要性与影响及意见采纳情况"] },
   fun draftingProposalToEstablishLicense hearingOrSymposiumOpinions explanationToEnactingBody => if draftingProposalToEstablishLicense = .established then (hearingOrSymposiumOpinions).and (explanationToEnactingBody) else .undetermined⟩

/-- 行政许可的设定机关应当定期对其设定的行政许可进行评价； -/
@[legal_model] def art20SettingEvaluationAndAmendment : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 20) "1"
       "行政许可的设定机关应当定期对其设定的行政许可进行评价；"
     methods := [.literal, .systematic]
     conclusion := "行政许可的设定机关应当定期对其设定的行政许可进行评价；"
     scopeNote := "两分量逐分量锁死：第一分量为设定机关「应当定期评价」的羁束义务恒等映射，「定期」由外部核定不硬编码天数；第二分量以「认为通过本法第十三条所列方式能够解决」为必要条失败关闭后，对设定该行政许可的规定及时予以修改或者废止为羁束义务，修改与废止择一由外部核定，不推导为必须同时作出或必须废止。两项按规范性质分列，不互推。"
     externalFacts := ["设定机关是否定期评价其设定的行政许可", "是否认为第13条所列方式能够解决", "是否及时修改或者废止设定规定"] },
   fun settingBodyPeriodicEvaluation article13AlternativesSuffice amendOrRepealProvision => (if settingBodyPeriodicEvaluation = .established then settingBodyPeriodicEvaluation else .undetermined, if article13AlternativesSuffice = .established then amendOrRepealProvision else .undetermined)⟩

/-- 行政许可的实施机关可以对已设定的行政许可的实施情况及存在的必要性适时进行评价，并将意见报告该行政许可的设定机关。 -/
@[legal_model] def art20ImplementationEvaluationRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 20) "2"
       "行政许可的实施机关可以对已设定的行政许可的实施情况及存在的必要性适时进行评价，并将意见报告该行政许可的设定机关。"
     methods := [.literal, .systematic]
     conclusion := "行政许可的实施机关可以对已设定的行政许可的实施情况及存在的必要性适时进行评价，并将意见报告该行政许可的设定机关。"
     scopeNote := "「可以……适时进行评价」为裁量授权恒等传播，以实施机关开展评价为必要条失败关闭后将意见报告设定机关为伴随的程序性羁束表述；授权不推导为必须评价的羁束义务，「适时」「实施情况及存在的必要性」由外部核定，不与第20条第1款设定机关的定期评价义务互推（主体术语相对性）。"
     externalFacts := ["实施机关是否对已设定许可的实施情况及必要性适时评价", "是否将意见报告设定机关"] },
   fun implementationBodyEvaluation reportToSettingBody => if implementationBodyEvaluation = .established then reportToSettingBody else .undetermined⟩

/-- 公民、法人或者其他组织可以向行政许可的设定机关和实施机关就行政许可的设定和实施提出意见和建议。 -/
@[legal_model] def art20PublicSuggestionRight : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 20) "3"
       "公民、法人或者其他组织可以向行政许可的设定机关和实施机关就行政许可的设定和实施提出意见和建议。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织可以向行政许可的设定机关和实施机关就行政许可的设定和实施提出意见和建议。"
     scopeNote := "「可以提出意见和建议」为权利性裁量授权恒等映射，不推导为必须提出的义务，也不推导设定机关或实施机关必须采纳的羁束义务；意见内容、提出方式与处理由外部核定，与第7条陈述申辩权及第20条第2款评价报告按主体与作用域分列。"
     externalFacts := ["公民、法人或者其他组织是否就行政许可的设定和实施提出意见和建议"] },
   fun citizenSuggestionsOnSettingAndImplementation => if citizenSuggestionsOnSettingAndImplementation = .established then citizenSuggestionsOnSettingAndImplementation else .undetermined⟩

/-- 省、自治区、直辖市人民政府对行政法规设定的有关经济事务的行政许可，根据本行政区域经济和社会发展情况，认为通过本法第十三条所列方式能够解决的，报国务院批准后，可以在本行政区域内停止实施该行政许可。 -/
@[legal_model] def art21SuspendLicenseByStateCouncilApproval : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 21) "1"
       "省、自治区、直辖市人民政府对行政法规设定的有关经济事务的行政许可，根据本行政区域经济和社会发展情况，认为通过本法第十三条所列方式能够解决的，报国务院批准后，可以在本行政区域内停止实施该行政许可。"
     methods := [.literal, .systematic]
     conclusion := "省、自治区、直辖市人民政府对行政法规设定的有关经济事务的行政许可，根据本行政区域经济和社会发展情况，认为通过本法第十三条所列方式能够解决的，报国务院批准后，可以在本行政区域内停止实施该行政许可。"
     scopeNote := "「可以在本行政区域内停止实施」为裁量授权恒等传播，以行政法规设定的有关经济事务的行政许可、根据本行政区域经济和社会发展情况认为第13条方式能够解决、报国务院批准三项合取为必要条失败关闭（显式括号逐层构造）；国务院批准未获确证（未定或明确否定）时输出保持未定、不越级认定停止实施，也不编码为禁止停止实施；「有关经济事务」「本行政区域」由外部核定。"
     externalFacts := ["是否为行政法规设定的有关经济事务的行政许可", "是否认为第13条所列方式能够解决", "是否报国务院批准", "是否在本行政区域内停止实施"] },
   fun economicAffairsLicenseByRegulation regionalConditionsAndArticle13Sufficiency stateCouncilApproval suspendInRegion => if ((economicAffairsLicenseByRegulation).and (regionalConditionsAndArticle13Sufficiency)).and (stateCouncilApproval) = .established then suspendInRegion else .undetermined⟩

/-- 行政许可由具有行政许可权的行政机关在其法定职权范围内实施。 -/
@[legal_model] def art22AuthorityWithinStatutoryPower : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 22) "1"
       "行政许可由具有行政许可权的行政机关在其法定职权范围内实施。"
     methods := [.literal, .systematic]
     conclusion := "行政许可由具有行政许可权的行政机关在其法定职权范围内实施。"
     scopeNote := "行政许可的实施以「具有行政许可权的行政机关」与「在其法定职权范围内」两项合取为必要条失败关闭；任一项未获确证时输出保持未定，不越级认定实施权限，也不把范围外编码为禁止实施的处罚性结论；权力来源与职权范围由外部核定，与第23条授权组织、第24条委托实施按主体相对性分列。"
     externalFacts := ["行政机关是否具有行政许可权", "是否在其法定职权范围内", "是否实施行政许可"] },
   fun authorityWithLicensingPower withinStatutoryFunctions licenseImplementation => if (authorityWithLicensingPower).and (withinStatutoryFunctions) = .established then licenseImplementation else .undetermined⟩

/-- 法律、法规授权的具有管理公共事务职能的组织，在法定授权范围内，以自己的名义实施行政许可。 -/
@[legal_model] def art23AuthorizedOrganizationImplementation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 23) "1"
       "法律、法规授权的具有管理公共事务职能的组织，在法定授权范围内，以自己的名义实施行政许可。"
     methods := [.literal, .systematic]
     conclusion := "法律、法规授权的具有管理公共事务职能的组织，在法定授权范围内，以自己的名义实施行政许可。"
     scopeNote := "以法律、法规授权的具有管理公共事务职能的组织与在法定授权范围内两项合取为必要条失败关闭，以自己的名义实施行政许可为恒等传播；授权范围与「管理公共事务职能」由外部核定，未获确证时保持未定，与第22条行政机关职权实施、第24条委托以委托机关名义实施按主体与名义相对性分列。"
     externalFacts := ["是否为法律、法规授权的具有管理公共事务职能的组织", "是否在法定授权范围内", "是否以自己的名义实施行政许可"] },
   fun statutoryAuthorizedOrganization withinAuthorizationScope ownNameImplementation => if (statutoryAuthorizedOrganization).and (withinAuthorizationScope) = .established then ownNameImplementation else .undetermined⟩

/-- 被授权的组织适用本法有关行政机关的规定。 -/
@[legal_model] def art23AuthorizedOrgAgencyRulesReferral : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 23) "1"
       "被授权的组织适用本法有关行政机关的规定。"
     methods := [.literal, .systematic]
     conclusion := "被授权的组织适用本法有关行政机关的规定。"
     scopeNote := "「适用本法有关行政机关的规定」为转致链接恒等映射，以被授权的组织为必要条失败关闭；所转致的行政机关规定内容与范围由外部核定，本模块不重造第22条、第24条或其他条款的实体规则，也不与第23条前段的授权范围要件互推。"
     externalFacts := ["是否为被授权的组织", "是否适用本法有关行政机关的规定"] },
   fun authorizedOrganization applicationOfAgencyRules => if authorizedOrganization = .established then applicationOfAgencyRules else .undetermined⟩

/-- 行政机关在其法定职权范围内，依照法律、法规、规章的规定，可以委托其他行政机关实施行政许可。 -/
@[legal_model] def art24DelegationAuthorization : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 24) "1"
       "行政机关在其法定职权范围内，依照法律、法规、规章的规定，可以委托其他行政机关实施行政许可。"
     methods := [.literal, .systematic]
     conclusion := "行政机关在其法定职权范围内，依照法律、法规、规章的规定，可以委托其他行政机关实施行政许可。"
     scopeNote := "「可以委托」为裁量授权恒等传播，以在其法定职权范围内与依照法律、法规、规章的规定两项合取为必要条失败关闭；缺任一项未获确证时保持未定、不越级认定委托权限，也不推导为必须委托的羁束义务；受委托方限于其他行政机关，法律、法规、规章的具体规定由外部核定。"
     externalFacts := ["行政机关是否在其法定职权范围内", "是否依照法律、法规、规章的规定", "是否委托其他行政机关实施行政许可"] },
   fun withinStatutoryFunctions legalBasisForDelegation delegationToOtherAuthority => if (withinStatutoryFunctions).and (legalBasisForDelegation) = .established then delegationToOtherAuthority else .undetermined⟩

/-- 委托机关应当将受委托行政机关和受委托实施行政许可的内容予以公告。 -/
@[legal_model] def art24DelegationPublicityAndSupervision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 24) "1"
       "委托机关应当将受委托行政机关和受委托实施行政许可的内容予以公告。"
     methods := [.literal, .systematic]
     conclusion := "委托机关应当将受委托行政机关和受委托实施行政许可的内容予以公告。"
     scopeNote := "两分量逐分量锁死：第一分量为委托机关将受委托行政机关和受委托实施行政许可的内容予以公告的羁束义务；第二分量为委托行政机关对受委托行政机关实施行政许可的行为负责监督并对该行为后果承担法律责任（第24条第2款），两项以委托存在为共同必要条失败关闭且不互推；监督方式与责任范围由外部核定。"
     externalFacts := ["是否存在行政许可委托", "是否公告受委托行政机关与受委托实施的内容", "委托机关是否负责监督并对行为后果承担法律责任"] },
   fun delegationExists publicityOfDelegateeAndContent supervisionAndLiability => (if delegationExists = .established then publicityOfDelegateeAndContent else .undetermined, if delegationExists = .established then supervisionAndLiability else .undetermined)⟩

/-- 受委托行政机关在委托范围内，以委托行政机关名义实施行政许可； -/
@[legal_model] def art24DelegateeNameAndNoFurtherDelegation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 24) "3"
       "受委托行政机关在委托范围内，以委托行政机关名义实施行政许可；"
     methods := [.literal, .systematic]
     conclusion := "受委托行政机关在委托范围内，以委托行政机关名义实施行政许可；"
     scopeNote := "两分量逐分量锁死：第一分量以在委托范围内为必要条失败关闭，受委托行政机关以委托行政机关名义实施行政许可为羁束规则恒等传播；第二分量为「不得再委托其他组织或者个人实施行政许可」的禁止规范，以再委托事实成立为触发恒等传播、不以 .not 倒置，不与第一分量互推；委托范围与名义由外部核定。"
     externalFacts := ["是否在委托范围内", "是否以委托行政机关名义实施行政许可", "是否再委托其他组织或者个人实施行政许可"] },
   fun withinDelegationScope implementationInDelegatorName furtherDelegation => (if withinDelegationScope = .established then implementationInDelegatorName else .undetermined, if furtherDelegation = .established then furtherDelegation else .undetermined)⟩

/-- 经国务院批准，省、自治区、直辖市人民政府根据精简、统一、效能的原则，可以决定一个行政机关行使有关行政机关的行政许可权。 -/
@[legal_model] def art25ConcentratedLicensingAuthority : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 25) "1"
       "经国务院批准，省、自治区、直辖市人民政府根据精简、统一、效能的原则，可以决定一个行政机关行使有关行政机关的行政许可权。"
     methods := [.literal, .systematic]
     conclusion := "经国务院批准，省、自治区、直辖市人民政府根据精简、统一、效能的原则，可以决定一个行政机关行使有关行政机关的行政许可权。"
     scopeNote := "「可以决定一个行政机关行使有关行政机关的行政许可权」为裁量授权恒等传播，以经国务院批准与根据精简、统一、效能的原则两项合取为必要条失败关闭；国务院批准未获确证时保持未定、不越级认定集中行使，也不推导为必须集中的羁束义务；原则的具体判断与「有关行政机关」范围由外部核定。"
     externalFacts := ["是否经国务院批准", "是否根据精简、统一、效能的原则", "是否决定一个行政机关行使有关行政机关的行政许可权"] },
   fun stateCouncilApproval simplicityUnityEfficiency oneAuthorityExercise => if (stateCouncilApproval).and (simplicityUnityEfficiency) = .established then oneAuthorityExercise else .undetermined⟩

/-- 行政许可需要行政机关内设的多个机构办理的，该行政机关应当确定一个机构统一受理行政许可申请，统一送达行政许可决定。 -/
@[legal_model] def art26SingleIntakeAndJointHandling : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 26) "1"
       "行政许可需要行政机关内设的多个机构办理的，该行政机关应当确定一个机构统一受理行政许可申请，统一送达行政许可决定。"
     methods := [.literal, .systematic]
     conclusion := "行政许可需要行政机关内设的多个机构办理的，该行政机关应当确定一个机构统一受理行政许可申请，统一送达行政许可决定。"
     scopeNote := "两分量逐分量锁死、按机关组织形态术语相对性分列：第一分量以行政许可需要行政机关内设的多个机构办理为必要条失败关闭，确定一个机构统一受理申请、统一送达决定为羁束义务；第二分量以行政许可依法由地方人民政府两个以上部门分别实施为必要条失败关闭，本级人民政府「可以确定一个部门受理并转告有关部门分别提出意见后统一办理，或者组织有关部门联合办理、集中办理」为裁量授权，两种组织方式择一由外部核定、不建有限枚举，也不推导为必须采用某种方式的羁束义务。"
     externalFacts := ["是否需要行政机关内设的多个机构办理", "是否确定一个机构统一受理与统一送达", "是否由地方人民政府两个以上部门分别实施", "本级人民政府采用何种统一办理、联合办理或集中办理方式"] },
   fun multipleInternalAgencies singleIntakeAndDelivery twoOrMoreDepartments jointHandlingOptions => (if multipleInternalAgencies = .established then singleIntakeAndDelivery else .undetermined, if twoOrMoreDepartments = .established then jointHandlingOptions else .undetermined)⟩

/-- 行政机关实施行政许可，不得向申请人提出购买指定商品、接受有偿服务等不正当要求。 -/
@[legal_model] def art27ImproperRequirementsAndStaffBars : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 27) "1"
       "行政机关实施行政许可，不得向申请人提出购买指定商品、接受有偿服务等不正当要求。"
     methods := [.literal, .systematic]
     conclusion := "行政机关实施行政许可，不得向申请人提出购买指定商品、接受有偿服务等不正当要求。"
     scopeNote := "禁止规范作恒等映射不以 .not 倒置：第一分量为行政机关不得向申请人提出购买指定商品、接受有偿服务等不正当要求，以该不正当要求事实成立为触发恒等传播，「等不正当要求」为开放列举由外部核定不臆断穷尽；第二分量为第27条第2款工作人员不得索取或者收受申请人的财物、不得谋取其他利益两项并列禁止合取，按主体与款作用域与第一分量分列，不互推。"
     externalFacts := ["行政机关是否向申请人提出购买指定商品、接受有偿服务等不正当要求", "工作人员是否索取或者收受申请人的财物", "工作人员是否谋取其他利益"] },
   fun improperRequirementToApplicant staffSolicitOrAcceptProperty staffSeekOtherBenefits => (if improperRequirementToApplicant = .established then improperRequirementToApplicant else .undetermined, (staffSolicitOrAcceptProperty).and (staffSeekOtherBenefits))⟩

/-- 专业技术组织及其有关人员对所实施的检验、检测、检疫结论承担法律责任。 -/
@[legal_model] def art28TechnicalOrganizationLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 28) "1"
       "专业技术组织及其有关人员对所实施的检验、检测、检疫结论承担法律责任。"
     methods := [.literal, .systematic]
     conclusion := "专业技术组织及其有关人员对所实施的检验、检测、检疫结论承担法律责任。"
     scopeNote := "专业技术组织及其有关人员对所实施的检验、检测、检疫结论承担法律责任为羁束义务恒等映射，以存在所实施的结论为必要条失败关闭；第28条前段「除法律、行政法规规定由行政机关实施的外，应当逐步由符合法定条件的专业技术组织实施」属逐步推进的倡导性转致，其例外与实施进度由外部核定、不编码为即时羁束义务，也不在本模块重造行政强制法或其他实体规则；责任形式与「符合法定条件」由外部核定。"
     externalFacts := ["是否由专业技术组织实施检验、检测、检疫并形成结论", "专业技术组织及其有关人员是否对该结论承担法律责任"] },
   fun technicalOrganizationConclusion liabilityForConclusion => if technicalOrganizationConclusion = .established then liabilityForConclusion else .undetermined⟩

/-- 公民、法人或者其他组织从事特定活动，依法需要取得行政许可的，应当向行政机关提出申请。 -/
@[legal_model] def art29ApplicationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 29) "1"
       "公民、法人或者其他组织从事特定活动，依法需要取得行政许可的，应当向行政机关提出申请。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织从事特定活动，依法需要取得行政许可的，应当向行政机关提出申请。"
     scopeNote := "以「依法需要取得行政许可」为必要条失败关闭，公民、法人或者其他组织向行政机关提出申请为羁束义务恒等传播；依法需要取得许可的认定由外部核定，不与第30条公示义务或第32条受理处理互推，也不把申请编码为许可必然准予。"
     externalFacts := ["从事特定活动是否依法需要取得行政许可", "是否向行政机关提出申请"] },
   fun activityNeedsLicense applicationToAuthority => if activityNeedsLicense = .established then applicationToAuthority else .undetermined⟩

/-- 申请书需要采用格式文本的，行政机关应当向申请人提供行政许可申请书格式文本。 -/
@[legal_model] def art29FormTextProvisionAndIrrelevanceBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 29) "1"
       "申请书需要采用格式文本的，行政机关应当向申请人提供行政许可申请书格式文本。"
     methods := [.literal, .systematic]
     conclusion := "申请书需要采用格式文本的，行政机关应当向申请人提供行政许可申请书格式文本。"
     scopeNote := "两分量逐分量锁死：第一分量以申请书需要采用格式文本为必要条失败关闭，行政机关向申请人提供行政许可申请书格式文本为羁束义务恒等传播；第二分量为「申请书格式文本中不得包含与申请行政许可事项没有直接关系的内容」的禁止规范，以包含无关内容事实成立为触发恒等映射、不以 .not 倒置；「需要采用格式文本」「没有直接关系」由外部核定，两分量不互推。"
     externalFacts := ["申请书是否需要采用格式文本", "行政机关是否向申请人提供格式文本", "格式文本是否包含与申请行政许可事项没有直接关系的内容"] },
   fun formTextNeeded formatTextProvided formTextIrrelevantContent => (if formTextNeeded = .established then formatTextProvided else .undetermined, if formTextIrrelevantContent = .established then formTextIrrelevantContent else .undetermined)⟩

/-- 申请人可以委托代理人提出行政许可申请。但是，依法应当由申请人到行政机关办公场所提出行政许可申请的除外。 -/
@[legal_model] def art29AgentAndApplicationChannels : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 29) "2"
       "申请人可以委托代理人提出行政许可申请。但是，依法应当由申请人到行政机关办公场所提出行政许可申请的除外。"
     methods := [.literal, .systematic]
     conclusion := "申请人可以委托代理人提出行政许可申请。但是，依法应当由申请人到行政机关办公场所提出行政许可申请的除外。"
     scopeNote := "两分量逐分量锁死：第一分量为可以委托代理人提出申请的裁量授权，以「依法应当由申请人到行政机关办公场所提出行政许可申请的」法定例外作否定排除门控，例外成立时授权不成立（保持未定，不编码为禁止或义务）；第二分量为第29条第3款申请可以通过信函、电报、电传、传真、电子数据交换和电子邮件等方式提出的裁量授权恒等传播，「等方式」为开放列举由外部核定不臆断穷尽。"
     externalFacts := ["是否委托代理人提出行政许可申请", "是否依法应当由申请人到办公场所提出申请", "是否通过信函、电报、电传、传真、电子数据交换和电子邮件等方式提出申请"] },
   fun applicationThroughAgent personalAppearanceRequired applicationByListedChannels => (if (applicationThroughAgent).and ((personalAppearanceRequired).not) = .established then applicationThroughAgent else .undetermined, if applicationByListedChannels = .established then applicationByListedChannels else .undetermined)⟩

/-- 行政机关应当将法律、法规、规章规定的有关行政许可的事项、依据、条件、数量、程序、期限以及需要提交的全部材料的目录和申请书示范文本等在办公场所公示。 -/
@[legal_model] def art30PublicityAndExplanation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 30) "1"
       "行政机关应当将法律、法规、规章规定的有关行政许可的事项、依据、条件、数量、程序、期限以及需要提交的全部材料的目录和申请书示范文本等在办公场所公示。"
     methods := [.literal, .systematic]
     conclusion := "行政机关应当将法律、法规、规章规定的有关行政许可的事项、依据、条件、数量、程序、期限以及需要提交的全部材料的目录和申请书示范文本等在办公场所公示。"
     scopeNote := "两分量逐分量锁死：第一分量为行政机关在办公场所公示法定事项、依据、条件、数量、程序、期限、材料目录和申请书示范文本的羁束义务恒等映射，「等」为开放列举由外部核定不臆断穷尽；第二分量以申请人要求对公示内容予以说明、解释为必要条失败关闭，行政机关应当说明、解释并提供准确、可靠的信息为羁束义务。两项不互推，公示范围与「准确、可靠」由外部核定。"
     externalFacts := ["行政机关是否公示法定事项、依据、条件、数量、程序、期限、材料目录与申请书示范文本", "申请人是否要求对公示内容予以说明、解释", "行政机关是否说明、解释并提供准确、可靠的信息"] },
   fun publicityOfStatutoryItems applicantRequestForExplanation accurateReliableExplanation => (if publicityOfStatutoryItems = .established then publicityOfStatutoryItems else .undetermined, if applicantRequestForExplanation = .established then accurateReliableExplanation else .undetermined)⟩

/-- 申请人申请行政许可，应当如实向行政机关提交有关材料和反映真实情况，并对其申请材料实质内容的真实性负责。 -/
@[legal_model] def art31TruthfulSubmissionAndTechnologyBars : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 31) "1"
       "申请人申请行政许可，应当如实向行政机关提交有关材料和反映真实情况，并对其申请材料实质内容的真实性负责。"
     methods := [.literal, .systematic]
     conclusion := "申请人申请行政许可，应当如实向行政机关提交有关材料和反映真实情况，并对其申请材料实质内容的真实性负责。"
     scopeNote := "多分量逐分量锁死：第一分量为申请人如实提交有关材料、反映真实情况与对申请材料实质内容真实性负责两项羁束义务合取；第二分量为三项禁止规范合取——行政机关不得要求申请人提交与其申请的行政许可事项无关的技术资料和其他材料、不得以转让技术作为取得行政许可的条件、不得在实施行政许可过程中直接或者间接地要求转让技术（第31条第2款），均以相应事实成立为触发恒等传播、不以 .not 倒置；「实质内容」「无关」「直接或者间接」由外部核定。"
     externalFacts := ["申请人是否如实提交材料并反映真实情况", "是否对申请材料实质内容的真实性负责", "行政机关是否要求提交无关的技术资料和其他材料", "是否以转让技术作为取得行政许可的条件", "是否直接或者间接地要求转让技术"] },
   fun truthfulMaterialsAndTrueFacts responsibilityForSubstantiveTruth irrelevantMaterialsRequested technologyTransferAsCondition technologyTransferDemand => ((truthfulMaterialsAndTrueFacts).and (responsibilityForSubstantiveTruth), ((irrelevantMaterialsRequested).and (technologyTransferAsCondition)).and (technologyTransferDemand))⟩

theorem art9_transfer_bar_and_statutory_exception_states :
    (art9TransferBarAndStatutoryException.expected .established .established .established).1 = .established ∧ (art9TransferBarAndStatutoryException.expected .established .established .established).2 = .established ∧
    (art9TransferBarAndStatutoryException.expected .established .negated .established).1 = .undetermined ∧ (art9TransferBarAndStatutoryException.expected .established .negated .established).2 = .established ∧
    (art9TransferBarAndStatutoryException.expected .established .established .undetermined).1 = .established ∧ (art9TransferBarAndStatutoryException.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art9_transfer_bar_and_statutory_exception_components_distinct :
    (art9TransferBarAndStatutoryException.expected .established .established .negated).1 = .established ∧ (art9TransferBarAndStatutoryException.expected .established .established .negated).2 = .undetermined := by decide

theorem art9_transfer_bar_and_statutory_exception_gate_undetermined_witness :
    (art9TransferBarAndStatutoryException.expected .undetermined .established .established).1 = .undetermined ∧ (art9TransferBarAndStatutoryException.expected .undetermined .established .established).2 = .established ∧
    (art9TransferBarAndStatutoryException.expected .established .undetermined .established).1 = .undetermined ∧ (art9TransferBarAndStatutoryException.expected .established .undetermined .established).2 = .established ∧
    (art9TransferBarAndStatutoryException.expected .undetermined .undetermined .established).1 = .undetermined ∧ (art9TransferBarAndStatutoryException.expected .undetermined .undetermined .established).2 = .established ∧
    (art9TransferBarAndStatutoryException.expected .established .established .undetermined).1 = .established ∧ (art9TransferBarAndStatutoryException.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art9_transfer_bar_and_statutory_exception_provision_article : art9TransferBarAndStatutoryException.provision.article = .ordinary 9 := by decide

theorem art10_government_supervision_duty_states :
    art10GovernmentSupervisionDuty.expected .established = .established ∧
    art10GovernmentSupervisionDuty.expected .negated = .undetermined ∧
    art10GovernmentSupervisionDuty.expected .undetermined = .undetermined := by decide

theorem art10_government_supervision_duty_established_iff (countyLevelGovernmentSupervisionSystem : FactStatus) :
    art10GovernmentSupervisionDuty.expected countyLevelGovernmentSupervisionSystem = .established ↔ (countyLevelGovernmentSupervisionSystem = .established ∧ countyLevelGovernmentSupervisionSystem = .established) := by
  cases countyLevelGovernmentSupervisionSystem <;> decide

theorem art10_government_supervision_duty_negated_iff (countyLevelGovernmentSupervisionSystem : FactStatus) :
    art10GovernmentSupervisionDuty.expected countyLevelGovernmentSupervisionSystem = .negated ↔ (countyLevelGovernmentSupervisionSystem = .established ∧ countyLevelGovernmentSupervisionSystem = .negated) := by
  cases countyLevelGovernmentSupervisionSystem <;> decide

theorem art10_government_supervision_duty_gate_undetermined_witness :
    art10GovernmentSupervisionDuty.expected .undetermined = .undetermined := by decide

theorem art10_government_supervision_duty_provision_article : art10GovernmentSupervisionDuty.provision.article = .ordinary 10 := by decide

theorem art10_authority_activity_supervision_states :
    art10AuthorityActivitySupervision.expected .established = .established ∧
    art10AuthorityActivitySupervision.expected .negated = .undetermined ∧
    art10AuthorityActivitySupervision.expected .undetermined = .undetermined := by decide

theorem art10_authority_activity_supervision_established_iff (authoritySupervisionOfLicensedActivity : FactStatus) :
    art10AuthorityActivitySupervision.expected authoritySupervisionOfLicensedActivity = .established ↔ (authoritySupervisionOfLicensedActivity = .established ∧ authoritySupervisionOfLicensedActivity = .established) := by
  cases authoritySupervisionOfLicensedActivity <;> decide

theorem art10_authority_activity_supervision_negated_iff (authoritySupervisionOfLicensedActivity : FactStatus) :
    art10AuthorityActivitySupervision.expected authoritySupervisionOfLicensedActivity = .negated ↔ (authoritySupervisionOfLicensedActivity = .established ∧ authoritySupervisionOfLicensedActivity = .negated) := by
  cases authoritySupervisionOfLicensedActivity <;> decide

theorem art10_authority_activity_supervision_gate_undetermined_witness :
    art10AuthorityActivitySupervision.expected .undetermined = .undetermined := by decide

theorem art10_authority_activity_supervision_provision_article : art10AuthorityActivitySupervision.provision.article = .ordinary 10 := by decide

theorem art12_settable_matters_discretion_states :
    art12SettableMattersDiscretion.expected .established .established = .established ∧
    art12SettableMattersDiscretion.expected .established .negated = .negated ∧
    art12SettableMattersDiscretion.expected .established .undetermined = .undetermined := by decide

theorem art12_settable_matters_discretion_established_iff (mattersListedInArticle12 : FactStatus) (licenseEstablishment : FactStatus) :
    art12SettableMattersDiscretion.expected mattersListedInArticle12 licenseEstablishment = .established ↔ (mattersListedInArticle12 = .established ∧ licenseEstablishment = .established) := by
  cases mattersListedInArticle12 <;> cases licenseEstablishment <;> decide

theorem art12_settable_matters_discretion_negated_iff (mattersListedInArticle12 : FactStatus) (licenseEstablishment : FactStatus) :
    art12SettableMattersDiscretion.expected mattersListedInArticle12 licenseEstablishment = .negated ↔ (mattersListedInArticle12 = .established ∧ licenseEstablishment = .negated) := by
  cases mattersListedInArticle12 <;> cases licenseEstablishment <;> decide

theorem art12_settable_matters_discretion_gate_undetermined_witness :
    art12SettableMattersDiscretion.expected .undetermined .established = .undetermined := by decide

theorem art12_settable_matters_discretion_provision_article : art12SettableMattersDiscretion.provision.article = .ordinary 12 := by decide

theorem art13_alternatives_to_licensing_states :
    art13AlternativesToLicensing.expected .established .established .established .established .established = .established ∧
    art13AlternativesToLicensing.expected .established .negated .negated .negated .negated = .undetermined ∧
    art13AlternativesToLicensing.expected .established .established .established .established .undetermined = .established := by decide

theorem art13_alternatives_to_licensing_gate_undetermined_witness :
    art13AlternativesToLicensing.expected .undetermined .established .established .established .established = .undetermined ∧
    art13AlternativesToLicensing.expected .established .undetermined .established .established .established = .established ∧
    art13AlternativesToLicensing.expected .established .established .established .established .undetermined = .established ∧
    art13AlternativesToLicensing.expected .established .established .undetermined .established .established = .established ∧
    art13AlternativesToLicensing.expected .established .established .established .undetermined .established = .established ∧
    art13AlternativesToLicensing.expected .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide

theorem art13_alternatives_to_licensing_provision_article : art13AlternativesToLicensing.provision.article = .ordinary 13 := by decide

theorem art14_law_and_regulation_authority_states :
    (art14LawAndRegulationAuthority.expected .established .established .established .established).1 = .established ∧ (art14LawAndRegulationAuthority.expected .established .established .established .established).2 = .established ∧
    (art14LawAndRegulationAuthority.expected .established .negated .established .established).1 = .negated ∧ (art14LawAndRegulationAuthority.expected .established .negated .established .established).2 = .established ∧
    (art14LawAndRegulationAuthority.expected .established .undetermined .established .established).1 = .undetermined ∧ (art14LawAndRegulationAuthority.expected .established .undetermined .established .established).2 = .established ∧
    (art14LawAndRegulationAuthority.expected .established .established .established .undetermined).1 = .established ∧ (art14LawAndRegulationAuthority.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art14_law_and_regulation_authority_components_distinct :
    (art14LawAndRegulationAuthority.expected .established .established .established .negated).1 = .established ∧ (art14LawAndRegulationAuthority.expected .established .established .established .negated).2 = .negated := by decide

theorem art14_law_and_regulation_authority_gate_undetermined_witness :
    (art14LawAndRegulationAuthority.expected .undetermined .established .established .established).1 = .undetermined ∧ (art14LawAndRegulationAuthority.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art14LawAndRegulationAuthority.expected .established .established .undetermined .established).1 = .established ∧ (art14LawAndRegulationAuthority.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art14LawAndRegulationAuthority.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art14LawAndRegulationAuthority.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art14_law_and_regulation_authority_provision_article : art14LawAndRegulationAuthority.provision.article = .ordinary 14 := by decide

theorem art14_state_council_decision_authority_states :
    art14StateCouncilDecisionAuthority.expected .established .established = .established ∧
    art14StateCouncilDecisionAuthority.expected .established .negated = .negated ∧
    art14StateCouncilDecisionAuthority.expected .established .undetermined = .undetermined := by decide

theorem art14_state_council_decision_authority_established_iff (necessity : FactStatus) (stateCouncilDecisionEstablishesLicense : FactStatus) :
    art14StateCouncilDecisionAuthority.expected necessity stateCouncilDecisionEstablishesLicense = .established ↔ (necessity = .established ∧ stateCouncilDecisionEstablishesLicense = .established) := by
  cases necessity <;> cases stateCouncilDecisionEstablishesLicense <;> decide

theorem art14_state_council_decision_authority_negated_iff (necessity : FactStatus) (stateCouncilDecisionEstablishesLicense : FactStatus) :
    art14StateCouncilDecisionAuthority.expected necessity stateCouncilDecisionEstablishesLicense = .negated ↔ (necessity = .established ∧ stateCouncilDecisionEstablishesLicense = .negated) := by
  cases necessity <;> cases stateCouncilDecisionEstablishesLicense <;> decide

theorem art14_state_council_decision_authority_gate_undetermined_witness :
    art14StateCouncilDecisionAuthority.expected .undetermined .established = .undetermined := by decide

theorem art14_state_council_decision_authority_provision_article : art14StateCouncilDecisionAuthority.provision.article = .ordinary 14 := by decide

theorem art14_state_council_follow_up_duty_states :
    (art14StateCouncilFollowUpDuty.expected .established .negated .established .established).1 = .established ∧ (art14StateCouncilFollowUpDuty.expected .established .negated .established .established).2 = .negated ∧
    (art14StateCouncilFollowUpDuty.expected .established .negated .negated .negated).1 = .negated ∧ (art14StateCouncilFollowUpDuty.expected .established .negated .negated .negated).2 = .negated ∧
    (art14StateCouncilFollowUpDuty.expected .established .established .established .established).1 = .undetermined ∧ (art14StateCouncilFollowUpDuty.expected .established .established .established .established).2 = .established ∧
    (art14StateCouncilFollowUpDuty.expected .established .established .established .undetermined).1 = .undetermined ∧ (art14StateCouncilFollowUpDuty.expected .established .established .established .undetermined).2 = .established := by decide

theorem art14_state_council_follow_up_duty_components_distinct :
    (art14StateCouncilFollowUpDuty.expected .established .established .established .established).1 = .undetermined ∧ (art14StateCouncilFollowUpDuty.expected .established .established .established .established).2 = .established := by decide

theorem art14_state_council_follow_up_duty_gate_undetermined_witness :
    (art14StateCouncilFollowUpDuty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art14StateCouncilFollowUpDuty.expected .undetermined .established .established .established).2 = .established ∧
    (art14StateCouncilFollowUpDuty.expected .established .undetermined .established .established).1 = .undetermined ∧ (art14StateCouncilFollowUpDuty.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art14StateCouncilFollowUpDuty.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art14StateCouncilFollowUpDuty.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art14_state_council_follow_up_duty_provision_article : art14StateCouncilFollowUpDuty.provision.article = .ordinary 14 := by decide

theorem art15_local_regulation_authority_states :
    art15LocalRegulationAuthority.expected .established .established .established = .established ∧
    art15LocalRegulationAuthority.expected .established .established .negated = .negated ∧
    art15LocalRegulationAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art15_local_regulation_authority_established_iff (article12Matters : FactStatus) (noLawAndRegulation : FactStatus) (localRegulationEstablishesLicense : FactStatus) :
    art15LocalRegulationAuthority.expected article12Matters noLawAndRegulation localRegulationEstablishesLicense = .established ↔ ((article12Matters = .established ∧ noLawAndRegulation = .established) ∧ localRegulationEstablishesLicense = .established) := by
  cases article12Matters <;> cases noLawAndRegulation <;> cases localRegulationEstablishesLicense <;> decide

theorem art15_local_regulation_authority_negated_iff (article12Matters : FactStatus) (noLawAndRegulation : FactStatus) (localRegulationEstablishesLicense : FactStatus) :
    art15LocalRegulationAuthority.expected article12Matters noLawAndRegulation localRegulationEstablishesLicense = .negated ↔ ((article12Matters = .established ∧ noLawAndRegulation = .established) ∧ localRegulationEstablishesLicense = .negated) := by
  cases article12Matters <;> cases noLawAndRegulation <;> cases localRegulationEstablishesLicense <;> decide

theorem art15_local_regulation_authority_gate_undetermined_witness :
    art15LocalRegulationAuthority.expected .undetermined .established .established = .undetermined ∧
    art15LocalRegulationAuthority.expected .established .undetermined .established = .undetermined ∧
    art15LocalRegulationAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art15_local_regulation_authority_provision_article : art15LocalRegulationAuthority.provision.article = .ordinary 15 := by decide

theorem art15_provisional_rule_authority_states :
    art15ProvisionalRuleAuthority.expected .established .established .established .established = .established ∧
    art15ProvisionalRuleAuthority.expected .established .established .established .negated = .negated ∧
    art15ProvisionalRuleAuthority.expected .established .established .established .undetermined = .undetermined := by decide

theorem art15_provisional_rule_authority_established_iff (noLawRegulationLocalRegulation : FactStatus) (administrativeNeed : FactStatus) (immediateImplementationNeeded : FactStatus) (provincialRuleProvisionalLicense : FactStatus) :
    art15ProvisionalRuleAuthority.expected noLawRegulationLocalRegulation administrativeNeed immediateImplementationNeeded provincialRuleProvisionalLicense = .established ↔ (((noLawRegulationLocalRegulation = .established ∧ administrativeNeed = .established) ∧ immediateImplementationNeeded = .established) ∧ provincialRuleProvisionalLicense = .established) := by
  cases noLawRegulationLocalRegulation <;> cases administrativeNeed <;> cases immediateImplementationNeeded <;> cases provincialRuleProvisionalLicense <;> decide

theorem art15_provisional_rule_authority_gate_undetermined_witness :
    art15ProvisionalRuleAuthority.expected .established .undetermined .established .established = .undetermined ∧
    art15ProvisionalRuleAuthority.expected .established .established .undetermined .established = .undetermined ∧
    art15ProvisionalRuleAuthority.expected .undetermined .established .established .established = .undetermined ∧
    art15ProvisionalRuleAuthority.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art15_provisional_rule_authority_provision_article : art15ProvisionalRuleAuthority.provision.article = .ordinary 15 := by decide

theorem art15_provisional_renewal_duty_states :
    art15ProvisionalRenewalDuty.expected .established .established .established = .established ∧
    art15ProvisionalRenewalDuty.expected .established .established .negated = .negated ∧
    art15ProvisionalRenewalDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art15_provisional_renewal_duty_established_iff (provisionalLicenseOneYearImplemented : FactStatus) (continuedImplementationNeeded : FactStatus) (requestLocalRegulation : FactStatus) :
    art15ProvisionalRenewalDuty.expected provisionalLicenseOneYearImplemented continuedImplementationNeeded requestLocalRegulation = .established ↔ ((provisionalLicenseOneYearImplemented = .established ∧ continuedImplementationNeeded = .established) ∧ requestLocalRegulation = .established) := by
  cases provisionalLicenseOneYearImplemented <;> cases continuedImplementationNeeded <;> cases requestLocalRegulation <;> decide

theorem art15_provisional_renewal_duty_negated_iff (provisionalLicenseOneYearImplemented : FactStatus) (continuedImplementationNeeded : FactStatus) (requestLocalRegulation : FactStatus) :
    art15ProvisionalRenewalDuty.expected provisionalLicenseOneYearImplemented continuedImplementationNeeded requestLocalRegulation = .negated ↔ ((provisionalLicenseOneYearImplemented = .established ∧ continuedImplementationNeeded = .established) ∧ requestLocalRegulation = .negated) := by
  cases provisionalLicenseOneYearImplemented <;> cases continuedImplementationNeeded <;> cases requestLocalRegulation <;> decide

theorem art15_provisional_renewal_duty_gate_undetermined_witness :
    art15ProvisionalRenewalDuty.expected .established .undetermined .established = .undetermined ∧
    art15ProvisionalRenewalDuty.expected .undetermined .established .established = .undetermined ∧
    art15ProvisionalRenewalDuty.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art15_provisional_renewal_duty_provision_article : art15ProvisionalRenewalDuty.provision.article = .ordinary 15 := by decide

theorem art15_uniform_qualification_and_registration_bars_states :
    (art15UniformQualificationAndRegistrationBars.expected .established .established).1 = .established ∧ (art15UniformQualificationAndRegistrationBars.expected .established .established).2 = .established ∧
    (art15UniformQualificationAndRegistrationBars.expected .negated .established).1 = .undetermined ∧ (art15UniformQualificationAndRegistrationBars.expected .negated .established).2 = .established ∧
    (art15UniformQualificationAndRegistrationBars.expected .established .undetermined).1 = .established ∧ (art15UniformQualificationAndRegistrationBars.expected .established .undetermined).2 = .undetermined := by decide

theorem art15_uniform_qualification_and_registration_bars_components_distinct :
    (art15UniformQualificationAndRegistrationBars.expected .established .negated).1 = .established ∧ (art15UniformQualificationAndRegistrationBars.expected .established .negated).2 = .undetermined := by decide

theorem art15_uniform_qualification_and_registration_bars_gate_undetermined_witness :
    (art15UniformQualificationAndRegistrationBars.expected .undetermined .established).1 = .undetermined ∧ (art15UniformQualificationAndRegistrationBars.expected .undetermined .established).2 = .established ∧
    (art15UniformQualificationAndRegistrationBars.expected .established .undetermined).1 = .established ∧ (art15UniformQualificationAndRegistrationBars.expected .established .undetermined).2 = .undetermined := by decide

theorem art15_uniform_qualification_and_registration_bars_provision_article : art15UniformQualificationAndRegistrationBars.provision.article = .ordinary 15 := by decide

theorem art15_regional_restriction_bars_states :
    (art15RegionalRestrictionBars.expected .established .established).1 = .established ∧ (art15RegionalRestrictionBars.expected .established .established).2 = .established ∧
    (art15RegionalRestrictionBars.expected .negated .established).1 = .undetermined ∧ (art15RegionalRestrictionBars.expected .negated .established).2 = .established ∧
    (art15RegionalRestrictionBars.expected .established .undetermined).1 = .established ∧ (art15RegionalRestrictionBars.expected .established .undetermined).2 = .undetermined := by decide

theorem art15_regional_restriction_bars_components_distinct :
    (art15RegionalRestrictionBars.expected .established .negated).1 = .established ∧ (art15RegionalRestrictionBars.expected .established .negated).2 = .undetermined := by decide

theorem art15_regional_restriction_bars_gate_undetermined_witness :
    (art15RegionalRestrictionBars.expected .undetermined .established).1 = .undetermined ∧ (art15RegionalRestrictionBars.expected .undetermined .established).2 = .established ∧
    (art15RegionalRestrictionBars.expected .established .undetermined).1 = .established ∧ (art15RegionalRestrictionBars.expected .established .undetermined).2 = .undetermined := by decide

theorem art15_regional_restriction_bars_provision_article : art15RegionalRestrictionBars.provision.article = .ordinary 15 := by decide

theorem art16_admin_regulation_specifics_states :
    art16AdminRegulationSpecifics.expected .established .established = .established ∧
    art16AdminRegulationSpecifics.expected .established .negated = .negated ∧
    art16AdminRegulationSpecifics.expected .established .undetermined = .undetermined := by decide

theorem art16_admin_regulation_specifics_established_iff (withinLawEstablishedScope : FactStatus) (adminRegulationSpecificProvision : FactStatus) :
    art16AdminRegulationSpecifics.expected withinLawEstablishedScope adminRegulationSpecificProvision = .established ↔ (withinLawEstablishedScope = .established ∧ adminRegulationSpecificProvision = .established) := by
  cases withinLawEstablishedScope <;> cases adminRegulationSpecificProvision <;> decide

theorem art16_admin_regulation_specifics_negated_iff (withinLawEstablishedScope : FactStatus) (adminRegulationSpecificProvision : FactStatus) :
    art16AdminRegulationSpecifics.expected withinLawEstablishedScope adminRegulationSpecificProvision = .negated ↔ (withinLawEstablishedScope = .established ∧ adminRegulationSpecificProvision = .negated) := by
  cases withinLawEstablishedScope <;> cases adminRegulationSpecificProvision <;> decide

theorem art16_admin_regulation_specifics_gate_undetermined_witness :
    art16AdminRegulationSpecifics.expected .undetermined .established = .undetermined := by decide

theorem art16_admin_regulation_specifics_provision_article : art16AdminRegulationSpecifics.provision.article = .ordinary 16 := by decide

theorem art16_local_regulation_specifics_states :
    art16LocalRegulationSpecifics.expected .established .established = .established ∧
    art16LocalRegulationSpecifics.expected .established .negated = .negated ∧
    art16LocalRegulationSpecifics.expected .established .undetermined = .undetermined := by decide

theorem art16_local_regulation_specifics_established_iff (withinLawOrRegulationScope : FactStatus) (localRegulationSpecificProvision : FactStatus) :
    art16LocalRegulationSpecifics.expected withinLawOrRegulationScope localRegulationSpecificProvision = .established ↔ (withinLawOrRegulationScope = .established ∧ localRegulationSpecificProvision = .established) := by
  cases withinLawOrRegulationScope <;> cases localRegulationSpecificProvision <;> decide

theorem art16_local_regulation_specifics_negated_iff (withinLawOrRegulationScope : FactStatus) (localRegulationSpecificProvision : FactStatus) :
    art16LocalRegulationSpecifics.expected withinLawOrRegulationScope localRegulationSpecificProvision = .negated ↔ (withinLawOrRegulationScope = .established ∧ localRegulationSpecificProvision = .negated) := by
  cases withinLawOrRegulationScope <;> cases localRegulationSpecificProvision <;> decide

theorem art16_local_regulation_specifics_gate_undetermined_witness :
    art16LocalRegulationSpecifics.expected .undetermined .established = .undetermined := by decide

theorem art16_local_regulation_specifics_provision_article : art16LocalRegulationSpecifics.provision.article = .ordinary 16 := by decide

theorem art16_rule_specifics_states :
    art16RuleSpecifics.expected .established .established = .established ∧
    art16RuleSpecifics.expected .established .negated = .negated ∧
    art16RuleSpecifics.expected .established .undetermined = .undetermined := by decide

theorem art16_rule_specifics_established_iff (withinUpperLawScope : FactStatus) (ruleSpecificProvision : FactStatus) :
    art16RuleSpecifics.expected withinUpperLawScope ruleSpecificProvision = .established ↔ (withinUpperLawScope = .established ∧ ruleSpecificProvision = .established) := by
  cases withinUpperLawScope <;> cases ruleSpecificProvision <;> decide

theorem art16_rule_specifics_negated_iff (withinUpperLawScope : FactStatus) (ruleSpecificProvision : FactStatus) :
    art16RuleSpecifics.expected withinUpperLawScope ruleSpecificProvision = .negated ↔ (withinUpperLawScope = .established ∧ ruleSpecificProvision = .negated) := by
  cases withinUpperLawScope <;> cases ruleSpecificProvision <;> decide

theorem art16_rule_specifics_gate_undetermined_witness :
    art16RuleSpecifics.expected .undetermined .established = .undetermined := by decide

theorem art16_rule_specifics_provision_article : art16RuleSpecifics.provision.article = .ordinary 16 := by decide

theorem art16_no_additional_license_or_conditions_states :
    (art16NoAdditionalLicenseOrConditions.expected .established .established).1 = .established ∧ (art16NoAdditionalLicenseOrConditions.expected .established .established).2 = .established ∧
    (art16NoAdditionalLicenseOrConditions.expected .negated .established).1 = .undetermined ∧ (art16NoAdditionalLicenseOrConditions.expected .negated .established).2 = .established ∧
    (art16NoAdditionalLicenseOrConditions.expected .established .undetermined).1 = .established ∧ (art16NoAdditionalLicenseOrConditions.expected .established .undetermined).2 = .undetermined := by decide

theorem art16_no_additional_license_or_conditions_components_distinct :
    (art16NoAdditionalLicenseOrConditions.expected .established .negated).1 = .established ∧ (art16NoAdditionalLicenseOrConditions.expected .established .negated).2 = .undetermined := by decide

theorem art16_no_additional_license_or_conditions_gate_undetermined_witness :
    (art16NoAdditionalLicenseOrConditions.expected .undetermined .established).1 = .undetermined ∧ (art16NoAdditionalLicenseOrConditions.expected .undetermined .established).2 = .established ∧
    (art16NoAdditionalLicenseOrConditions.expected .established .undetermined).1 = .established ∧ (art16NoAdditionalLicenseOrConditions.expected .established .undetermined).2 = .undetermined := by decide

theorem art16_no_additional_license_or_conditions_provision_article : art16NoAdditionalLicenseOrConditions.provision.article = .ordinary 16 := by decide

theorem art17_other_normative_documents_bar_states :
    art17OtherNormativeDocumentsBar.expected .established .established = .established ∧
    art17OtherNormativeDocumentsBar.expected .established .negated = .negated ∧
    art17OtherNormativeDocumentsBar.expected .established .undetermined = .undetermined := by decide

theorem art17_other_normative_documents_bar_established_iff (outsideArticles14And15 : FactStatus) (otherDocumentEstablishesLicense : FactStatus) :
    art17OtherNormativeDocumentsBar.expected outsideArticles14And15 otherDocumentEstablishesLicense = .established ↔ (outsideArticles14And15 = .established ∧ otherDocumentEstablishesLicense = .established) := by
  cases outsideArticles14And15 <;> cases otherDocumentEstablishesLicense <;> decide

theorem art17_other_normative_documents_bar_negated_iff (outsideArticles14And15 : FactStatus) (otherDocumentEstablishesLicense : FactStatus) :
    art17OtherNormativeDocumentsBar.expected outsideArticles14And15 otherDocumentEstablishesLicense = .negated ↔ (outsideArticles14And15 = .established ∧ otherDocumentEstablishesLicense = .negated) := by
  cases outsideArticles14And15 <;> cases otherDocumentEstablishesLicense <;> decide

theorem art17_other_normative_documents_bar_gate_undetermined_witness :
    art17OtherNormativeDocumentsBar.expected .undetermined .established = .undetermined := by decide

theorem art17_other_normative_documents_bar_provision_article : art17OtherNormativeDocumentsBar.provision.article = .ordinary 17 := by decide

theorem art18_required_setting_elements_states :
    art18RequiredSettingElements.expected .established .established .established .established .established = .established ∧
    art18RequiredSettingElements.expected .established .established .established .established .negated = .undetermined ∧
    art18RequiredSettingElements.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art18_required_setting_elements_gate_undetermined_witness :
    art18RequiredSettingElements.expected .established .established .undetermined .established .established = .undetermined ∧
    art18RequiredSettingElements.expected .established .undetermined .established .established .established = .undetermined ∧
    art18RequiredSettingElements.expected .undetermined .established .established .established .established = .undetermined ∧
    art18RequiredSettingElements.expected .established .established .established .undetermined .established = .undetermined ∧
    art18RequiredSettingElements.expected .established .established .established .established .undetermined = .undetermined ∧
    art18RequiredSettingElements.expected .undetermined .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide

theorem art18_required_setting_elements_provision_article : art18RequiredSettingElements.provision.article = .ordinary 18 := by decide

theorem art19_drafting_hearing_and_explanation_duty_states :
    art19DraftingHearingAndExplanationDuty.expected .established .established .established = .established ∧
    art19DraftingHearingAndExplanationDuty.expected .established .established .negated = .negated ∧
    art19DraftingHearingAndExplanationDuty.expected .established .established .undetermined = .undetermined := by decide

theorem art19_drafting_hearing_and_explanation_duty_established_iff (draftingProposalToEstablishLicense : FactStatus) (hearingOrSymposiumOpinions : FactStatus) (explanationToEnactingBody : FactStatus) :
    art19DraftingHearingAndExplanationDuty.expected draftingProposalToEstablishLicense hearingOrSymposiumOpinions explanationToEnactingBody = .established ↔ (draftingProposalToEstablishLicense = .established ∧ (hearingOrSymposiumOpinions = .established ∧ explanationToEnactingBody = .established)) := by
  cases draftingProposalToEstablishLicense <;> cases hearingOrSymposiumOpinions <;> cases explanationToEnactingBody <;> decide

theorem art19_drafting_hearing_and_explanation_duty_negated_iff (draftingProposalToEstablishLicense : FactStatus) (hearingOrSymposiumOpinions : FactStatus) (explanationToEnactingBody : FactStatus) :
    art19DraftingHearingAndExplanationDuty.expected draftingProposalToEstablishLicense hearingOrSymposiumOpinions explanationToEnactingBody = .negated ↔ (draftingProposalToEstablishLicense = .established ∧ (hearingOrSymposiumOpinions = .negated ∨ explanationToEnactingBody = .negated)) := by
  cases draftingProposalToEstablishLicense <;> cases hearingOrSymposiumOpinions <;> cases explanationToEnactingBody <;> decide

theorem art19_drafting_hearing_and_explanation_duty_gate_undetermined_witness :
    art19DraftingHearingAndExplanationDuty.expected .undetermined .established .established = .undetermined := by decide

theorem art19_drafting_hearing_and_explanation_duty_provision_article : art19DraftingHearingAndExplanationDuty.provision.article = .ordinary 19 := by decide

theorem art20_setting_evaluation_and_amendment_states :
    (art20SettingEvaluationAndAmendment.expected .established .established .established).1 = .established ∧ (art20SettingEvaluationAndAmendment.expected .established .established .established).2 = .established ∧
    (art20SettingEvaluationAndAmendment.expected .negated .established .established).1 = .undetermined ∧ (art20SettingEvaluationAndAmendment.expected .negated .established .established).2 = .established ∧
    (art20SettingEvaluationAndAmendment.expected .established .established .undetermined).1 = .established ∧ (art20SettingEvaluationAndAmendment.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art20_setting_evaluation_and_amendment_components_distinct :
    (art20SettingEvaluationAndAmendment.expected .established .established .negated).1 = .established ∧ (art20SettingEvaluationAndAmendment.expected .established .established .negated).2 = .negated := by decide

theorem art20_setting_evaluation_and_amendment_gate_undetermined_witness :
    (art20SettingEvaluationAndAmendment.expected .undetermined .established .established).1 = .undetermined ∧ (art20SettingEvaluationAndAmendment.expected .undetermined .established .established).2 = .established ∧
    (art20SettingEvaluationAndAmendment.expected .established .undetermined .established).1 = .established ∧ (art20SettingEvaluationAndAmendment.expected .established .undetermined .established).2 = .undetermined := by decide

theorem art20_setting_evaluation_and_amendment_provision_article : art20SettingEvaluationAndAmendment.provision.article = .ordinary 20 := by decide

theorem art20_implementation_evaluation_right_states :
    art20ImplementationEvaluationRight.expected .established .established = .established ∧
    art20ImplementationEvaluationRight.expected .established .negated = .negated ∧
    art20ImplementationEvaluationRight.expected .established .undetermined = .undetermined := by decide

theorem art20_implementation_evaluation_right_established_iff (implementationBodyEvaluation : FactStatus) (reportToSettingBody : FactStatus) :
    art20ImplementationEvaluationRight.expected implementationBodyEvaluation reportToSettingBody = .established ↔ (implementationBodyEvaluation = .established ∧ reportToSettingBody = .established) := by
  cases implementationBodyEvaluation <;> cases reportToSettingBody <;> decide

theorem art20_implementation_evaluation_right_negated_iff (implementationBodyEvaluation : FactStatus) (reportToSettingBody : FactStatus) :
    art20ImplementationEvaluationRight.expected implementationBodyEvaluation reportToSettingBody = .negated ↔ (implementationBodyEvaluation = .established ∧ reportToSettingBody = .negated) := by
  cases implementationBodyEvaluation <;> cases reportToSettingBody <;> decide

theorem art20_implementation_evaluation_right_gate_undetermined_witness :
    art20ImplementationEvaluationRight.expected .undetermined .established = .undetermined := by decide

theorem art20_implementation_evaluation_right_provision_article : art20ImplementationEvaluationRight.provision.article = .ordinary 20 := by decide

theorem art20_public_suggestion_right_states :
    art20PublicSuggestionRight.expected .established = .established ∧
    art20PublicSuggestionRight.expected .negated = .undetermined ∧
    art20PublicSuggestionRight.expected .undetermined = .undetermined := by decide

theorem art20_public_suggestion_right_established_iff (citizenSuggestionsOnSettingAndImplementation : FactStatus) :
    art20PublicSuggestionRight.expected citizenSuggestionsOnSettingAndImplementation = .established ↔ (citizenSuggestionsOnSettingAndImplementation = .established ∧ citizenSuggestionsOnSettingAndImplementation = .established) := by
  cases citizenSuggestionsOnSettingAndImplementation <;> decide

theorem art20_public_suggestion_right_negated_iff (citizenSuggestionsOnSettingAndImplementation : FactStatus) :
    art20PublicSuggestionRight.expected citizenSuggestionsOnSettingAndImplementation = .negated ↔ (citizenSuggestionsOnSettingAndImplementation = .established ∧ citizenSuggestionsOnSettingAndImplementation = .negated) := by
  cases citizenSuggestionsOnSettingAndImplementation <;> decide

theorem art20_public_suggestion_right_gate_undetermined_witness :
    art20PublicSuggestionRight.expected .undetermined = .undetermined := by decide

theorem art20_public_suggestion_right_provision_article : art20PublicSuggestionRight.provision.article = .ordinary 20 := by decide

theorem art21_suspend_license_by_state_council_approval_states :
    art21SuspendLicenseByStateCouncilApproval.expected .established .established .established .established = .established ∧
    art21SuspendLicenseByStateCouncilApproval.expected .established .established .established .negated = .negated ∧
    art21SuspendLicenseByStateCouncilApproval.expected .established .established .established .undetermined = .undetermined := by decide

theorem art21_suspend_license_by_state_council_approval_established_iff (economicAffairsLicenseByRegulation : FactStatus) (regionalConditionsAndArticle13Sufficiency : FactStatus) (stateCouncilApproval : FactStatus) (suspendInRegion : FactStatus) :
    art21SuspendLicenseByStateCouncilApproval.expected economicAffairsLicenseByRegulation regionalConditionsAndArticle13Sufficiency stateCouncilApproval suspendInRegion = .established ↔ (((economicAffairsLicenseByRegulation = .established ∧ regionalConditionsAndArticle13Sufficiency = .established) ∧ stateCouncilApproval = .established) ∧ suspendInRegion = .established) := by
  cases economicAffairsLicenseByRegulation <;> cases regionalConditionsAndArticle13Sufficiency <;> cases stateCouncilApproval <;> cases suspendInRegion <;> decide

theorem art21_suspend_license_by_state_council_approval_gate_undetermined_witness :
    art21SuspendLicenseByStateCouncilApproval.expected .undetermined .established .established .established = .undetermined ∧
    art21SuspendLicenseByStateCouncilApproval.expected .established .undetermined .established .established = .undetermined ∧
    art21SuspendLicenseByStateCouncilApproval.expected .established .established .undetermined .established = .undetermined ∧
    art21SuspendLicenseByStateCouncilApproval.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art21_suspend_license_by_state_council_approval_provision_article : art21SuspendLicenseByStateCouncilApproval.provision.article = .ordinary 21 := by decide

theorem art22_authority_within_statutory_power_states :
    art22AuthorityWithinStatutoryPower.expected .established .established .established = .established ∧
    art22AuthorityWithinStatutoryPower.expected .established .established .negated = .negated ∧
    art22AuthorityWithinStatutoryPower.expected .established .established .undetermined = .undetermined := by decide

theorem art22_authority_within_statutory_power_established_iff (authorityWithLicensingPower : FactStatus) (withinStatutoryFunctions : FactStatus) (licenseImplementation : FactStatus) :
    art22AuthorityWithinStatutoryPower.expected authorityWithLicensingPower withinStatutoryFunctions licenseImplementation = .established ↔ ((authorityWithLicensingPower = .established ∧ withinStatutoryFunctions = .established) ∧ licenseImplementation = .established) := by
  cases authorityWithLicensingPower <;> cases withinStatutoryFunctions <;> cases licenseImplementation <;> decide

theorem art22_authority_within_statutory_power_negated_iff (authorityWithLicensingPower : FactStatus) (withinStatutoryFunctions : FactStatus) (licenseImplementation : FactStatus) :
    art22AuthorityWithinStatutoryPower.expected authorityWithLicensingPower withinStatutoryFunctions licenseImplementation = .negated ↔ ((authorityWithLicensingPower = .established ∧ withinStatutoryFunctions = .established) ∧ licenseImplementation = .negated) := by
  cases authorityWithLicensingPower <;> cases withinStatutoryFunctions <;> cases licenseImplementation <;> decide

theorem art22_authority_within_statutory_power_gate_undetermined_witness :
    art22AuthorityWithinStatutoryPower.expected .undetermined .established .established = .undetermined ∧
    art22AuthorityWithinStatutoryPower.expected .established .undetermined .established = .undetermined ∧
    art22AuthorityWithinStatutoryPower.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art22_authority_within_statutory_power_provision_article : art22AuthorityWithinStatutoryPower.provision.article = .ordinary 22 := by decide

theorem art23_authorized_organization_implementation_states :
    art23AuthorizedOrganizationImplementation.expected .established .established .established = .established ∧
    art23AuthorizedOrganizationImplementation.expected .established .established .negated = .negated ∧
    art23AuthorizedOrganizationImplementation.expected .established .established .undetermined = .undetermined := by decide

theorem art23_authorized_organization_implementation_established_iff (statutoryAuthorizedOrganization : FactStatus) (withinAuthorizationScope : FactStatus) (ownNameImplementation : FactStatus) :
    art23AuthorizedOrganizationImplementation.expected statutoryAuthorizedOrganization withinAuthorizationScope ownNameImplementation = .established ↔ ((statutoryAuthorizedOrganization = .established ∧ withinAuthorizationScope = .established) ∧ ownNameImplementation = .established) := by
  cases statutoryAuthorizedOrganization <;> cases withinAuthorizationScope <;> cases ownNameImplementation <;> decide

theorem art23_authorized_organization_implementation_negated_iff (statutoryAuthorizedOrganization : FactStatus) (withinAuthorizationScope : FactStatus) (ownNameImplementation : FactStatus) :
    art23AuthorizedOrganizationImplementation.expected statutoryAuthorizedOrganization withinAuthorizationScope ownNameImplementation = .negated ↔ ((statutoryAuthorizedOrganization = .established ∧ withinAuthorizationScope = .established) ∧ ownNameImplementation = .negated) := by
  cases statutoryAuthorizedOrganization <;> cases withinAuthorizationScope <;> cases ownNameImplementation <;> decide

theorem art23_authorized_organization_implementation_gate_undetermined_witness :
    art23AuthorizedOrganizationImplementation.expected .undetermined .established .established = .undetermined ∧
    art23AuthorizedOrganizationImplementation.expected .established .undetermined .established = .undetermined ∧
    art23AuthorizedOrganizationImplementation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art23_authorized_organization_implementation_provision_article : art23AuthorizedOrganizationImplementation.provision.article = .ordinary 23 := by decide

theorem art23_authorized_org_agency_rules_referral_states :
    art23AuthorizedOrgAgencyRulesReferral.expected .established .established = .established ∧
    art23AuthorizedOrgAgencyRulesReferral.expected .established .negated = .negated ∧
    art23AuthorizedOrgAgencyRulesReferral.expected .established .undetermined = .undetermined := by decide

theorem art23_authorized_org_agency_rules_referral_established_iff (authorizedOrganization : FactStatus) (applicationOfAgencyRules : FactStatus) :
    art23AuthorizedOrgAgencyRulesReferral.expected authorizedOrganization applicationOfAgencyRules = .established ↔ (authorizedOrganization = .established ∧ applicationOfAgencyRules = .established) := by
  cases authorizedOrganization <;> cases applicationOfAgencyRules <;> decide

theorem art23_authorized_org_agency_rules_referral_negated_iff (authorizedOrganization : FactStatus) (applicationOfAgencyRules : FactStatus) :
    art23AuthorizedOrgAgencyRulesReferral.expected authorizedOrganization applicationOfAgencyRules = .negated ↔ (authorizedOrganization = .established ∧ applicationOfAgencyRules = .negated) := by
  cases authorizedOrganization <;> cases applicationOfAgencyRules <;> decide

theorem art23_authorized_org_agency_rules_referral_gate_undetermined_witness :
    art23AuthorizedOrgAgencyRulesReferral.expected .undetermined .established = .undetermined := by decide

theorem art23_authorized_org_agency_rules_referral_provision_article : art23AuthorizedOrgAgencyRulesReferral.provision.article = .ordinary 23 := by decide

theorem art24_delegation_authorization_states :
    art24DelegationAuthorization.expected .established .established .established = .established ∧
    art24DelegationAuthorization.expected .established .established .negated = .negated ∧
    art24DelegationAuthorization.expected .established .established .undetermined = .undetermined := by decide

theorem art24_delegation_authorization_established_iff (withinStatutoryFunctions : FactStatus) (legalBasisForDelegation : FactStatus) (delegationToOtherAuthority : FactStatus) :
    art24DelegationAuthorization.expected withinStatutoryFunctions legalBasisForDelegation delegationToOtherAuthority = .established ↔ ((withinStatutoryFunctions = .established ∧ legalBasisForDelegation = .established) ∧ delegationToOtherAuthority = .established) := by
  cases withinStatutoryFunctions <;> cases legalBasisForDelegation <;> cases delegationToOtherAuthority <;> decide

theorem art24_delegation_authorization_negated_iff (withinStatutoryFunctions : FactStatus) (legalBasisForDelegation : FactStatus) (delegationToOtherAuthority : FactStatus) :
    art24DelegationAuthorization.expected withinStatutoryFunctions legalBasisForDelegation delegationToOtherAuthority = .negated ↔ ((withinStatutoryFunctions = .established ∧ legalBasisForDelegation = .established) ∧ delegationToOtherAuthority = .negated) := by
  cases withinStatutoryFunctions <;> cases legalBasisForDelegation <;> cases delegationToOtherAuthority <;> decide

theorem art24_delegation_authorization_gate_undetermined_witness :
    art24DelegationAuthorization.expected .established .undetermined .established = .undetermined ∧
    art24DelegationAuthorization.expected .undetermined .established .established = .undetermined ∧
    art24DelegationAuthorization.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art24_delegation_authorization_provision_article : art24DelegationAuthorization.provision.article = .ordinary 24 := by decide

theorem art24_delegation_publicity_and_supervision_states :
    (art24DelegationPublicityAndSupervision.expected .established .established .established).1 = .established ∧ (art24DelegationPublicityAndSupervision.expected .established .established .established).2 = .established ∧
    (art24DelegationPublicityAndSupervision.expected .established .negated .established).1 = .negated ∧ (art24DelegationPublicityAndSupervision.expected .established .negated .established).2 = .established ∧
    (art24DelegationPublicityAndSupervision.expected .established .undetermined .established).1 = .undetermined ∧ (art24DelegationPublicityAndSupervision.expected .established .undetermined .established).2 = .established ∧
    (art24DelegationPublicityAndSupervision.expected .established .established .undetermined).1 = .established ∧ (art24DelegationPublicityAndSupervision.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art24_delegation_publicity_and_supervision_components_distinct :
    (art24DelegationPublicityAndSupervision.expected .established .established .negated).1 = .established ∧ (art24DelegationPublicityAndSupervision.expected .established .established .negated).2 = .negated := by decide

theorem art24_delegation_publicity_and_supervision_gate_undetermined_witness :
    (art24DelegationPublicityAndSupervision.expected .undetermined .established .established).1 = .undetermined ∧ (art24DelegationPublicityAndSupervision.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art24_delegation_publicity_and_supervision_provision_article : art24DelegationPublicityAndSupervision.provision.article = .ordinary 24 := by decide

theorem art24_delegatee_name_and_no_further_delegation_states :
    (art24DelegateeNameAndNoFurtherDelegation.expected .established .established .established).1 = .established ∧ (art24DelegateeNameAndNoFurtherDelegation.expected .established .established .established).2 = .established ∧
    (art24DelegateeNameAndNoFurtherDelegation.expected .established .negated .established).1 = .negated ∧ (art24DelegateeNameAndNoFurtherDelegation.expected .established .negated .established).2 = .established ∧
    (art24DelegateeNameAndNoFurtherDelegation.expected .established .undetermined .established).1 = .undetermined ∧ (art24DelegateeNameAndNoFurtherDelegation.expected .established .undetermined .established).2 = .established ∧
    (art24DelegateeNameAndNoFurtherDelegation.expected .established .established .undetermined).1 = .established ∧ (art24DelegateeNameAndNoFurtherDelegation.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art24_delegatee_name_and_no_further_delegation_components_distinct :
    (art24DelegateeNameAndNoFurtherDelegation.expected .established .established .negated).1 = .established ∧ (art24DelegateeNameAndNoFurtherDelegation.expected .established .established .negated).2 = .undetermined := by decide

theorem art24_delegatee_name_and_no_further_delegation_gate_undetermined_witness :
    (art24DelegateeNameAndNoFurtherDelegation.expected .undetermined .established .established).1 = .undetermined ∧ (art24DelegateeNameAndNoFurtherDelegation.expected .undetermined .established .established).2 = .established ∧
    (art24DelegateeNameAndNoFurtherDelegation.expected .established .established .undetermined).1 = .established ∧ (art24DelegateeNameAndNoFurtherDelegation.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art24_delegatee_name_and_no_further_delegation_provision_article : art24DelegateeNameAndNoFurtherDelegation.provision.article = .ordinary 24 := by decide

theorem art25_concentrated_licensing_authority_states :
    art25ConcentratedLicensingAuthority.expected .established .established .established = .established ∧
    art25ConcentratedLicensingAuthority.expected .established .established .negated = .negated ∧
    art25ConcentratedLicensingAuthority.expected .established .established .undetermined = .undetermined := by decide

theorem art25_concentrated_licensing_authority_established_iff (stateCouncilApproval : FactStatus) (simplicityUnityEfficiency : FactStatus) (oneAuthorityExercise : FactStatus) :
    art25ConcentratedLicensingAuthority.expected stateCouncilApproval simplicityUnityEfficiency oneAuthorityExercise = .established ↔ ((stateCouncilApproval = .established ∧ simplicityUnityEfficiency = .established) ∧ oneAuthorityExercise = .established) := by
  cases stateCouncilApproval <;> cases simplicityUnityEfficiency <;> cases oneAuthorityExercise <;> decide

theorem art25_concentrated_licensing_authority_negated_iff (stateCouncilApproval : FactStatus) (simplicityUnityEfficiency : FactStatus) (oneAuthorityExercise : FactStatus) :
    art25ConcentratedLicensingAuthority.expected stateCouncilApproval simplicityUnityEfficiency oneAuthorityExercise = .negated ↔ ((stateCouncilApproval = .established ∧ simplicityUnityEfficiency = .established) ∧ oneAuthorityExercise = .negated) := by
  cases stateCouncilApproval <;> cases simplicityUnityEfficiency <;> cases oneAuthorityExercise <;> decide

theorem art25_concentrated_licensing_authority_gate_undetermined_witness :
    art25ConcentratedLicensingAuthority.expected .established .undetermined .established = .undetermined ∧
    art25ConcentratedLicensingAuthority.expected .undetermined .established .established = .undetermined ∧
    art25ConcentratedLicensingAuthority.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art25_concentrated_licensing_authority_provision_article : art25ConcentratedLicensingAuthority.provision.article = .ordinary 25 := by decide

theorem art26_single_intake_and_joint_handling_states :
    (art26SingleIntakeAndJointHandling.expected .established .established .established .established).1 = .established ∧ (art26SingleIntakeAndJointHandling.expected .established .established .established .established).2 = .established ∧
    (art26SingleIntakeAndJointHandling.expected .established .negated .established .established).1 = .negated ∧ (art26SingleIntakeAndJointHandling.expected .established .negated .established .established).2 = .established ∧
    (art26SingleIntakeAndJointHandling.expected .established .undetermined .established .established).1 = .undetermined ∧ (art26SingleIntakeAndJointHandling.expected .established .undetermined .established .established).2 = .established ∧
    (art26SingleIntakeAndJointHandling.expected .established .established .established .undetermined).1 = .established ∧ (art26SingleIntakeAndJointHandling.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art26_single_intake_and_joint_handling_components_distinct :
    (art26SingleIntakeAndJointHandling.expected .established .established .established .negated).1 = .established ∧ (art26SingleIntakeAndJointHandling.expected .established .established .established .negated).2 = .negated := by decide

theorem art26_single_intake_and_joint_handling_gate_undetermined_witness :
    (art26SingleIntakeAndJointHandling.expected .undetermined .established .established .established).1 = .undetermined ∧ (art26SingleIntakeAndJointHandling.expected .undetermined .established .established .established).2 = .established ∧
    (art26SingleIntakeAndJointHandling.expected .established .established .undetermined .established).1 = .established ∧ (art26SingleIntakeAndJointHandling.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art26_single_intake_and_joint_handling_provision_article : art26SingleIntakeAndJointHandling.provision.article = .ordinary 26 := by decide

theorem art27_improper_requirements_and_staff_bars_states :
    (art27ImproperRequirementsAndStaffBars.expected .established .established .established).1 = .established ∧ (art27ImproperRequirementsAndStaffBars.expected .established .established .established).2 = .established ∧
    (art27ImproperRequirementsAndStaffBars.expected .negated .established .established).1 = .undetermined ∧ (art27ImproperRequirementsAndStaffBars.expected .negated .established .established).2 = .established ∧
    (art27ImproperRequirementsAndStaffBars.expected .established .established .undetermined).1 = .established ∧ (art27ImproperRequirementsAndStaffBars.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art27_improper_requirements_and_staff_bars_components_distinct :
    (art27ImproperRequirementsAndStaffBars.expected .established .established .negated).1 = .established ∧ (art27ImproperRequirementsAndStaffBars.expected .established .established .negated).2 = .negated := by decide

theorem art27_improper_requirements_and_staff_bars_gate_undetermined_witness :
    (art27ImproperRequirementsAndStaffBars.expected .undetermined .established .established).1 = .undetermined ∧ (art27ImproperRequirementsAndStaffBars.expected .undetermined .established .established).2 = .established := by decide

theorem art27_improper_requirements_and_staff_bars_provision_article : art27ImproperRequirementsAndStaffBars.provision.article = .ordinary 27 := by decide

theorem art28_technical_organization_liability_states :
    art28TechnicalOrganizationLiability.expected .established .established = .established ∧
    art28TechnicalOrganizationLiability.expected .established .negated = .negated ∧
    art28TechnicalOrganizationLiability.expected .established .undetermined = .undetermined := by decide

theorem art28_technical_organization_liability_established_iff (technicalOrganizationConclusion : FactStatus) (liabilityForConclusion : FactStatus) :
    art28TechnicalOrganizationLiability.expected technicalOrganizationConclusion liabilityForConclusion = .established ↔ (technicalOrganizationConclusion = .established ∧ liabilityForConclusion = .established) := by
  cases technicalOrganizationConclusion <;> cases liabilityForConclusion <;> decide

theorem art28_technical_organization_liability_negated_iff (technicalOrganizationConclusion : FactStatus) (liabilityForConclusion : FactStatus) :
    art28TechnicalOrganizationLiability.expected technicalOrganizationConclusion liabilityForConclusion = .negated ↔ (technicalOrganizationConclusion = .established ∧ liabilityForConclusion = .negated) := by
  cases technicalOrganizationConclusion <;> cases liabilityForConclusion <;> decide

theorem art28_technical_organization_liability_gate_undetermined_witness :
    art28TechnicalOrganizationLiability.expected .undetermined .established = .undetermined := by decide

theorem art28_technical_organization_liability_provision_article : art28TechnicalOrganizationLiability.provision.article = .ordinary 28 := by decide

theorem art29_application_duty_states :
    art29ApplicationDuty.expected .established .established = .established ∧
    art29ApplicationDuty.expected .established .negated = .negated ∧
    art29ApplicationDuty.expected .established .undetermined = .undetermined := by decide

theorem art29_application_duty_established_iff (activityNeedsLicense : FactStatus) (applicationToAuthority : FactStatus) :
    art29ApplicationDuty.expected activityNeedsLicense applicationToAuthority = .established ↔ (activityNeedsLicense = .established ∧ applicationToAuthority = .established) := by
  cases activityNeedsLicense <;> cases applicationToAuthority <;> decide

theorem art29_application_duty_negated_iff (activityNeedsLicense : FactStatus) (applicationToAuthority : FactStatus) :
    art29ApplicationDuty.expected activityNeedsLicense applicationToAuthority = .negated ↔ (activityNeedsLicense = .established ∧ applicationToAuthority = .negated) := by
  cases activityNeedsLicense <;> cases applicationToAuthority <;> decide

theorem art29_application_duty_gate_undetermined_witness :
    art29ApplicationDuty.expected .undetermined .established = .undetermined := by decide

theorem art29_application_duty_provision_article : art29ApplicationDuty.provision.article = .ordinary 29 := by decide

theorem art29_form_text_provision_and_irrelevance_bar_states :
    (art29FormTextProvisionAndIrrelevanceBar.expected .established .established .established).1 = .established ∧ (art29FormTextProvisionAndIrrelevanceBar.expected .established .established .established).2 = .established ∧
    (art29FormTextProvisionAndIrrelevanceBar.expected .established .negated .established).1 = .negated ∧ (art29FormTextProvisionAndIrrelevanceBar.expected .established .negated .established).2 = .established ∧
    (art29FormTextProvisionAndIrrelevanceBar.expected .established .undetermined .established).1 = .undetermined ∧ (art29FormTextProvisionAndIrrelevanceBar.expected .established .undetermined .established).2 = .established ∧
    (art29FormTextProvisionAndIrrelevanceBar.expected .established .established .undetermined).1 = .established ∧ (art29FormTextProvisionAndIrrelevanceBar.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art29_form_text_provision_and_irrelevance_bar_components_distinct :
    (art29FormTextProvisionAndIrrelevanceBar.expected .established .established .negated).1 = .established ∧ (art29FormTextProvisionAndIrrelevanceBar.expected .established .established .negated).2 = .undetermined := by decide

theorem art29_form_text_provision_and_irrelevance_bar_gate_undetermined_witness :
    (art29FormTextProvisionAndIrrelevanceBar.expected .undetermined .established .established).1 = .undetermined ∧ (art29FormTextProvisionAndIrrelevanceBar.expected .undetermined .established .established).2 = .established ∧
    (art29FormTextProvisionAndIrrelevanceBar.expected .established .established .undetermined).1 = .established ∧ (art29FormTextProvisionAndIrrelevanceBar.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art29_form_text_provision_and_irrelevance_bar_provision_article : art29FormTextProvisionAndIrrelevanceBar.provision.article = .ordinary 29 := by decide

theorem art29_agent_and_application_channels_states :
    (art29AgentAndApplicationChannels.expected .established .negated .established).1 = .established ∧ (art29AgentAndApplicationChannels.expected .established .negated .established).2 = .established ∧
    (art29AgentAndApplicationChannels.expected .established .established .established).1 = .undetermined ∧ (art29AgentAndApplicationChannels.expected .established .established .established).2 = .established ∧
    (art29AgentAndApplicationChannels.expected .established .established .undetermined).1 = .undetermined ∧ (art29AgentAndApplicationChannels.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art29_agent_and_application_channels_components_distinct :
    (art29AgentAndApplicationChannels.expected .established .established .established).1 = .undetermined ∧ (art29AgentAndApplicationChannels.expected .established .established .established).2 = .established := by decide

theorem art29_agent_and_application_channels_gate_undetermined_witness :
    (art29AgentAndApplicationChannels.expected .undetermined .established .established).1 = .undetermined ∧ (art29AgentAndApplicationChannels.expected .undetermined .established .established).2 = .established ∧
    (art29AgentAndApplicationChannels.expected .established .undetermined .established).1 = .undetermined ∧ (art29AgentAndApplicationChannels.expected .established .undetermined .established).2 = .established ∧
    (art29AgentAndApplicationChannels.expected .undetermined .undetermined .established).1 = .undetermined ∧ (art29AgentAndApplicationChannels.expected .undetermined .undetermined .established).2 = .established ∧
    (art29AgentAndApplicationChannels.expected .established .established .undetermined).1 = .undetermined ∧ (art29AgentAndApplicationChannels.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art29_agent_and_application_channels_provision_article : art29AgentAndApplicationChannels.provision.article = .ordinary 29 := by decide

theorem art30_publicity_and_explanation_states :
    (art30PublicityAndExplanation.expected .established .established .established).1 = .established ∧ (art30PublicityAndExplanation.expected .established .established .established).2 = .established ∧
    (art30PublicityAndExplanation.expected .negated .established .established).1 = .undetermined ∧ (art30PublicityAndExplanation.expected .negated .established .established).2 = .established ∧
    (art30PublicityAndExplanation.expected .established .established .undetermined).1 = .established ∧ (art30PublicityAndExplanation.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art30_publicity_and_explanation_components_distinct :
    (art30PublicityAndExplanation.expected .established .established .negated).1 = .established ∧ (art30PublicityAndExplanation.expected .established .established .negated).2 = .negated := by decide

theorem art30_publicity_and_explanation_gate_undetermined_witness :
    (art30PublicityAndExplanation.expected .undetermined .established .established).1 = .undetermined ∧ (art30PublicityAndExplanation.expected .undetermined .established .established).2 = .established ∧
    (art30PublicityAndExplanation.expected .established .undetermined .established).1 = .established ∧ (art30PublicityAndExplanation.expected .established .undetermined .established).2 = .undetermined := by decide

theorem art30_publicity_and_explanation_provision_article : art30PublicityAndExplanation.provision.article = .ordinary 30 := by decide

theorem art31_truthful_submission_and_technology_bars_states :
    (art31TruthfulSubmissionAndTechnologyBars.expected .established .established .established .established .established).1 = .established ∧ (art31TruthfulSubmissionAndTechnologyBars.expected .established .established .established .established .established).2 = .established ∧
    (art31TruthfulSubmissionAndTechnologyBars.expected .established .negated .established .established .established).1 = .negated ∧ (art31TruthfulSubmissionAndTechnologyBars.expected .established .negated .established .established .established).2 = .established ∧
    (art31TruthfulSubmissionAndTechnologyBars.expected .established .undetermined .established .established .established).1 = .undetermined ∧ (art31TruthfulSubmissionAndTechnologyBars.expected .established .undetermined .established .established .established).2 = .established ∧
    (art31TruthfulSubmissionAndTechnologyBars.expected .established .established .established .established .undetermined).1 = .established ∧ (art31TruthfulSubmissionAndTechnologyBars.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art31_truthful_submission_and_technology_bars_components_distinct :
    (art31TruthfulSubmissionAndTechnologyBars.expected .established .established .established .established .negated).1 = .established ∧ (art31TruthfulSubmissionAndTechnologyBars.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art31_truthful_submission_and_technology_bars_provision_article : art31TruthfulSubmissionAndTechnologyBars.provision.article = .ordinary 31 := by decide

end CnLaw.Semantics.Administrative.Licensing.SettingAndImplementation
