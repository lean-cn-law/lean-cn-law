import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国行政许可法》第60—81条 · 行政许可的监督检查与法律责任
2003-08-27 第十届全国人民代表大会常务委员会第四次会议通过；2019-04-23 第十三届全国人民
代表大会常务委员会第十次会议《关于修改〈中华人民共和国建筑法〉等八部法律的决定》修正并施行，
共 83 条。edition 与 effective 均为 2019-04-23，与 corpus/national/cn_04_043/source.json
及 reports/national_300_skeleton_index.json（83 条、130 款、effective_date 2019-04-23）一致，
本区间无旧版条号位移。版别陷阱：2019 年修正于第72条新增第（五）项违法披露商业秘密、
未披露信息或者保密商务信息与第（六）项以转让技术作为取得行政许可的条件，旧版六项顺延为现行八项，
本专题一律以 2019 年修正版为准。
官方法条全文与仓库固定镜像 CnLawNational.N.Administrative.S043
（i_96—i_126 对应 s_60—s_81，130 款规范节点／183 条霍菲尔德规范）
及 corpus/national/cn_04_043/articles 逐条双向核对；source.quotation 均为镜像记录逐字子串。

本模块落入既有唯一权威目录 CnLaw/Semantics/Administrative/Licensing，覆盖第六章监督检查
第60—70条（上级监督与纠正、监督制度与记录归档与公众查阅与档案系统互联、抽样检查与实地检查及
如实提供义务、定期检验与合格发证、监督检查三项禁止、跨区域抄告、举报权与核实处理、自然资源与
公共资源义务、普遍服务与停业歇业禁止、自检制度与安全隐患处置、撤销与不予撤销及赔偿、注销），
以及第七章法律责任第71—81条（违法设定许可的改正或撤销、责令改正与行政处分、工作人员索贿、
违法实施许可、违法收费与费用侵占、国家赔偿、监督不力、虚假申请与禁申、欺诈取得许可、
被许可人违法行为、未经许可擅自从事）。同法既有登记分片覆盖第 32、37—48、82 条，
本专题 60—81 条区间与之零重叠；第 1—59 条与第 82—83 条不在本专题范围。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，授权、批准、认定与必要条
作失败关闭门控且未获确证不越级，开放列举与兜底由外部事实核定，范围外保持未定。
第 60 条「及时」、第 61 条「创造条件」「有关材料」、第 62 条「依法」「定期」「重要设备、设施」、
第 63 条「正常的生产经营活动」、第 66 条「规定期限」、第 67 条「价格合理」「有效措施」、
第 68 条「安全隐患」「立即」、第 69 条五项情形与「重大损害」「合法权益」、第 70 条六项情形、
第 72 条八项情形与「情节严重」、第 78 条「一年内」、第 79 条「三年内」及各条「构成犯罪」
均由外部核定，本模块不硬编码天数、金额、比例或技术清单；多分量输出逐分量锁死，
术语相对性按法按条按款限定作用域。
-/

namespace CnLaw.Semantics.Administrative.Licensing.SupervisionAndLiability
open CnLaw CnLaw.Organization

/-- 上级行政机关应当加强对下级行政机关实施行政许可的监督检查，及时纠正行政许可实施中的违法行为。 -/
@[legal_model] def art60SuperiorSupervisionAndCorrection : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 60) "1"
       "上级行政机关应当加强对下级行政机关实施行政许可的监督检查，及时纠正行政许可实施中的违法行为。"
     methods := [.literal, .systematic]
     conclusion := "上级行政机关应当加强对下级行政机关实施行政许可的监督检查，及时纠正行政许可实施中的违法行为。"
     scopeNote := "两分量逐分量锁死：第一分量为上级行政机关加强对下级行政机关实施行政许可的监督检查这一羁束义务恒等映射，以该主体实施监督检查为必要条失败关闭；第二分量以同一监督检查为必要条，及时纠正行政许可实施中的违法行为为羁束义务，未获确证时保持未定。监督检查强度与「及时」「违法行为」由外部核定，不与第10条县级以上人民政府监督制度或第61条对被许可人活动的监督互推（主体术语相对性按条按款限定）。"
     externalFacts := ["上级行政机关是否加强对下级行政机关实施行政许可的监督检查", "行政许可实施中是否存在违法行为", "上级行政机关是否及时纠正"] },
   fun superiorAuthoritySupervision timelyCorrectionOfUnlawfulImplementation => (if superiorAuthoritySupervision = .established then superiorAuthoritySupervision else .undetermined, if superiorAuthoritySupervision = .established then timelyCorrectionOfUnlawfulImplementation else .undetermined)⟩

/-- 行政机关应当建立健全监督制度，通过核查反映被许可人从事行政许可事项活动情况的有关材料，履行监督责任。 -/
@[legal_model] def art61SupervisionSystemAndRecordReview : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 61) "1"
       "行政机关应当建立健全监督制度，通过核查反映被许可人从事行政许可事项活动情况的有关材料，履行监督责任。"
     methods := [.literal, .systematic]
     conclusion := "行政机关应当建立健全监督制度，通过核查反映被许可人从事行政许可事项活动情况的有关材料，履行监督责任。"
     scopeNote := "两分量逐分量锁死：第一分量以建立健全监督制度与核查反映被许可人从事行政许可事项活动情况的有关材料两项合取为必要条失败关闭，履行监督责任为羁束义务；第二分量为监督制度建立健全本身的恒等传播分量。核查材料的范围与「有关材料」由外部核定，不与本条第2款记录归档义务或第3款档案系统互联互推。"
     externalFacts := ["行政机关是否建立健全监督制度", "是否核查反映被许可人从事行政许可事项活动情况的有关材料", "是否履行监督责任"] },
   fun supervisionSystemEstablished materialReview supervisionResponsibility => (if (supervisionSystemEstablished).and (materialReview) = .established then supervisionResponsibility else .undetermined, if supervisionSystemEstablished = .established then supervisionSystemEstablished else .undetermined)⟩

/-- 行政机关依法对被许可人从事行政许可事项的活动进行监督检查时，应当将监督检查的情况和处理结果予以记录，由监督检查人员签字后归档。 -/
@[legal_model] def art61InspectionRecordAndPublicAccess : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 61) "2"
       "行政机关依法对被许可人从事行政许可事项的活动进行监督检查时，应当将监督检查的情况和处理结果予以记录，由监督检查人员签字后归档。"
     methods := [.literal, .systematic]
     conclusion := "行政机关依法对被许可人从事行政许可事项的活动进行监督检查时，应当将监督检查的情况和处理结果予以记录，由监督检查人员签字后归档。"
     scopeNote := "两分量逐分量锁死：第一分量为依法进行监督检查且将监督检查情况和处理结果予以记录、由监督检查人员签字后归档的羁束义务恒等映射，以依法监督检查与记录归档两项合取为必要条失败关闭；第二分量为公众有权查阅行政机关监督检查记录的权利性恒等映射，以记录已形成归档为必要条，权利不推导为公众的义务。公众查阅权由本款后段明定，与第一分量按规范性质分列；「依法」与记录内容由外部核定。"
     externalFacts := ["是否依法对被许可人从事行政许可事项的活动进行监督检查", "是否将监督检查的情况和处理结果予以记录并由监督检查人员签字后归档", "公众是否查阅行政机关监督检查记录"] },
   fun lawfulInspectionOfLicensedActivity recordSignedAndArchived publicAccessToRecords => (if (lawfulInspectionOfLicensedActivity).and (recordSignedAndArchived) = .established then recordSignedAndArchived else .undetermined, if recordSignedAndArchived = .established then publicAccessToRecords else .undetermined)⟩

/-- 行政机关应当创造条件，实现与被许可人、其他有关行政机关的计算机档案系统互联，核查被许可人从事行政许可事项活动情况。 -/
@[legal_model] def art61ArchiveSystemInterconnection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 61) "3"
       "行政机关应当创造条件，实现与被许可人、其他有关行政机关的计算机档案系统互联，核查被许可人从事行政许可事项活动情况。"
     methods := [.literal, .systematic]
     conclusion := "行政机关应当创造条件，实现与被许可人、其他有关行政机关的计算机档案系统互联，核查被许可人从事行政许可事项活动情况。"
     scopeNote := "「创造条件」与实现计算机档案系统互联两项合取为必要条失败关闭，核查被许可人从事行政许可事项活动情况为随之而来的羁束性核查行为的恒等传播；「创造条件」的进度、互联范围与核查强度由外部核定，不硬编码技术标准或期限，也不把渐进性表述编码为即时完成的绝对义务（范围外保持未定）。"
     externalFacts := ["行政机关是否创造条件", "是否实现与被许可人、其他有关行政机关的计算机档案系统互联", "是否核查被许可人从事行政许可事项活动情况"] },
   fun conditionsCreatedForInterconnection archiveSystemInterconnection activityVerificationViaInterconnection => if (conditionsCreatedForInterconnection).and (archiveSystemInterconnection) = .established then activityVerificationViaInterconnection else .undetermined⟩

/-- 行政机关可以对被许可人生产经营的产品依法进行抽样检查、检验、检测，对其生产经营场所依法进行实地检查。检查时，行政机关可以依法查阅或者要求被许可人报送有关材料； -/
@[legal_model] def art62InspectionPowersAndLicenseeDuty : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 62) "1"
       "行政机关可以对被许可人生产经营的产品依法进行抽样检查、检验、检测，对其生产经营场所依法进行实地检查。检查时，行政机关可以依法查阅或者要求被许可人报送有关材料；"
     methods := [.literal, .systematic]
     conclusion := "行政机关可以对被许可人生产经营的产品依法进行抽样检查、检验、检测，对其生产经营场所依法进行实地检查。检查时，行政机关可以依法查阅或者要求被许可人报送有关材料；"
     scopeNote := "两分量按「可以」裁量授权与「应当」羁束义务分列：第一分量为抽样检查、检验、检测与实地检查、依法查阅或要求报送有关材料三类措施作 established 主导择一析取的裁量授权，以抽样检查与实地检查至少一项具备为必要条失败关闭，不推导为必须检查；第二分量为被许可人应当如实提供有关情况和材料的羁束义务，以行政机关依法查阅或者要求报送有关材料为必要条失败关闭。「依法」「有关材料」由外部核定，不建有限枚举，不与第2款定期检验互推。"
     externalFacts := ["是否对被许可人生产经营的产品依法进行抽样检查、检验、检测", "是否对其生产经营场所依法进行实地检查", "检查时行政机关是否依法查阅或者要求被许可人报送有关材料", "被许可人是否如实提供有关情况和材料"] },
   fun productSamplingInspection premisesOnSiteInspection materialInspectionOrRequest truthfulProvisionByLicensee => (if (productSamplingInspection).and (premisesOnSiteInspection) = .established then ((productSamplingInspection).or (premisesOnSiteInspection)).or (materialInspectionOrRequest) else .undetermined, if materialInspectionOrRequest = .established then truthfulProvisionByLicensee else .undetermined)⟩

/-- 行政机关根据法律、行政法规的规定，对直接关系公共安全、人身健康、生命财产安全的重要设备、设施进行定期检验。 -/
@[legal_model] def art62PeriodicInspectionAndCertificate : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 62) "2"
       "行政机关根据法律、行政法规的规定，对直接关系公共安全、人身健康、生命财产安全的重要设备、设施进行定期检验。"
     methods := [.literal, .systematic]
     conclusion := "行政机关根据法律、行政法规的规定，对直接关系公共安全、人身健康、生命财产安全的重要设备、设施进行定期检验。"
     scopeNote := "两分量逐分量锁死：第一分量以根据法律、行政法规的规定与对直接关系公共安全、人身健康、生命财产安全的重要设备、设施进行定期检验两项合取为必要条失败关闭，定期检验本身恒等传播；第二分量以定期检验实施且检验合格两项合取门控，行政机关应当发给相应的证明文件为羁束义务，检验未合格或未获确证时保持未定、不越级认定发证义务。「直接关系公共安全、人身健康、生命财产安全」与「定期」由外部核定，不硬编码周期或设备清单。"
     externalFacts := ["是否有法律、行政法规的规定作为定期检验依据", "是否对重要设备、设施进行定期检验", "检验是否合格", "行政机关是否发给相应的证明文件"] },
   fun legalBasisForPeriodicInspection importantFacilityPeriodicInspection inspectionPassed certificateIssued => (if (legalBasisForPeriodicInspection).and (importantFacilityPeriodicInspection) = .established then importantFacilityPeriodicInspection else .undetermined, if (importantFacilityPeriodicInspection).and (inspectionPassed) = .established then certificateIssued else .undetermined)⟩

/-- 行政机关实施监督检查，不得妨碍被许可人正常的生产经营活动 -/
@[legal_model] def art63SupervisionProhibitions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 63) "1"
       "行政机关实施监督检查，不得妨碍被许可人正常的生产经营活动"
     methods := [.literal, .systematic]
     conclusion := "行政机关实施监督检查，不得妨碍被许可人正常的生产经营活动"
     scopeNote := "三项并列禁止作合取恒等映射，不以 .not 倒置：不得妨碍被许可人正常的生产经营活动、不得索取或者收受被许可人的财物、不得谋取其他利益，均以被禁止事实成立为触发而恒等传播，不出现「无禁止事实反而禁止成立」的语义倒置。三项按行为类型分列，不互相推导；「正常的生产经营活动」「财物」「其他利益」由外部核定，与第73条工作人员刑责/处分、第27条对申请人的不正当要求按主体与条款限定作用域。"
     externalFacts := ["监督检查是否妨碍被许可人正常的生产经营活动", "是否索取或者收受被许可人的财物", "是否谋取其他利益"] },
   fun obstructionOfNormalOperation solicitingOrAcceptingProperty seekingOtherBenefits => ((obstructionOfNormalOperation).and (solicitingOrAcceptingProperty)).and (seekingOtherBenefits)⟩

/-- 违法行为发生地的行政机关应当依法将被许可人的违法事实、处理结果抄告作出行政许可决定的行政机关。 -/
@[legal_model] def art64CrossRegionViolationNotification : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 64) "1"
       "违法行为发生地的行政机关应当依法将被许可人的违法事实、处理结果抄告作出行政许可决定的行政机关。"
     methods := [.literal, .systematic]
     conclusion := "违法行为发生地的行政机关应当依法将被许可人的违法事实、处理结果抄告作出行政许可决定的行政机关。"
     scopeNote := "以被许可人在作出行政许可决定的行政机关管辖区域外违法从事行政许可事项活动，与违法事实、处理结果已形成两项合取为必要条失败关闭，违法行为发生地行政机关应当依法抄告作出行政许可决定的行政机关为羁束义务恒等传播；管辖区域外未获确证或处理结果未定时保持未定，不编码为禁止抄告。两个行政机关主体按地域与职权术语相对性分列，不与第61条监督记录或第65条举报处理互推。"
     externalFacts := ["被许可人是否在作出行政许可决定的行政机关管辖区域外违法从事行政许可事项活动", "违法事实与处理结果是否已形成", "违法行为发生地的行政机关是否依法抄告作出行政许可决定的行政机关"] },
   fun violationOutsideGrantingAuthorityRegion violationFactsAndDispositionResult notificationToGrantingAuthority => if (violationOutsideGrantingAuthorityRegion).and (violationFactsAndDispositionResult) = .established then notificationToGrantingAuthority else .undetermined⟩

/-- 个人和组织发现违法从事行政许可事项的活动，有权向行政机关举报 -/
@[legal_model] def art65ReportRightAndHandlingDuty : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 65) "1"
       "个人和组织发现违法从事行政许可事项的活动，有权向行政机关举报"
     methods := [.literal, .systematic]
     conclusion := "个人和组织发现违法从事行政许可事项的活动，有权向行政机关举报"
     scopeNote := "两分量逐分量锁死：第一分量为个人和组织发现违法从事行政许可事项的活动有权向行政机关举报的权利性恒等映射，以举报行为为必要条，权利不推导为举报义务；第二分量为行政机关应当及时核实、处理的羁束义务，以举报已提出为必要条失败关闭。「及时」「违法从事行政许可事项的活动」由外部核定，不硬编码天数，也不把举报权编码为行政机关的处罚依据。"
     externalFacts := ["个人和组织是否发现违法从事行政许可事项的活动并向行政机关举报", "行政机关是否及时核实、处理"] },
   fun reportOfUnlawfulLicensedActivity timelyVerificationAndHandling => (if reportOfUnlawfulLicensedActivity = .established then reportOfUnlawfulLicensedActivity else .undetermined, if reportOfUnlawfulLicensedActivity = .established then timelyVerificationAndHandling else .undetermined)⟩

/-- 被许可人未依法履行开发利用自然资源义务或者未依法履行利用公共资源义务的，行政机关应当责令限期改正 -/
@[legal_model] def art66ResourceObligationRemedy : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 66) "1"
       "被许可人未依法履行开发利用自然资源义务或者未依法履行利用公共资源义务的，行政机关应当责令限期改正"
     methods := [.literal, .systematic]
     conclusion := "被许可人未依法履行开发利用自然资源义务或者未依法履行利用公共资源义务的，行政机关应当责令限期改正"
     scopeNote := "两分量逐分量锁死：第一分量以未依法履行开发利用自然资源义务或者未依法履行利用公共资源义务作 established 主导择一析取门控，行政机关应当责令限期改为羁束义务；第二分量以已责令限期改正且被许可人在规定期限内不改正两项合取门控，依照有关法律、行政法规的规定予以处理为转致性处理，其具体措施由外部核定、不臆造。「规定期限」不硬编码天数，两项义务按客体术语相对性分列，不与第67条普遍服务义务互推。"
     externalFacts := ["被许可人是否未依法履行开发利用自然资源义务", "被许可人是否未依法履行利用公共资源义务", "行政机关是否责令限期改正", "被许可人是否在规定期限内不改正", "是否依照有关法律、行政法规的规定予以处理"] },
   fun developmentObligationUnfulfilled publicResourceObligationUnfulfilled orderToRectifyWithinPeriod noRectificationWithinPeriod handlingUnderUpperLaw => (if (developmentObligationUnfulfilled).or (publicResourceObligationUnfulfilled) = .established then orderToRectifyWithinPeriod else .undetermined, if (orderToRectifyWithinPeriod).and (noRectificationWithinPeriod) = .established then handlingUnderUpperLaw else .undetermined)⟩

/-- 应当按照国家规定的服务标准、资费标准和行政机关依法规定的条件，向用户提供安全、方便、稳定和价格合理的服务，并履行普遍服务的义务 -/
@[legal_model] def art67UniversalServiceAndClosureBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 67) "1"
       "应当按照国家规定的服务标准、资费标准和行政机关依法规定的条件，向用户提供安全、方便、稳定和价格合理的服务，并履行普遍服务的义务"
     methods := [.literal, .systematic]
     conclusion := "应当按照国家规定的服务标准、资费标准和行政机关依法规定的条件，向用户提供安全、方便、稳定和价格合理的服务，并履行普遍服务的义务"
     scopeNote := "两分量逐分量锁死：第一分量为取得直接关系公共利益的特定行业市场准入行政许可的被许可人按国家规定的服务标准、资费标准和行政机关依法规定的条件提供服务并履行普遍服务义务的羁束义务，以标准条件具备与履行普遍服务义务两项合取门控；第二分量为未经作出行政许可决定的行政机关批准不得擅自停业、歇业的禁止规范，以批准已获确证为门控，禁止事实成立时恒等传播、不以 .not 倒置，批准未获确证时保持未定、不编码为准予停业。服务标准、资费标准与「价格合理」由外部核定；两分量按规范性质与主体分列，不与第2款督促履行互推。"
     externalFacts := ["是否按照国家规定的服务标准、资费标准和行政机关依法规定的条件向用户提供服务", "是否履行普遍服务的义务", "是否经作出行政许可决定的行政机关批准", "被许可人是否未经批准备自停业、歇业"] },
   fun serviceStandardsAndTariffsCompliance universalServiceObligation approvalForSuspension suspensionOrClosureWithoutApproval => (if (serviceStandardsAndTariffsCompliance).and (universalServiceObligation) = .established then universalServiceObligation else .undetermined, if approvalForSuspension = .established then suspensionOrClosureWithoutApproval else .undetermined)⟩

/-- 被许可人不履行前款规定的义务的，行政机关应当责令限期改正，或者依法采取有效措施督促其履行义务。 -/
@[legal_model] def art67ObligationEnforcement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 67) "2"
       "被许可人不履行前款规定的义务的，行政机关应当责令限期改正，或者依法采取有效措施督促其履行义务。"
     methods := [.literal, .systematic]
     conclusion := "被许可人不履行前款规定的义务的，行政机关应当责令限期改正，或者依法采取有效措施督促其履行义务。"
     scopeNote := "以被许可人不履行前款规定的义务为必要条失败关闭，行政机关应当责令限期改正或者依法采取有效措施督促其履行义务作 established 主导择一析取的羁束义务，不编码为两项必须同时履行，也不推导为可直接处罚。「有效措施」「限期」由外部核定，与前款服务义务及第66条自然资源义务按条款相对性分列。"
     externalFacts := ["被许可人是否不履行前款规定的义务", "行政机关是否责令限期改正", "行政机关是否依法采取有效措施督促其履行义务"] },
   fun licenseeNonPerformanceOfPriorDuties orderToRectify effectiveMeasuresToUrgePerformance => if licenseeNonPerformanceOfPriorDuties = .established then (orderToRectify).or (effectiveMeasuresToUrgePerformance) else .undetermined⟩

/-- 对直接关系公共安全、人身健康、生命财产安全的重要设备、设施，行政机关应当督促设计、建造、安装和使用单位建立相应的自检制度。 -/
@[legal_model] def art68SelfInspectionSystemDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 68) "1"
       "对直接关系公共安全、人身健康、生命财产安全的重要设备、设施，行政机关应当督促设计、建造、安装和使用单位建立相应的自检制度。"
     methods := [.literal, .systematic]
     conclusion := "对直接关系公共安全、人身健康、生命财产安全的重要设备、设施，行政机关应当督促设计、建造、安装和使用单位建立相应的自检制度。"
     scopeNote := "以对直接关系公共安全、人身健康、生命财产安全的重要设备、设施为必要条失败关闭，行政机关应当督促设计、建造、安装和使用单位建立相应的自检制度为羁束义务恒等传播；「直接关系公共安全、人身健康、生命财产安全」「相应的自检制度」由外部核定，不建设备清单或技术标准，与本条第2款发现安全隐患后的责令停止使用按阶段分列。"
     externalFacts := ["是否属于直接关系公共安全、人身健康、生命财产安全的重要设备、设施", "行政机关是否督促设计、建造、安装和使用单位建立相应的自检制度"] },
   fun importantFacilityWithinScope urgeSelfInspectionSystem => if importantFacilityWithinScope = .established then urgeSelfInspectionSystem else .undetermined⟩

/-- 行政机关在监督检查时，发现直接关系公共安全、人身健康、生命财产安全的重要设备、设施存在安全隐患的，应当责令停止建造、安装和使用，并责令设计、建造、安装和使用单位立即改正。 -/
@[legal_model] def art68SafetyHazardOrders : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 68) "2"
       "行政机关在监督检查时，发现直接关系公共安全、人身健康、生命财产安全的重要设备、设施存在安全隐患的，应当责令停止建造、安装和使用，并责令设计、建造、安装和使用单位立即改正。"
     methods := [.literal, .systematic]
     conclusion := "行政机关在监督检查时，发现直接关系公共安全、人身健康、生命财产安全的重要设备、设施存在安全隐患的，应当责令停止建造、安装和使用，并责令设计、建造、安装和使用单位立即改正。"
     scopeNote := "以行政机关在监督检查时且发现直接关系公共安全、人身健康、生命财产安全的重要设备、设施存在安全隐患两项合取为必要条失败关闭，责令停止建造、安装和使用与责令设计、建造、安装和使用单位立即改正为两项并列羁束义务合取，不互相推导；「安全隐患」「立即」由外部核定，不与本条第1款自检制度督促义务或第62条第2款定期检验合格发证互推。"
     externalFacts := ["行政机关是否在监督检查时", "是否发现重要设备、设施存在安全隐患", "是否责令停止建造、安装和使用", "是否责令设计、建造、安装和使用单位立即改正"] },
   fun supervisionInspectionConducted safetyHazardDiscovered orderToStopConstructionAndUse orderToRectifyImmediately => if (supervisionInspectionConducted).and (safetyHazardDiscovered) = .established then (orderToStopConstructionAndUse).and (orderToRectifyImmediately) else .undetermined⟩

/-- 有下列情形之一的，作出行政许可决定的行政机关或者其上级行政机关，根据利害关系人的请求或者依据职权，可以撤销行政许可 -/
@[legal_model] def art69DiscretionaryRevocation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 69) "1"
       "有下列情形之一的，作出行政许可决定的行政机关或者其上级行政机关，根据利害关系人的请求或者依据职权，可以撤销行政许可"
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，作出行政许可决定的行政机关或者其上级行政机关，根据利害关系人的请求或者依据职权，可以撤销行政许可"
     scopeNote := "「可以撤销行政许可」为裁量授权而非羁束义务：以第（一）至（五）项撤销情形之一与根据利害关系人的请求或者依据职权启动两项合取为必要条失败关闭，撤销本身恒等传播，不推导为必须撤销；五项情形（含第（五）项「依法可以撤销行政许可的其他情形」）为开放列举由外部核定、不臆断穷尽，也不与第2款欺骗贿赂取得许可的羁束撤销互推。"
     externalFacts := ["是否具备第69条第1款所列撤销情形之一", "是否根据利害关系人的请求或者依据职权启动", "作出行政许可决定的行政机关或者其上级行政机关是否撤销行政许可"] },
   fun oneOfRevocationGrounds interestedPartyRequestOrExOfficio revocationOfLicense => if (oneOfRevocationGrounds).and (interestedPartyRequestOrExOfficio) = .established then revocationOfLicense else .undetermined⟩

/-- 被许可人以欺骗、贿赂等不正当手段取得行政许可的，应当予以撤销。 -/
@[legal_model] def art69FraudulentAcquisitionRevocation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 69) "2"
       "被许可人以欺骗、贿赂等不正当手段取得行政许可的，应当予以撤销。"
     methods := [.literal, .systematic]
     conclusion := "被许可人以欺骗、贿赂等不正当手段取得行政许可的，应当予以撤销。"
     scopeNote := "以被许可人以欺骗、贿赂等不正当手段取得行政许可为必要条失败关闭，「应当予以撤销」为羁束义务恒等传播，与第1款「可以撤销」的裁量授权按规范性质分列；「等不正当手段」为开放列举由外部核定，第3款公共利益重大损害的不予撤销例外与第4款赔偿/利益不受保护另按条款建模，不在此合并编码。"
     externalFacts := ["被许可人是否以欺骗、贿赂等不正当手段取得行政许可", "是否予以撤销"] },
   fun fraudOrBriberyAcquisition mandatoryRevocation => if fraudOrBriberyAcquisition = .established then mandatoryRevocation else .undetermined⟩

/-- 依照前两款的规定撤销行政许可，可能对公共利益造成重大损害的，不予撤销。 -/
@[legal_model] def art69PublicInterestNoRevocation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 69) "3"
       "依照前两款的规定撤销行政许可，可能对公共利益造成重大损害的，不予撤销。"
     methods := [.literal, .systematic]
     conclusion := "依照前两款的规定撤销行政许可，可能对公共利益造成重大损害的，不予撤销。"
     scopeNote := "以依照前两款的规定撤销行政许可且可能对公共利益造成重大损害两项合取为必要条失败关闭，「不予撤销」为法定例外恒等映射，不以 .not 倒置（不出现「无重大损害反而不予撤销」的语义倒置）；「可能」「重大损害」为开放概念由外部核定，本款仅对前两款撤销通道生效，不与第70条注销情形或第8条撤回补偿互推。"
     externalFacts := ["是否属于依照前两款的规定撤销行政许可", "是否可能对公共利益造成重大损害", "是否不予撤销"] },
   fun revocationUnderPriorTwoParagraphs majorPublicInterestDamage noRevocation => if (revocationUnderPriorTwoParagraphs).and (majorPublicInterestDamage) = .established then noRevocation else .undetermined⟩

/-- 依照本条第一款的规定撤销行政许可，被许可人的合法权益受到损害的，行政机关应当依法给予赔偿。 -/
@[legal_model] def art69CompensationAndBenefitProtection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 69) "4"
       "依照本条第一款的规定撤销行政许可，被许可人的合法权益受到损害的，行政机关应当依法给予赔偿。"
     methods := [.literal, .systematic]
     conclusion := "依照本条第一款的规定撤销行政许可，被许可人的合法权益受到损害的，行政机关应当依法给予赔偿。"
     scopeNote := "两分量按条款相对性逐分量锁死：第一分量以依照本条第一款撤销行政许可与被许可人的合法权益受到损害两项合取门控，行政机关应当依法给予赔偿为羁束义务；第二分量以依照本条第二款撤销行政许可为门控，被许可人基于行政许可取得的利益不受保护为法效性恒等映射，不推导为赔偿或处罚。「依法」「合法权益」「受到的损害」由外部核定，不与第76条违法实施许可的国家赔偿互推。"
     externalFacts := ["是否依照本条第一款的规定撤销行政许可", "被许可人的合法权益是否受到损害", "行政机关是否依法给予赔偿", "是否依照本条第二款的规定撤销行政许可", "被许可人基于行政许可取得的利益是否不受保护"] },
   fun revocationUnderFirstParagraph lawfulRightsDamaged compensationPaid revocationUnderSecondParagraph benefitNotProtected => (if (revocationUnderFirstParagraph).and (lawfulRightsDamaged) = .established then compensationPaid else .undetermined, if revocationUnderSecondParagraph = .established then benefitNotProtected else .undetermined)⟩

/-- 有下列情形之一的，行政机关应当依法办理有关行政许可的注销手续 -/
@[legal_model] def art70CancellationDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 70) "1"
       "有下列情形之一的，行政机关应当依法办理有关行政许可的注销手续"
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，行政机关应当依法办理有关行政许可的注销手续"
     scopeNote := "以第（一）至（六）项注销情形之一为必要条失败关闭，行政机关应当依法办理有关行政许可的注销手续为羁束义务恒等传播；六项情形（含第（六）项「法律、法规规定的应当注销行政许可的其他情形」）作开放列举由外部核定、不建有限枚举，不与第69条撤销、第8条撤回或第50条延续互推，注销情形与撤销事由按条款相对性分列。"
     externalFacts := ["是否具备第70条所列注销情形之一", "行政机关是否依法办理有关行政许可的注销手续"] },
   fun oneOfCancellationGrounds cancellationProcedureHandled => if oneOfCancellationGrounds = .established then cancellationProcedureHandled else .undetermined⟩

/-- 违反本法第十七条规定设定的行政许可，有关机关应当责令设定该行政许可的机关改正，或者依法予以撤销。 -/
@[legal_model] def art71UnlawfulSettingCorrection : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 71) "1"
       "违反本法第十七条规定设定的行政许可，有关机关应当责令设定该行政许可的机关改正，或者依法予以撤销。"
     methods := [.literal, .systematic]
     conclusion := "违反本法第十七条规定设定的行政许可，有关机关应当责令设定该行政许可的机关改正，或者依法予以撤销。"
     scopeNote := "以违反本法第十七条规定设定的行政许可为必要条失败关闭，有关机关应当责令设定该行政许可的机关改正或者依法予以撤销作 established 主导择一析取的羁束义务，不编码为两项必须同时履行；「依法」的撤销程序由外部核定，与第17条其他规范性文件一律不得设定行政许可的禁止规范按条款衔接但不重复编码其实体规则。"
     externalFacts := ["是否违反本法第十七条规定设定行政许可", "有关机关是否责令设定该行政许可的机关改正", "是否依法予以撤销"] },
   fun settingContraryToArticle17 orderSettingAuthorityToRectify revocationOfUnlawfulSetting => if settingContraryToArticle17 = .established then (orderSettingAuthorityToRectify).or (revocationOfUnlawfulSetting) else .undetermined⟩

/-- 行政机关及其工作人员违反本法的规定，有下列情形之一的，由其上级行政机关或者监察机关责令改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分 -/
@[legal_model] def art72CorrectionAndDiscipline : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 72) "1"
       "行政机关及其工作人员违反本法的规定，有下列情形之一的，由其上级行政机关或者监察机关责令改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分"
     methods := [.literal, .systematic]
     conclusion := "行政机关及其工作人员违反本法的规定，有下列情形之一的，由其上级行政机关或者监察机关责令改正；情节严重的，对直接负责的主管人员和其他直接责任人员依法给予行政处分"
     scopeNote := "两分量逐分量锁死：第一分量以行政机关及其工作人员违反本法的规定且有第（一）至（八）项情形之一为必要条失败关闭，由其上级行政机关或者监察机关责令改正为羁束义务；第二分量在情形之一基础上另以「情节严重」为合取门控，对直接负责的主管人员和其他直接责任人员依法给予行政处分，情节严重未获确证时保持未定、不越级认定处分。八项情形为开放列举由外部核定；版别陷阱已排除：2019 年修正新增第（五）项违法披露商业秘密、未披露信息或者保密商务信息与第（六）项以转让技术作为取得行政许可的条件，旧版六项顺延为现行八项，本专题一律以 2019 年修正版八项为准。"
     externalFacts := ["是否具备第72条所列情形之一（2019修正版八项）", "是否情节严重", "上级行政机关或者监察机关是否责令改正", "是否对直接负责的主管人员和其他直接责任人员依法给予行政处分"] },
   fun oneOfEightViolations aggravatedCircumstances orderToRectifyBySuperior administrativeDiscipline => (if oneOfEightViolations = .established then orderToRectifyBySuperior else .undetermined, if (oneOfEightViolations).and (aggravatedCircumstances) = .established then administrativeDiscipline else .undetermined)⟩

/-- 行政机关工作人员办理行政许可、实施监督检查，索取或者收受他人财物或者谋取其他利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。 -/
@[legal_model] def art73StaffBriberyLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 73) "1"
       "行政机关工作人员办理行政许可、实施监督检查，索取或者收受他人财物或者谋取其他利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     methods := [.literal, .systematic]
     conclusion := "行政机关工作人员办理行政许可、实施监督检查，索取或者收受他人财物或者谋取其他利益，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，依法给予行政处分。"
     scopeNote := "两分量按构成犯罪与尚不构成犯罪分列：第一分量以工作人员办理行政许可、实施监督检查时索取或者收受他人财物或者谋取其他利益且构成犯罪两项合取门控，依法追究刑事责任为羁束义务恒等传播；第二分量以同一索取收受事实且构成犯罪被明确否定为合取门控，依法给予行政处分为羁束义务，构成犯罪与否未获确证时该分量保持未定。刑责转致与「谋取其他利益」由外部核定，与第63条监督检查三项禁止、第75条收费责任按主体与条款限定作用域。"
     externalFacts := ["行政机关工作人员办理行政许可、实施监督检查时是否索取或者收受他人财物或者谋取其他利益", "是否构成犯罪", "是否依法追究刑事责任", "尚不构成犯罪时是否依法给予行政处分"] },
   fun staffSolicitingOrAcceptingProperty constitutesCrime criminalLiability administrativeDiscipline => (if (staffSolicitingOrAcceptingProperty).and (constitutesCrime) = .established then criminalLiability else .undetermined, if (staffSolicitingOrAcceptingProperty).and ((constitutesCrime).not) = .established then administrativeDiscipline else .undetermined)⟩

/-- 行政机关实施行政许可，有下列情形之一的，由其上级行政机关或者监察机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任： -/
@[legal_model] def art74UnlawfulImplementationLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 74) "1"
       "行政机关实施行政许可，有下列情形之一的，由其上级行政机关或者监察机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任："
     methods := [.literal, .systematic]
     conclusion := "行政机关实施行政许可，有下列情形之一的，由其上级行政机关或者监察机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任："
     scopeNote := "两分量逐分量锁死：第一分量以行政机关实施行政许可有第（一）至（三）项情形之一为必要条失败关闭，由其上级行政机关或者监察机关责令改正并对直接负责的主管人员和其他直接责任人员依法给予行政处分为羁束义务；第二分量在情形之一基础上另以构成犯罪为合取门控，依法追究刑事责任，构成犯罪未获确证时保持未定。三项情形为开放列举由外部核定，不与第72条八项情形、第73条工作人员索贿按条款相对性混同。"
     externalFacts := ["是否具备第74条所列情形之一", "是否由上级行政机关或者监察机关责令改正并依法给予行政处分", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun oneOfThreeUnlawfulImplementations orderToRectifyAndDiscipline constitutesCrime criminalLiability => (if oneOfThreeUnlawfulImplementations = .established then orderToRectifyAndDiscipline else .undetermined, if (oneOfThreeUnlawfulImplementations).and (constitutesCrime) = .established then criminalLiability else .undetermined)⟩

/-- 行政机关实施行政许可，擅自收费或者不按照法定项目和标准收费的，由其上级行政机关或者监察机关责令退还非法收取的费用；对直接负责的主管人员和其他直接责任人员依法给予行政处分。 -/
@[legal_model] def art75IllegalFeeRefund : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 75) "1"
       "行政机关实施行政许可，擅自收费或者不按照法定项目和标准收费的，由其上级行政机关或者监察机关责令退还非法收取的费用；对直接负责的主管人员和其他直接责任人员依法给予行政处分。"
     methods := [.literal, .systematic]
     conclusion := "行政机关实施行政许可，擅自收费或者不按照法定项目和标准收费的，由其上级行政机关或者监察机关责令退还非法收取的费用；对直接负责的主管人员和其他直接责任人员依法给予行政处分。"
     scopeNote := "两分量逐分量锁死：以擅自收费或者不按照法定项目和标准收费为必要条失败关闭，第一分量为由其上级行政机关或者监察机关责令退还非法收取的费用，第二分量为对直接负责的主管人员和其他直接责任人员依法给予行政处分，两项并列羁束义务分别锁死、不互相推导；「法定项目和标准」「非法收取的费用」由外部核定，与第58条不得收取任何费用、第59条收费上缴国库按条款分列。"
     externalFacts := ["行政机关是否擅自收费或者不按照法定项目和标准收费", "是否责令退还非法收取的费用", "是否对直接负责的主管人员和其他直接责任人员依法给予行政处分"] },
   fun unauthorizedOrNonStatutoryFee refundOfIllegallyCollectedFees administrativeDiscipline => (if unauthorizedOrNonStatutoryFee = .established then refundOfIllegallyCollectedFees else .undetermined, if unauthorizedOrNonStatutoryFee = .established then administrativeDiscipline else .undetermined)⟩

/-- 截留、挪用、私分或者变相私分实施行政许可依法收取的费用的，予以追缴；对直接负责的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art75FeeMisappropriationRecovery : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 75) "2"
       "截留、挪用、私分或者变相私分实施行政许可依法收取的费用的，予以追缴；对直接负责的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "截留、挪用、私分或者变相私分实施行政许可依法收取的费用的，予以追缴；对直接负责的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     scopeNote := "两分量逐分量锁死：以截留、挪用、私分或者变相私分实施行政许可依法收取的费用为必要条失败关闭，第一分量为予以追缴与对直接负责的主管人员和其他直接责任人员依法给予行政处分两项并列羁束义务合取；第二分量在同一事实基础上另以构成犯罪为合取门控，依法追究刑事责任，构成犯罪未获确证时保持未定。四类侵占方式为开放列举由外部核定，与本条第1款违法收费按行为类型分列。"
     externalFacts := ["是否截留、挪用、私分或者变相私分实施行政许可依法收取的费用", "是否予以追缴", "是否对直接负责的主管人员和其他直接责任人员依法给予行政处分", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun feeMisappropriation recoveryOfFees administrativeDiscipline constitutesCrime criminalLiability => (if feeMisappropriation = .established then (recoveryOfFees).and (administrativeDiscipline) else .undetermined, if (feeMisappropriation).and (constitutesCrime) = .established then criminalLiability else .undetermined)⟩

/-- 行政机关违法实施行政许可，给当事人的合法权益造成损害的，应当依照国家赔偿法的规定给予赔偿。 -/
@[legal_model] def art76StateCompensation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 76) "1"
       "行政机关违法实施行政许可，给当事人的合法权益造成损害的，应当依照国家赔偿法的规定给予赔偿。"
     methods := [.literal, .systematic]
     conclusion := "行政机关违法实施行政许可，给当事人的合法权益造成损害的，应当依照国家赔偿法的规定给予赔偿。"
     scopeNote := "以行政机关违法实施行政许可与给当事人的合法权益造成损害两项合取为必要条失败关闭，应当依照国家赔偿法的规定给予赔偿为羁束义务恒等传播；赔偿范围、标准与程序依国家赔偿法转致由外部核定、不臆造，不与第69条第4款依第一款撤销的赔偿或第8条变更撤回的补偿互推（术语与条款相对性分列）。"
     externalFacts := ["行政机关是否违法实施行政许可", "是否给当事人的合法权益造成损害", "是否依照国家赔偿法的规定给予赔偿"] },
   fun unlawfulImplementationOfLicense lawfulRightsDamaged compensationUnderStateCompensationLaw => if (unlawfulImplementationOfLicense).and (lawfulRightsDamaged) = .established then compensationUnderStateCompensationLaw else .undetermined⟩

/-- 行政机关不依法履行监督职责或者监督不力，造成严重后果的，由其上级行政机关或者监察机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art77SupervisionFailureLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 77) "1"
       "行政机关不依法履行监督职责或者监督不力，造成严重后果的，由其上级行政机关或者监察机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "行政机关不依法履行监督职责或者监督不力，造成严重后果的，由其上级行政机关或者监察机关责令改正，对直接负责的主管人员和其他直接责任人员依法给予行政处分；构成犯罪的，依法追究刑事责任。"
     scopeNote := "两分量逐分量锁死：以不依法履行监督职责或者监督不力与造成严重后果两项合取为必要条失败关闭，第一分量为责令改正并对直接负责的主管人员和其他直接责任人员依法给予行政处分的羁束义务；第二分量在同一合取基础上另以构成犯罪为门控，依法追究刑事责任，任一项未获确证时保持未定、不越级。「严重后果」为开放概念由外部核定，与第61条监督制度义务、第63条监督检查禁止按条款分列。"
     externalFacts := ["行政机关是否不依法履行监督职责或者监督不力", "是否造成严重后果", "是否责令改正并依法给予行政处分", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun supervisionDutyNotPerformedOrInadequate seriousConsequences orderToRectifyAndDiscipline constitutesCrime criminalLiability => (if (supervisionDutyNotPerformedOrInadequate).and (seriousConsequences) = .established then orderToRectifyAndDiscipline else .undetermined, if ((supervisionDutyNotPerformedOrInadequate).and (seriousConsequences)).and (constitutesCrime) = .established then criminalLiability else .undetermined)⟩

/-- 行政许可申请人隐瞒有关情况或者提供虚假材料申请行政许可的，行政机关不予受理或者不予行政许可，并给予警告；行政许可申请属于直接关系公共安全、人身健康、生命财产安全事项的，申请人在一年内不得再次申请该行政许可。 -/
@[legal_model] def art78FalseApplicationBar : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 78) "1"
       "行政许可申请人隐瞒有关情况或者提供虚假材料申请行政许可的，行政机关不予受理或者不予行政许可，并给予警告；行政许可申请属于直接关系公共安全、人身健康、生命财产安全事项的，申请人在一年内不得再次申请该行政许可。"
     methods := [.literal, .systematic]
     conclusion := "行政许可申请人隐瞒有关情况或者提供虚假材料申请行政许可的，行政机关不予受理或者不予行政许可，并给予警告；行政许可申请属于直接关系公共安全、人身健康、生命财产安全事项的，申请人在一年内不得再次申请该行政许可。"
     scopeNote := "两分量按法效与加重后果分列：第一分量以隐瞒有关情况或者提供虚假材料申请行政许可为必要条失败关闭，不予受理或者不予行政许可并给予警告为羁束性法效恒等传播；第二分量在同一事实基础上另以行政许可申请属于直接关系公共安全、人身健康、生命财产安全事项为合取门控，申请人在一年内不得再次申请该行政许可为法定禁止恒等映射、不以 .not 倒置，「一年内」按公历期间由外部核定不硬编码天数，不建有限枚举，也不与第79条欺骗贿赂取得许可的三年禁申互推。"
     externalFacts := ["行政许可申请人是否隐瞒有关情况或者提供虚假材料申请行政许可", "行政机关是否不予受理或者不予行政许可并给予警告", "行政许可申请是否属于直接关系公共安全、人身健康、生命财产安全事项", "申请人是否在一年内不得再次申请该行政许可"] },
   fun concealmentOrFalseMaterials nonAcceptanceOrRefusalAndWarning publicSafetyRelatedApplication oneYearReapplicationBar => (if concealmentOrFalseMaterials = .established then nonAcceptanceOrRefusalAndWarning else .undetermined, if (concealmentOrFalseMaterials).and (publicSafetyRelatedApplication) = .established then oneYearReapplicationBar else .undetermined)⟩

/-- 被许可人以欺骗、贿赂等不正当手段取得行政许可的，行政机关应当依法给予行政处罚；取得的行政许可属于直接关系公共安全、人身健康、生命财产安全事项的，申请人在三年内不得再次申请该行政许可；构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art79FraudulentLicenseSanctions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 79) "1"
       "被许可人以欺骗、贿赂等不正当手段取得行政许可的，行政机关应当依法给予行政处罚；取得的行政许可属于直接关系公共安全、人身健康、生命财产安全事项的，申请人在三年内不得再次申请该行政许可；构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "被许可人以欺骗、贿赂等不正当手段取得行政许可的，行政机关应当依法给予行政处罚；取得的行政许可属于直接关系公共安全、人身健康、生命财产安全事项的，申请人在三年内不得再次申请该行政许可；构成犯罪的，依法追究刑事责任。"
     scopeNote := "两分量逐分量锁死：第一分量以被许可人以欺骗、贿赂等不正当手段取得行政许可为必要条失败关闭，行政机关应当依法给予行政处罚为羁束义务；第二分量在同一事实基础上另以取得的行政许可属于直接关系公共安全、人身健康、生命财产安全事项为合取门控，申请人在三年内不得再次申请该行政许可与构成犯罪时依法追究刑事责任作 established 主导择一析取（刑责另以构成犯罪为内层失败关闭门控），门控未获确证时保持未定。「三年内」按公历期间由外部核定不硬编码天数；与第69条第2款欺诈取得的应当撤销、第78条一年内禁申按条款相对性分列。"
     externalFacts := ["被许可人是否以欺骗、贿赂等不正当手段取得行政许可", "行政机关是否依法给予行政处罚", "取得的行政许可是否属于直接关系公共安全、人身健康、生命财产安全事项", "申请人是否在三年内不得再次申请该行政许可", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun fraudOrBriberyAcquisition administrativePenalty publicSafetyRelatedLicense threeYearReapplicationBar constitutesCrime criminalLiability => (if fraudOrBriberyAcquisition = .established then administrativePenalty else .undetermined, if (fraudOrBriberyAcquisition).and (publicSafetyRelatedLicense) = .established then (threeYearReapplicationBar).or (if constitutesCrime = .established then criminalLiability else .undetermined) else .undetermined)⟩

/-- 被许可人有下列行为之一的，行政机关应当依法给予行政处罚；构成犯罪的，依法追究刑事责任： -/
@[legal_model] def art80LicenseeViolationSanctions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 80) "1"
       "被许可人有下列行为之一的，行政机关应当依法给予行政处罚；构成犯罪的，依法追究刑事责任："
     methods := [.literal, .systematic]
     conclusion := "被许可人有下列行为之一的，行政机关应当依法给予行政处罚；构成犯罪的，依法追究刑事责任："
     scopeNote := "两分量逐分量锁死：以被许可人有第（一）至（四）项行为之一为必要条失败关闭，第一分量为行政机关应当依法给予行政处罚的羁束义务，第二分量在同一事实基础上另以构成犯罪为合取门控依法追究刑事责任，构成犯罪未获确证时保持未定。四项行为（含第（四）项「法律、法规、规章规定的其他违法行为」）为开放列举由外部核定、不臆断穷尽，与第79条欺诈取得许可、第81条未经许可擅自从事按主体与行为类型分列。"
     externalFacts := ["被许可人是否具备第80条所列行为之一", "行政机关是否依法给予行政处罚", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun oneOfFourLicenseeViolations administrativePenalty constitutesCrime criminalLiability => (if oneOfFourLicenseeViolations = .established then administrativePenalty else .undetermined, if (oneOfFourLicenseeViolations).and (constitutesCrime) = .established then criminalLiability else .undetermined)⟩

/-- 公民、法人或者其他组织未经行政许可，擅自从事依法应当取得行政许可的活动的，行政机关应当依法采取措施予以制止，并依法给予行政处罚；构成犯罪的，依法追究刑事责任。 -/
@[legal_model] def art81UnlicensedActivitySanctions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_043", "2019-04-23"⟩ (.ordinary 81) "1"
       "公民、法人或者其他组织未经行政许可，擅自从事依法应当取得行政许可的活动的，行政机关应当依法采取措施予以制止，并依法给予行政处罚；构成犯罪的，依法追究刑事责任。"
     methods := [.literal, .systematic]
     conclusion := "公民、法人或者其他组织未经行政许可，擅自从事依法应当取得行政许可的活动的，行政机关应当依法采取措施予以制止，并依法给予行政处罚；构成犯罪的，依法追究刑事责任。"
     scopeNote := "两分量逐分量锁死：以公民、法人或者其他组织未经行政许可擅自从事依法应当取得行政许可的活动为必要条失败关闭，第一分量为行政机关应当依法采取措施予以制止并依法给予行政处罚的羁束义务；第二分量在同一事实基础上另以构成犯罪为合取门控依法追究刑事责任，构成犯罪未获确证时保持未定。「依法应当取得行政许可的活动」「依法采取措施」由外部核定，不与第80条被许可人违法行为或第78条申请人虚假申请互推。"
     externalFacts := ["公民、法人或者其他组织是否未经行政许可擅自从事依法应当取得行政许可的活动", "行政机关是否依法采取措施予以制止并依法给予行政处罚", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun unlicensedActivityRequiringLicense measuresToStopAndPenalty constitutesCrime criminalLiability => (if unlicensedActivityRequiringLicense = .established then measuresToStopAndPenalty else .undetermined, if (unlicensedActivityRequiringLicense).and (constitutesCrime) = .established then criminalLiability else .undetermined)⟩

theorem art60_superior_supervision_and_correction_states :
    (art60SuperiorSupervisionAndCorrection.expected .established .established).1 = .established ∧ (art60SuperiorSupervisionAndCorrection.expected .established .established).2 = .established ∧
    (art60SuperiorSupervisionAndCorrection.expected .negated .established).1 = .undetermined ∧ (art60SuperiorSupervisionAndCorrection.expected .negated .established).2 = .undetermined ∧
    (art60SuperiorSupervisionAndCorrection.expected .established .undetermined).1 = .established ∧ (art60SuperiorSupervisionAndCorrection.expected .established .undetermined).2 = .undetermined := by decide

theorem art60_superior_supervision_and_correction_components_distinct :
    (art60SuperiorSupervisionAndCorrection.expected .established .negated).1 = .established ∧ (art60SuperiorSupervisionAndCorrection.expected .established .negated).2 = .negated := by decide

theorem art60_superior_supervision_and_correction_gate_undetermined_witness :
    (art60SuperiorSupervisionAndCorrection.expected .undetermined .established).1 = .undetermined ∧ (art60SuperiorSupervisionAndCorrection.expected .undetermined .established).2 = .undetermined := by decide

theorem art60_superior_supervision_and_correction_provision_article : art60SuperiorSupervisionAndCorrection.provision.article = .ordinary 60 := by decide

theorem art61_supervision_system_and_record_review_states :
    (art61SupervisionSystemAndRecordReview.expected .established .established .established).1 = .established ∧ (art61SupervisionSystemAndRecordReview.expected .established .established .established).2 = .established ∧
    (art61SupervisionSystemAndRecordReview.expected .established .established .negated).1 = .negated ∧ (art61SupervisionSystemAndRecordReview.expected .established .established .negated).2 = .established ∧
    (art61SupervisionSystemAndRecordReview.expected .established .established .undetermined).1 = .undetermined ∧ (art61SupervisionSystemAndRecordReview.expected .established .established .undetermined).2 = .established := by decide

theorem art61_supervision_system_and_record_review_components_distinct :
    (art61SupervisionSystemAndRecordReview.expected .established .established .negated).1 = .negated ∧ (art61SupervisionSystemAndRecordReview.expected .established .established .negated).2 = .established := by decide

theorem art61_supervision_system_and_record_review_gate_undetermined_witness :
    (art61SupervisionSystemAndRecordReview.expected .established .undetermined .established).1 = .undetermined ∧ (art61SupervisionSystemAndRecordReview.expected .established .undetermined .established).2 = .established ∧
    (art61SupervisionSystemAndRecordReview.expected .undetermined .established .established).1 = .undetermined ∧ (art61SupervisionSystemAndRecordReview.expected .undetermined .established .established).2 = .undetermined ∧
    (art61SupervisionSystemAndRecordReview.expected .undetermined .undetermined .established).1 = .undetermined ∧ (art61SupervisionSystemAndRecordReview.expected .undetermined .undetermined .established).2 = .undetermined := by decide

theorem art61_supervision_system_and_record_review_provision_article : art61SupervisionSystemAndRecordReview.provision.article = .ordinary 61 := by decide

theorem art61_inspection_record_and_public_access_states :
    (art61InspectionRecordAndPublicAccess.expected .established .established .established).1 = .established ∧ (art61InspectionRecordAndPublicAccess.expected .established .established .established).2 = .established ∧
    (art61InspectionRecordAndPublicAccess.expected .established .negated .established).1 = .undetermined ∧ (art61InspectionRecordAndPublicAccess.expected .established .negated .established).2 = .undetermined ∧
    (art61InspectionRecordAndPublicAccess.expected .established .established .undetermined).1 = .established ∧ (art61InspectionRecordAndPublicAccess.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art61_inspection_record_and_public_access_components_distinct :
    (art61InspectionRecordAndPublicAccess.expected .established .established .negated).1 = .established ∧ (art61InspectionRecordAndPublicAccess.expected .established .established .negated).2 = .negated := by decide

theorem art61_inspection_record_and_public_access_gate_undetermined_witness :
    (art61InspectionRecordAndPublicAccess.expected .undetermined .established .established).1 = .undetermined ∧ (art61InspectionRecordAndPublicAccess.expected .undetermined .established .established).2 = .established ∧
    (art61InspectionRecordAndPublicAccess.expected .established .undetermined .established).1 = .undetermined ∧ (art61InspectionRecordAndPublicAccess.expected .established .undetermined .established).2 = .undetermined ∧
    (art61InspectionRecordAndPublicAccess.expected .undetermined .undetermined .established).1 = .undetermined ∧ (art61InspectionRecordAndPublicAccess.expected .undetermined .undetermined .established).2 = .undetermined := by decide

theorem art61_inspection_record_and_public_access_provision_article : art61InspectionRecordAndPublicAccess.provision.article = .ordinary 61 := by decide

theorem art61_archive_system_interconnection_states :
    art61ArchiveSystemInterconnection.expected .established .established .established = .established ∧
    art61ArchiveSystemInterconnection.expected .established .established .negated = .negated ∧
    art61ArchiveSystemInterconnection.expected .established .established .undetermined = .undetermined := by decide

theorem art61_archive_system_interconnection_established_iff (conditionsCreatedForInterconnection : FactStatus) (archiveSystemInterconnection : FactStatus) (activityVerificationViaInterconnection : FactStatus) :
    art61ArchiveSystemInterconnection.expected conditionsCreatedForInterconnection archiveSystemInterconnection activityVerificationViaInterconnection = .established ↔ ((conditionsCreatedForInterconnection = .established ∧ archiveSystemInterconnection = .established) ∧ activityVerificationViaInterconnection = .established) := by
  cases conditionsCreatedForInterconnection <;> cases archiveSystemInterconnection <;> cases activityVerificationViaInterconnection <;> decide

theorem art61_archive_system_interconnection_negated_iff (conditionsCreatedForInterconnection : FactStatus) (archiveSystemInterconnection : FactStatus) (activityVerificationViaInterconnection : FactStatus) :
    art61ArchiveSystemInterconnection.expected conditionsCreatedForInterconnection archiveSystemInterconnection activityVerificationViaInterconnection = .negated ↔ ((conditionsCreatedForInterconnection = .established ∧ archiveSystemInterconnection = .established) ∧ activityVerificationViaInterconnection = .negated) := by
  cases conditionsCreatedForInterconnection <;> cases archiveSystemInterconnection <;> cases activityVerificationViaInterconnection <;> decide

theorem art61_archive_system_interconnection_gate_undetermined_witness :
    art61ArchiveSystemInterconnection.expected .established .undetermined .established = .undetermined ∧
    art61ArchiveSystemInterconnection.expected .undetermined .established .established = .undetermined ∧
    art61ArchiveSystemInterconnection.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art61_archive_system_interconnection_provision_article : art61ArchiveSystemInterconnection.provision.article = .ordinary 61 := by decide

theorem art62_inspection_powers_and_licensee_duty_states :
    (art62InspectionPowersAndLicenseeDuty.expected .established .established .established .established).1 = .established ∧ (art62InspectionPowersAndLicenseeDuty.expected .established .established .established .established).2 = .established ∧
    (art62InspectionPowersAndLicenseeDuty.expected .established .negated .established .established).1 = .undetermined ∧ (art62InspectionPowersAndLicenseeDuty.expected .established .negated .established .established).2 = .established ∧
    (art62InspectionPowersAndLicenseeDuty.expected .established .established .established .undetermined).1 = .established ∧ (art62InspectionPowersAndLicenseeDuty.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art62_inspection_powers_and_licensee_duty_components_distinct :
    (art62InspectionPowersAndLicenseeDuty.expected .established .established .established .negated).1 = .established ∧ (art62InspectionPowersAndLicenseeDuty.expected .established .established .established .negated).2 = .negated := by decide

theorem art62_inspection_powers_and_licensee_duty_gate_undetermined_witness :
    (art62InspectionPowersAndLicenseeDuty.expected .established .undetermined .established .established).1 = .undetermined ∧ (art62InspectionPowersAndLicenseeDuty.expected .established .undetermined .established .established).2 = .established ∧
    (art62InspectionPowersAndLicenseeDuty.expected .undetermined .established .established .established).1 = .undetermined ∧ (art62InspectionPowersAndLicenseeDuty.expected .undetermined .established .established .established).2 = .established ∧
    (art62InspectionPowersAndLicenseeDuty.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art62InspectionPowersAndLicenseeDuty.expected .undetermined .undetermined .established .established).2 = .established ∧
    (art62InspectionPowersAndLicenseeDuty.expected .established .established .undetermined .established).1 = .established ∧ (art62InspectionPowersAndLicenseeDuty.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art62_inspection_powers_and_licensee_duty_provision_article : art62InspectionPowersAndLicenseeDuty.provision.article = .ordinary 62 := by decide

theorem art62_periodic_inspection_and_certificate_states :
    (art62PeriodicInspectionAndCertificate.expected .established .established .established .established).1 = .established ∧ (art62PeriodicInspectionAndCertificate.expected .established .established .established .established).2 = .established ∧
    (art62PeriodicInspectionAndCertificate.expected .established .negated .established .established).1 = .undetermined ∧ (art62PeriodicInspectionAndCertificate.expected .established .negated .established .established).2 = .undetermined ∧
    (art62PeriodicInspectionAndCertificate.expected .established .established .established .undetermined).1 = .established ∧ (art62PeriodicInspectionAndCertificate.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art62_periodic_inspection_and_certificate_components_distinct :
    (art62PeriodicInspectionAndCertificate.expected .established .established .established .negated).1 = .established ∧ (art62PeriodicInspectionAndCertificate.expected .established .established .established .negated).2 = .negated := by decide

theorem art62_periodic_inspection_and_certificate_gate_undetermined_witness :
    (art62PeriodicInspectionAndCertificate.expected .established .undetermined .established .established).1 = .undetermined ∧ (art62PeriodicInspectionAndCertificate.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art62PeriodicInspectionAndCertificate.expected .undetermined .established .established .established).1 = .undetermined ∧ (art62PeriodicInspectionAndCertificate.expected .undetermined .established .established .established).2 = .established ∧
    (art62PeriodicInspectionAndCertificate.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art62PeriodicInspectionAndCertificate.expected .undetermined .undetermined .established .established).2 = .undetermined ∧
    (art62PeriodicInspectionAndCertificate.expected .established .established .undetermined .established).1 = .established ∧ (art62PeriodicInspectionAndCertificate.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art62PeriodicInspectionAndCertificate.expected .established .undetermined .undetermined .established).1 = .undetermined ∧ (art62PeriodicInspectionAndCertificate.expected .established .undetermined .undetermined .established).2 = .undetermined := by decide

theorem art62_periodic_inspection_and_certificate_provision_article : art62PeriodicInspectionAndCertificate.provision.article = .ordinary 62 := by decide

theorem art63_supervision_prohibitions_states :
    art63SupervisionProhibitions.expected .established .established .established = .established ∧
    art63SupervisionProhibitions.expected .established .established .negated = .negated ∧
    art63SupervisionProhibitions.expected .established .established .undetermined = .undetermined := by decide

theorem art63_supervision_prohibitions_established_iff (obstructionOfNormalOperation : FactStatus) (solicitingOrAcceptingProperty : FactStatus) (seekingOtherBenefits : FactStatus) :
    art63SupervisionProhibitions.expected obstructionOfNormalOperation solicitingOrAcceptingProperty seekingOtherBenefits = .established ↔ ((obstructionOfNormalOperation = .established ∧ solicitingOrAcceptingProperty = .established) ∧ seekingOtherBenefits = .established) := by
  cases obstructionOfNormalOperation <;> cases solicitingOrAcceptingProperty <;> cases seekingOtherBenefits <;> decide

theorem art63_supervision_prohibitions_negated_iff (obstructionOfNormalOperation : FactStatus) (solicitingOrAcceptingProperty : FactStatus) (seekingOtherBenefits : FactStatus) :
    art63SupervisionProhibitions.expected obstructionOfNormalOperation solicitingOrAcceptingProperty seekingOtherBenefits = .negated ↔ ((obstructionOfNormalOperation = .negated ∨ solicitingOrAcceptingProperty = .negated) ∨ seekingOtherBenefits = .negated) := by
  cases obstructionOfNormalOperation <;> cases solicitingOrAcceptingProperty <;> cases seekingOtherBenefits <;> decide

theorem art63_supervision_prohibitions_provision_article : art63SupervisionProhibitions.provision.article = .ordinary 63 := by decide

theorem art64_cross_region_violation_notification_states :
    art64CrossRegionViolationNotification.expected .established .established .established = .established ∧
    art64CrossRegionViolationNotification.expected .established .established .negated = .negated ∧
    art64CrossRegionViolationNotification.expected .established .established .undetermined = .undetermined := by decide

theorem art64_cross_region_violation_notification_established_iff (violationOutsideGrantingAuthorityRegion : FactStatus) (violationFactsAndDispositionResult : FactStatus) (notificationToGrantingAuthority : FactStatus) :
    art64CrossRegionViolationNotification.expected violationOutsideGrantingAuthorityRegion violationFactsAndDispositionResult notificationToGrantingAuthority = .established ↔ ((violationOutsideGrantingAuthorityRegion = .established ∧ violationFactsAndDispositionResult = .established) ∧ notificationToGrantingAuthority = .established) := by
  cases violationOutsideGrantingAuthorityRegion <;> cases violationFactsAndDispositionResult <;> cases notificationToGrantingAuthority <;> decide

theorem art64_cross_region_violation_notification_negated_iff (violationOutsideGrantingAuthorityRegion : FactStatus) (violationFactsAndDispositionResult : FactStatus) (notificationToGrantingAuthority : FactStatus) :
    art64CrossRegionViolationNotification.expected violationOutsideGrantingAuthorityRegion violationFactsAndDispositionResult notificationToGrantingAuthority = .negated ↔ ((violationOutsideGrantingAuthorityRegion = .established ∧ violationFactsAndDispositionResult = .established) ∧ notificationToGrantingAuthority = .negated) := by
  cases violationOutsideGrantingAuthorityRegion <;> cases violationFactsAndDispositionResult <;> cases notificationToGrantingAuthority <;> decide

theorem art64_cross_region_violation_notification_gate_undetermined_witness :
    art64CrossRegionViolationNotification.expected .established .undetermined .established = .undetermined ∧
    art64CrossRegionViolationNotification.expected .undetermined .established .established = .undetermined ∧
    art64CrossRegionViolationNotification.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art64_cross_region_violation_notification_provision_article : art64CrossRegionViolationNotification.provision.article = .ordinary 64 := by decide

theorem art65_report_right_and_handling_duty_states :
    (art65ReportRightAndHandlingDuty.expected .established .established).1 = .established ∧ (art65ReportRightAndHandlingDuty.expected .established .established).2 = .established ∧
    (art65ReportRightAndHandlingDuty.expected .negated .established).1 = .undetermined ∧ (art65ReportRightAndHandlingDuty.expected .negated .established).2 = .undetermined ∧
    (art65ReportRightAndHandlingDuty.expected .established .undetermined).1 = .established ∧ (art65ReportRightAndHandlingDuty.expected .established .undetermined).2 = .undetermined := by decide

theorem art65_report_right_and_handling_duty_components_distinct :
    (art65ReportRightAndHandlingDuty.expected .established .negated).1 = .established ∧ (art65ReportRightAndHandlingDuty.expected .established .negated).2 = .negated := by decide

theorem art65_report_right_and_handling_duty_gate_undetermined_witness :
    (art65ReportRightAndHandlingDuty.expected .undetermined .established).1 = .undetermined ∧ (art65ReportRightAndHandlingDuty.expected .undetermined .established).2 = .undetermined := by decide

theorem art65_report_right_and_handling_duty_provision_article : art65ReportRightAndHandlingDuty.provision.article = .ordinary 65 := by decide

theorem art66_resource_obligation_remedy_states :
    (art66ResourceObligationRemedy.expected .established .established .established .established .established).1 = .established ∧ (art66ResourceObligationRemedy.expected .established .established .established .established .established).2 = .established ∧
    (art66ResourceObligationRemedy.expected .established .established .negated .established .established).1 = .negated ∧ (art66ResourceObligationRemedy.expected .established .established .negated .established .established).2 = .undetermined ∧
    (art66ResourceObligationRemedy.expected .established .established .undetermined .established .established).1 = .undetermined ∧ (art66ResourceObligationRemedy.expected .established .established .undetermined .established .established).2 = .undetermined ∧
    (art66ResourceObligationRemedy.expected .established .established .established .established .undetermined).1 = .established ∧ (art66ResourceObligationRemedy.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art66_resource_obligation_remedy_components_distinct :
    (art66ResourceObligationRemedy.expected .established .established .established .established .negated).1 = .established ∧ (art66ResourceObligationRemedy.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art66_resource_obligation_remedy_gate_undetermined_witness :
    (art66ResourceObligationRemedy.expected .undetermined .established .established .established .established).1 = .established ∧ (art66ResourceObligationRemedy.expected .undetermined .established .established .established .established).2 = .established ∧
    (art66ResourceObligationRemedy.expected .established .undetermined .established .established .established).1 = .established ∧ (art66ResourceObligationRemedy.expected .established .undetermined .established .established .established).2 = .established ∧
    (art66ResourceObligationRemedy.expected .undetermined .undetermined .established .established .established).1 = .undetermined ∧ (art66ResourceObligationRemedy.expected .undetermined .undetermined .established .established .established).2 = .established ∧
    (art66ResourceObligationRemedy.expected .established .established .established .undetermined .established).1 = .established ∧ (art66ResourceObligationRemedy.expected .established .established .established .undetermined .established).2 = .undetermined ∧
    (art66ResourceObligationRemedy.expected .established .established .undetermined .established .established).1 = .undetermined ∧ (art66ResourceObligationRemedy.expected .established .established .undetermined .established .established).2 = .undetermined ∧
    (art66ResourceObligationRemedy.expected .established .established .undetermined .undetermined .established).1 = .undetermined ∧ (art66ResourceObligationRemedy.expected .established .established .undetermined .undetermined .established).2 = .undetermined := by decide

theorem art66_resource_obligation_remedy_provision_article : art66ResourceObligationRemedy.provision.article = .ordinary 66 := by decide

theorem art67_universal_service_and_closure_bar_states :
    (art67UniversalServiceAndClosureBar.expected .established .established .established .established).1 = .established ∧ (art67UniversalServiceAndClosureBar.expected .established .established .established .established).2 = .established ∧
    (art67UniversalServiceAndClosureBar.expected .established .negated .established .established).1 = .undetermined ∧ (art67UniversalServiceAndClosureBar.expected .established .negated .established .established).2 = .established ∧
    (art67UniversalServiceAndClosureBar.expected .established .established .established .undetermined).1 = .established ∧ (art67UniversalServiceAndClosureBar.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art67_universal_service_and_closure_bar_components_distinct :
    (art67UniversalServiceAndClosureBar.expected .established .established .established .negated).1 = .established ∧ (art67UniversalServiceAndClosureBar.expected .established .established .established .negated).2 = .negated := by decide

theorem art67_universal_service_and_closure_bar_gate_undetermined_witness :
    (art67UniversalServiceAndClosureBar.expected .undetermined .established .established .established).1 = .undetermined ∧ (art67UniversalServiceAndClosureBar.expected .undetermined .established .established .established).2 = .established ∧
    (art67UniversalServiceAndClosureBar.expected .established .undetermined .established .established).1 = .undetermined ∧ (art67UniversalServiceAndClosureBar.expected .established .undetermined .established .established).2 = .established ∧
    (art67UniversalServiceAndClosureBar.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art67UniversalServiceAndClosureBar.expected .undetermined .undetermined .established .established).2 = .established ∧
    (art67UniversalServiceAndClosureBar.expected .established .established .undetermined .established).1 = .established ∧ (art67UniversalServiceAndClosureBar.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art67_universal_service_and_closure_bar_provision_article : art67UniversalServiceAndClosureBar.provision.article = .ordinary 67 := by decide

theorem art67_obligation_enforcement_states :
    art67ObligationEnforcement.expected .established .established .established = .established ∧
    art67ObligationEnforcement.expected .established .negated .negated = .negated ∧
    art67ObligationEnforcement.expected .established .negated .undetermined = .undetermined ∧
    art67ObligationEnforcement.expected .established .established .undetermined = .established := by decide

theorem art67_obligation_enforcement_established_iff (licenseeNonPerformanceOfPriorDuties : FactStatus) (orderToRectify : FactStatus) (effectiveMeasuresToUrgePerformance : FactStatus) :
    art67ObligationEnforcement.expected licenseeNonPerformanceOfPriorDuties orderToRectify effectiveMeasuresToUrgePerformance = .established ↔ (licenseeNonPerformanceOfPriorDuties = .established ∧ (orderToRectify = .established ∨ effectiveMeasuresToUrgePerformance = .established)) := by
  cases licenseeNonPerformanceOfPriorDuties <;> cases orderToRectify <;> cases effectiveMeasuresToUrgePerformance <;> decide

theorem art67_obligation_enforcement_negated_iff (licenseeNonPerformanceOfPriorDuties : FactStatus) (orderToRectify : FactStatus) (effectiveMeasuresToUrgePerformance : FactStatus) :
    art67ObligationEnforcement.expected licenseeNonPerformanceOfPriorDuties orderToRectify effectiveMeasuresToUrgePerformance = .negated ↔ (licenseeNonPerformanceOfPriorDuties = .established ∧ (orderToRectify = .negated ∧ effectiveMeasuresToUrgePerformance = .negated)) := by
  cases licenseeNonPerformanceOfPriorDuties <;> cases orderToRectify <;> cases effectiveMeasuresToUrgePerformance <;> decide

theorem art67_obligation_enforcement_gate_undetermined_witness :
    art67ObligationEnforcement.expected .undetermined .established .established = .undetermined := by decide

theorem art67_obligation_enforcement_provision_article : art67ObligationEnforcement.provision.article = .ordinary 67 := by decide

theorem art68_self_inspection_system_duty_states :
    art68SelfInspectionSystemDuty.expected .established .established = .established ∧
    art68SelfInspectionSystemDuty.expected .established .negated = .negated ∧
    art68SelfInspectionSystemDuty.expected .established .undetermined = .undetermined := by decide

theorem art68_self_inspection_system_duty_established_iff (importantFacilityWithinScope : FactStatus) (urgeSelfInspectionSystem : FactStatus) :
    art68SelfInspectionSystemDuty.expected importantFacilityWithinScope urgeSelfInspectionSystem = .established ↔ (importantFacilityWithinScope = .established ∧ urgeSelfInspectionSystem = .established) := by
  cases importantFacilityWithinScope <;> cases urgeSelfInspectionSystem <;> decide

theorem art68_self_inspection_system_duty_negated_iff (importantFacilityWithinScope : FactStatus) (urgeSelfInspectionSystem : FactStatus) :
    art68SelfInspectionSystemDuty.expected importantFacilityWithinScope urgeSelfInspectionSystem = .negated ↔ (importantFacilityWithinScope = .established ∧ urgeSelfInspectionSystem = .negated) := by
  cases importantFacilityWithinScope <;> cases urgeSelfInspectionSystem <;> decide

theorem art68_self_inspection_system_duty_gate_undetermined_witness :
    art68SelfInspectionSystemDuty.expected .undetermined .established = .undetermined := by decide

theorem art68_self_inspection_system_duty_provision_article : art68SelfInspectionSystemDuty.provision.article = .ordinary 68 := by decide

theorem art68_safety_hazard_orders_states :
    art68SafetyHazardOrders.expected .established .established .established .established = .established ∧
    art68SafetyHazardOrders.expected .established .established .established .negated = .negated ∧
    art68SafetyHazardOrders.expected .established .established .established .undetermined = .undetermined := by decide

theorem art68_safety_hazard_orders_established_iff (supervisionInspectionConducted : FactStatus) (safetyHazardDiscovered : FactStatus) (orderToStopConstructionAndUse : FactStatus) (orderToRectifyImmediately : FactStatus) :
    art68SafetyHazardOrders.expected supervisionInspectionConducted safetyHazardDiscovered orderToStopConstructionAndUse orderToRectifyImmediately = .established ↔ ((supervisionInspectionConducted = .established ∧ safetyHazardDiscovered = .established) ∧ (orderToStopConstructionAndUse = .established ∧ orderToRectifyImmediately = .established)) := by
  cases supervisionInspectionConducted <;> cases safetyHazardDiscovered <;> cases orderToStopConstructionAndUse <;> cases orderToRectifyImmediately <;> decide

theorem art68_safety_hazard_orders_gate_undetermined_witness :
    art68SafetyHazardOrders.expected .established .undetermined .established .established = .undetermined ∧
    art68SafetyHazardOrders.expected .undetermined .established .established .established = .undetermined ∧
    art68SafetyHazardOrders.expected .undetermined .undetermined .established .established = .undetermined := by decide

theorem art68_safety_hazard_orders_provision_article : art68SafetyHazardOrders.provision.article = .ordinary 68 := by decide

theorem art69_discretionary_revocation_states :
    art69DiscretionaryRevocation.expected .established .established .established = .established ∧
    art69DiscretionaryRevocation.expected .established .established .negated = .negated ∧
    art69DiscretionaryRevocation.expected .established .established .undetermined = .undetermined := by decide

theorem art69_discretionary_revocation_established_iff (oneOfRevocationGrounds : FactStatus) (interestedPartyRequestOrExOfficio : FactStatus) (revocationOfLicense : FactStatus) :
    art69DiscretionaryRevocation.expected oneOfRevocationGrounds interestedPartyRequestOrExOfficio revocationOfLicense = .established ↔ ((oneOfRevocationGrounds = .established ∧ interestedPartyRequestOrExOfficio = .established) ∧ revocationOfLicense = .established) := by
  cases oneOfRevocationGrounds <;> cases interestedPartyRequestOrExOfficio <;> cases revocationOfLicense <;> decide

theorem art69_discretionary_revocation_negated_iff (oneOfRevocationGrounds : FactStatus) (interestedPartyRequestOrExOfficio : FactStatus) (revocationOfLicense : FactStatus) :
    art69DiscretionaryRevocation.expected oneOfRevocationGrounds interestedPartyRequestOrExOfficio revocationOfLicense = .negated ↔ ((oneOfRevocationGrounds = .established ∧ interestedPartyRequestOrExOfficio = .established) ∧ revocationOfLicense = .negated) := by
  cases oneOfRevocationGrounds <;> cases interestedPartyRequestOrExOfficio <;> cases revocationOfLicense <;> decide

theorem art69_discretionary_revocation_gate_undetermined_witness :
    art69DiscretionaryRevocation.expected .established .undetermined .established = .undetermined ∧
    art69DiscretionaryRevocation.expected .undetermined .established .established = .undetermined ∧
    art69DiscretionaryRevocation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art69_discretionary_revocation_provision_article : art69DiscretionaryRevocation.provision.article = .ordinary 69 := by decide

theorem art69_fraudulent_acquisition_revocation_states :
    art69FraudulentAcquisitionRevocation.expected .established .established = .established ∧
    art69FraudulentAcquisitionRevocation.expected .established .negated = .negated ∧
    art69FraudulentAcquisitionRevocation.expected .established .undetermined = .undetermined := by decide

theorem art69_fraudulent_acquisition_revocation_established_iff (fraudOrBriberyAcquisition : FactStatus) (mandatoryRevocation : FactStatus) :
    art69FraudulentAcquisitionRevocation.expected fraudOrBriberyAcquisition mandatoryRevocation = .established ↔ (fraudOrBriberyAcquisition = .established ∧ mandatoryRevocation = .established) := by
  cases fraudOrBriberyAcquisition <;> cases mandatoryRevocation <;> decide

theorem art69_fraudulent_acquisition_revocation_negated_iff (fraudOrBriberyAcquisition : FactStatus) (mandatoryRevocation : FactStatus) :
    art69FraudulentAcquisitionRevocation.expected fraudOrBriberyAcquisition mandatoryRevocation = .negated ↔ (fraudOrBriberyAcquisition = .established ∧ mandatoryRevocation = .negated) := by
  cases fraudOrBriberyAcquisition <;> cases mandatoryRevocation <;> decide

theorem art69_fraudulent_acquisition_revocation_gate_undetermined_witness :
    art69FraudulentAcquisitionRevocation.expected .undetermined .established = .undetermined := by decide

theorem art69_fraudulent_acquisition_revocation_provision_article : art69FraudulentAcquisitionRevocation.provision.article = .ordinary 69 := by decide

theorem art69_public_interest_no_revocation_states :
    art69PublicInterestNoRevocation.expected .established .established .established = .established ∧
    art69PublicInterestNoRevocation.expected .established .established .negated = .negated ∧
    art69PublicInterestNoRevocation.expected .established .established .undetermined = .undetermined := by decide

theorem art69_public_interest_no_revocation_established_iff (revocationUnderPriorTwoParagraphs : FactStatus) (majorPublicInterestDamage : FactStatus) (noRevocation : FactStatus) :
    art69PublicInterestNoRevocation.expected revocationUnderPriorTwoParagraphs majorPublicInterestDamage noRevocation = .established ↔ ((revocationUnderPriorTwoParagraphs = .established ∧ majorPublicInterestDamage = .established) ∧ noRevocation = .established) := by
  cases revocationUnderPriorTwoParagraphs <;> cases majorPublicInterestDamage <;> cases noRevocation <;> decide

theorem art69_public_interest_no_revocation_negated_iff (revocationUnderPriorTwoParagraphs : FactStatus) (majorPublicInterestDamage : FactStatus) (noRevocation : FactStatus) :
    art69PublicInterestNoRevocation.expected revocationUnderPriorTwoParagraphs majorPublicInterestDamage noRevocation = .negated ↔ ((revocationUnderPriorTwoParagraphs = .established ∧ majorPublicInterestDamage = .established) ∧ noRevocation = .negated) := by
  cases revocationUnderPriorTwoParagraphs <;> cases majorPublicInterestDamage <;> cases noRevocation <;> decide

theorem art69_public_interest_no_revocation_gate_undetermined_witness :
    art69PublicInterestNoRevocation.expected .established .undetermined .established = .undetermined ∧
    art69PublicInterestNoRevocation.expected .undetermined .established .established = .undetermined ∧
    art69PublicInterestNoRevocation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art69_public_interest_no_revocation_provision_article : art69PublicInterestNoRevocation.provision.article = .ordinary 69 := by decide

theorem art69_compensation_and_benefit_protection_states :
    (art69CompensationAndBenefitProtection.expected .established .established .established .established .established).1 = .established ∧ (art69CompensationAndBenefitProtection.expected .established .established .established .established .established).2 = .established ∧
    (art69CompensationAndBenefitProtection.expected .established .established .negated .established .established).1 = .negated ∧ (art69CompensationAndBenefitProtection.expected .established .established .negated .established .established).2 = .established ∧
    (art69CompensationAndBenefitProtection.expected .established .established .undetermined .established .established).1 = .undetermined ∧ (art69CompensationAndBenefitProtection.expected .established .established .undetermined .established .established).2 = .established ∧
    (art69CompensationAndBenefitProtection.expected .established .established .established .established .undetermined).1 = .established ∧ (art69CompensationAndBenefitProtection.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art69_compensation_and_benefit_protection_components_distinct :
    (art69CompensationAndBenefitProtection.expected .established .established .established .established .negated).1 = .established ∧ (art69CompensationAndBenefitProtection.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art69_compensation_and_benefit_protection_gate_undetermined_witness :
    (art69CompensationAndBenefitProtection.expected .established .undetermined .established .established .established).1 = .undetermined ∧ (art69CompensationAndBenefitProtection.expected .established .undetermined .established .established .established).2 = .established ∧
    (art69CompensationAndBenefitProtection.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art69CompensationAndBenefitProtection.expected .undetermined .established .established .established .established).2 = .established ∧
    (art69CompensationAndBenefitProtection.expected .undetermined .undetermined .established .established .established).1 = .undetermined ∧ (art69CompensationAndBenefitProtection.expected .undetermined .undetermined .established .established .established).2 = .established ∧
    (art69CompensationAndBenefitProtection.expected .established .established .established .undetermined .established).1 = .established ∧ (art69CompensationAndBenefitProtection.expected .established .established .established .undetermined .established).2 = .undetermined := by decide

theorem art69_compensation_and_benefit_protection_provision_article : art69CompensationAndBenefitProtection.provision.article = .ordinary 69 := by decide

theorem art70_cancellation_duty_states :
    art70CancellationDuty.expected .established .established = .established ∧
    art70CancellationDuty.expected .established .negated = .negated ∧
    art70CancellationDuty.expected .established .undetermined = .undetermined := by decide

theorem art70_cancellation_duty_established_iff (oneOfCancellationGrounds : FactStatus) (cancellationProcedureHandled : FactStatus) :
    art70CancellationDuty.expected oneOfCancellationGrounds cancellationProcedureHandled = .established ↔ (oneOfCancellationGrounds = .established ∧ cancellationProcedureHandled = .established) := by
  cases oneOfCancellationGrounds <;> cases cancellationProcedureHandled <;> decide

theorem art70_cancellation_duty_negated_iff (oneOfCancellationGrounds : FactStatus) (cancellationProcedureHandled : FactStatus) :
    art70CancellationDuty.expected oneOfCancellationGrounds cancellationProcedureHandled = .negated ↔ (oneOfCancellationGrounds = .established ∧ cancellationProcedureHandled = .negated) := by
  cases oneOfCancellationGrounds <;> cases cancellationProcedureHandled <;> decide

theorem art70_cancellation_duty_gate_undetermined_witness :
    art70CancellationDuty.expected .undetermined .established = .undetermined := by decide

theorem art70_cancellation_duty_provision_article : art70CancellationDuty.provision.article = .ordinary 70 := by decide

theorem art71_unlawful_setting_correction_states :
    art71UnlawfulSettingCorrection.expected .established .established .established = .established ∧
    art71UnlawfulSettingCorrection.expected .established .negated .negated = .negated ∧
    art71UnlawfulSettingCorrection.expected .established .negated .undetermined = .undetermined ∧
    art71UnlawfulSettingCorrection.expected .established .established .undetermined = .established := by decide

theorem art71_unlawful_setting_correction_established_iff (settingContraryToArticle17 : FactStatus) (orderSettingAuthorityToRectify : FactStatus) (revocationOfUnlawfulSetting : FactStatus) :
    art71UnlawfulSettingCorrection.expected settingContraryToArticle17 orderSettingAuthorityToRectify revocationOfUnlawfulSetting = .established ↔ (settingContraryToArticle17 = .established ∧ (orderSettingAuthorityToRectify = .established ∨ revocationOfUnlawfulSetting = .established)) := by
  cases settingContraryToArticle17 <;> cases orderSettingAuthorityToRectify <;> cases revocationOfUnlawfulSetting <;> decide

theorem art71_unlawful_setting_correction_negated_iff (settingContraryToArticle17 : FactStatus) (orderSettingAuthorityToRectify : FactStatus) (revocationOfUnlawfulSetting : FactStatus) :
    art71UnlawfulSettingCorrection.expected settingContraryToArticle17 orderSettingAuthorityToRectify revocationOfUnlawfulSetting = .negated ↔ (settingContraryToArticle17 = .established ∧ (orderSettingAuthorityToRectify = .negated ∧ revocationOfUnlawfulSetting = .negated)) := by
  cases settingContraryToArticle17 <;> cases orderSettingAuthorityToRectify <;> cases revocationOfUnlawfulSetting <;> decide

theorem art71_unlawful_setting_correction_gate_undetermined_witness :
    art71UnlawfulSettingCorrection.expected .undetermined .established .established = .undetermined := by decide

theorem art71_unlawful_setting_correction_provision_article : art71UnlawfulSettingCorrection.provision.article = .ordinary 71 := by decide

theorem art72_correction_and_discipline_states :
    (art72CorrectionAndDiscipline.expected .established .established .established .established).1 = .established ∧ (art72CorrectionAndDiscipline.expected .established .established .established .established).2 = .established ∧
    (art72CorrectionAndDiscipline.expected .established .established .negated .established).1 = .negated ∧ (art72CorrectionAndDiscipline.expected .established .established .negated .established).2 = .established ∧
    (art72CorrectionAndDiscipline.expected .established .established .undetermined .established).1 = .undetermined ∧ (art72CorrectionAndDiscipline.expected .established .established .undetermined .established).2 = .established ∧
    (art72CorrectionAndDiscipline.expected .established .established .established .undetermined).1 = .established ∧ (art72CorrectionAndDiscipline.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art72_correction_and_discipline_components_distinct :
    (art72CorrectionAndDiscipline.expected .established .established .established .negated).1 = .established ∧ (art72CorrectionAndDiscipline.expected .established .established .established .negated).2 = .negated := by decide

theorem art72_correction_and_discipline_gate_undetermined_witness :
    (art72CorrectionAndDiscipline.expected .undetermined .established .established .established).1 = .undetermined ∧ (art72CorrectionAndDiscipline.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art72CorrectionAndDiscipline.expected .established .undetermined .established .established).1 = .established ∧ (art72CorrectionAndDiscipline.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art72CorrectionAndDiscipline.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art72CorrectionAndDiscipline.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art72_correction_and_discipline_provision_article : art72CorrectionAndDiscipline.provision.article = .ordinary 72 := by decide

theorem art73_staff_bribery_liability_states :
    (art73StaffBriberyLiability.expected .established .established .established .established).1 = .established ∧ (art73StaffBriberyLiability.expected .established .established .established .established).2 = .undetermined ∧
    (art73StaffBriberyLiability.expected .established .established .negated .established).1 = .negated ∧ (art73StaffBriberyLiability.expected .established .established .negated .established).2 = .undetermined ∧
    (art73StaffBriberyLiability.expected .established .established .undetermined .established).1 = .undetermined ∧ (art73StaffBriberyLiability.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art73StaffBriberyLiability.expected .established .established .established .undetermined).1 = .established ∧ (art73StaffBriberyLiability.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art73_staff_bribery_liability_components_distinct :
    (art73StaffBriberyLiability.expected .established .established .established .established).1 = .established ∧ (art73StaffBriberyLiability.expected .established .established .established .established).2 = .undetermined := by decide

theorem art73_staff_bribery_liability_gate_undetermined_witness :
    (art73StaffBriberyLiability.expected .established .undetermined .established .established).1 = .undetermined ∧ (art73StaffBriberyLiability.expected .established .undetermined .established .established).2 = .undetermined ∧
    (art73StaffBriberyLiability.expected .undetermined .established .established .established).1 = .undetermined ∧ (art73StaffBriberyLiability.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art73StaffBriberyLiability.expected .undetermined .undetermined .established .established).1 = .undetermined ∧ (art73StaffBriberyLiability.expected .undetermined .undetermined .established .established).2 = .undetermined := by decide

theorem art73_staff_bribery_liability_provision_article : art73StaffBriberyLiability.provision.article = .ordinary 73 := by decide

theorem art74_unlawful_implementation_liability_states :
    (art74UnlawfulImplementationLiability.expected .established .established .established .established).1 = .established ∧ (art74UnlawfulImplementationLiability.expected .established .established .established .established).2 = .established ∧
    (art74UnlawfulImplementationLiability.expected .established .negated .established .established).1 = .negated ∧ (art74UnlawfulImplementationLiability.expected .established .negated .established .established).2 = .established ∧
    (art74UnlawfulImplementationLiability.expected .established .undetermined .established .established).1 = .undetermined ∧ (art74UnlawfulImplementationLiability.expected .established .undetermined .established .established).2 = .established ∧
    (art74UnlawfulImplementationLiability.expected .established .established .established .undetermined).1 = .established ∧ (art74UnlawfulImplementationLiability.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art74_unlawful_implementation_liability_components_distinct :
    (art74UnlawfulImplementationLiability.expected .established .established .established .negated).1 = .established ∧ (art74UnlawfulImplementationLiability.expected .established .established .established .negated).2 = .negated := by decide

theorem art74_unlawful_implementation_liability_gate_undetermined_witness :
    (art74UnlawfulImplementationLiability.expected .undetermined .established .established .established).1 = .undetermined ∧ (art74UnlawfulImplementationLiability.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art74UnlawfulImplementationLiability.expected .established .established .undetermined .established).1 = .established ∧ (art74UnlawfulImplementationLiability.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art74UnlawfulImplementationLiability.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art74UnlawfulImplementationLiability.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art74_unlawful_implementation_liability_provision_article : art74UnlawfulImplementationLiability.provision.article = .ordinary 74 := by decide

theorem art75_illegal_fee_refund_states :
    (art75IllegalFeeRefund.expected .established .established .established).1 = .established ∧ (art75IllegalFeeRefund.expected .established .established .established).2 = .established ∧
    (art75IllegalFeeRefund.expected .established .negated .established).1 = .negated ∧ (art75IllegalFeeRefund.expected .established .negated .established).2 = .established ∧
    (art75IllegalFeeRefund.expected .established .undetermined .established).1 = .undetermined ∧ (art75IllegalFeeRefund.expected .established .undetermined .established).2 = .established ∧
    (art75IllegalFeeRefund.expected .established .established .undetermined).1 = .established ∧ (art75IllegalFeeRefund.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art75_illegal_fee_refund_components_distinct :
    (art75IllegalFeeRefund.expected .established .established .negated).1 = .established ∧ (art75IllegalFeeRefund.expected .established .established .negated).2 = .negated := by decide

theorem art75_illegal_fee_refund_gate_undetermined_witness :
    (art75IllegalFeeRefund.expected .undetermined .established .established).1 = .undetermined ∧ (art75IllegalFeeRefund.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art75_illegal_fee_refund_provision_article : art75IllegalFeeRefund.provision.article = .ordinary 75 := by decide

theorem art75_fee_misappropriation_recovery_states :
    (art75FeeMisappropriationRecovery.expected .established .established .established .established .established).1 = .established ∧ (art75FeeMisappropriationRecovery.expected .established .established .established .established .established).2 = .established ∧
    (art75FeeMisappropriationRecovery.expected .established .established .negated .established .established).1 = .negated ∧ (art75FeeMisappropriationRecovery.expected .established .established .negated .established .established).2 = .established ∧
    (art75FeeMisappropriationRecovery.expected .established .established .undetermined .established .established).1 = .undetermined ∧ (art75FeeMisappropriationRecovery.expected .established .established .undetermined .established .established).2 = .established ∧
    (art75FeeMisappropriationRecovery.expected .established .established .established .established .undetermined).1 = .established ∧ (art75FeeMisappropriationRecovery.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art75_fee_misappropriation_recovery_components_distinct :
    (art75FeeMisappropriationRecovery.expected .established .established .established .established .negated).1 = .established ∧ (art75FeeMisappropriationRecovery.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art75_fee_misappropriation_recovery_gate_undetermined_witness :
    (art75FeeMisappropriationRecovery.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art75FeeMisappropriationRecovery.expected .undetermined .established .established .established .established).2 = .undetermined ∧
    (art75FeeMisappropriationRecovery.expected .established .established .established .undetermined .established).1 = .established ∧ (art75FeeMisappropriationRecovery.expected .established .established .established .undetermined .established).2 = .undetermined ∧
    (art75FeeMisappropriationRecovery.expected .undetermined .established .established .undetermined .established).1 = .undetermined ∧ (art75FeeMisappropriationRecovery.expected .undetermined .established .established .undetermined .established).2 = .undetermined := by decide

theorem art75_fee_misappropriation_recovery_provision_article : art75FeeMisappropriationRecovery.provision.article = .ordinary 75 := by decide

theorem art76_state_compensation_states :
    art76StateCompensation.expected .established .established .established = .established ∧
    art76StateCompensation.expected .established .established .negated = .negated ∧
    art76StateCompensation.expected .established .established .undetermined = .undetermined := by decide

theorem art76_state_compensation_established_iff (unlawfulImplementationOfLicense : FactStatus) (lawfulRightsDamaged : FactStatus) (compensationUnderStateCompensationLaw : FactStatus) :
    art76StateCompensation.expected unlawfulImplementationOfLicense lawfulRightsDamaged compensationUnderStateCompensationLaw = .established ↔ ((unlawfulImplementationOfLicense = .established ∧ lawfulRightsDamaged = .established) ∧ compensationUnderStateCompensationLaw = .established) := by
  cases unlawfulImplementationOfLicense <;> cases lawfulRightsDamaged <;> cases compensationUnderStateCompensationLaw <;> decide

theorem art76_state_compensation_negated_iff (unlawfulImplementationOfLicense : FactStatus) (lawfulRightsDamaged : FactStatus) (compensationUnderStateCompensationLaw : FactStatus) :
    art76StateCompensation.expected unlawfulImplementationOfLicense lawfulRightsDamaged compensationUnderStateCompensationLaw = .negated ↔ ((unlawfulImplementationOfLicense = .established ∧ lawfulRightsDamaged = .established) ∧ compensationUnderStateCompensationLaw = .negated) := by
  cases unlawfulImplementationOfLicense <;> cases lawfulRightsDamaged <;> cases compensationUnderStateCompensationLaw <;> decide

theorem art76_state_compensation_gate_undetermined_witness :
    art76StateCompensation.expected .established .undetermined .established = .undetermined ∧
    art76StateCompensation.expected .undetermined .established .established = .undetermined ∧
    art76StateCompensation.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art76_state_compensation_provision_article : art76StateCompensation.provision.article = .ordinary 76 := by decide

theorem art77_supervision_failure_liability_states :
    (art77SupervisionFailureLiability.expected .established .established .established .established .established).1 = .established ∧ (art77SupervisionFailureLiability.expected .established .established .established .established .established).2 = .established ∧
    (art77SupervisionFailureLiability.expected .established .established .negated .established .established).1 = .negated ∧ (art77SupervisionFailureLiability.expected .established .established .negated .established .established).2 = .established ∧
    (art77SupervisionFailureLiability.expected .established .established .undetermined .established .established).1 = .undetermined ∧ (art77SupervisionFailureLiability.expected .established .established .undetermined .established .established).2 = .established ∧
    (art77SupervisionFailureLiability.expected .established .established .established .established .undetermined).1 = .established ∧ (art77SupervisionFailureLiability.expected .established .established .established .established .undetermined).2 = .undetermined := by decide

theorem art77_supervision_failure_liability_components_distinct :
    (art77SupervisionFailureLiability.expected .established .established .established .established .negated).1 = .established ∧ (art77SupervisionFailureLiability.expected .established .established .established .established .negated).2 = .negated := by decide

theorem art77_supervision_failure_liability_gate_undetermined_witness :
    (art77SupervisionFailureLiability.expected .established .undetermined .established .established .established).1 = .undetermined ∧ (art77SupervisionFailureLiability.expected .established .undetermined .established .established .established).2 = .undetermined ∧
    (art77SupervisionFailureLiability.expected .undetermined .established .established .established .established).1 = .undetermined ∧ (art77SupervisionFailureLiability.expected .undetermined .established .established .established .established).2 = .undetermined ∧
    (art77SupervisionFailureLiability.expected .undetermined .undetermined .established .established .established).1 = .undetermined ∧ (art77SupervisionFailureLiability.expected .undetermined .undetermined .established .established .established).2 = .undetermined ∧
    (art77SupervisionFailureLiability.expected .established .established .established .undetermined .established).1 = .established ∧ (art77SupervisionFailureLiability.expected .established .established .established .undetermined .established).2 = .undetermined ∧
    (art77SupervisionFailureLiability.expected .undetermined .undetermined .established .undetermined .established).1 = .undetermined ∧ (art77SupervisionFailureLiability.expected .undetermined .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art77_supervision_failure_liability_provision_article : art77SupervisionFailureLiability.provision.article = .ordinary 77 := by decide

theorem art78_false_application_bar_states :
    (art78FalseApplicationBar.expected .established .established .established .established).1 = .established ∧ (art78FalseApplicationBar.expected .established .established .established .established).2 = .established ∧
    (art78FalseApplicationBar.expected .established .negated .established .established).1 = .negated ∧ (art78FalseApplicationBar.expected .established .negated .established .established).2 = .established ∧
    (art78FalseApplicationBar.expected .established .undetermined .established .established).1 = .undetermined ∧ (art78FalseApplicationBar.expected .established .undetermined .established .established).2 = .established ∧
    (art78FalseApplicationBar.expected .established .established .established .undetermined).1 = .established ∧ (art78FalseApplicationBar.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art78_false_application_bar_components_distinct :
    (art78FalseApplicationBar.expected .established .established .established .negated).1 = .established ∧ (art78FalseApplicationBar.expected .established .established .established .negated).2 = .negated := by decide

theorem art78_false_application_bar_gate_undetermined_witness :
    (art78FalseApplicationBar.expected .undetermined .established .established .established).1 = .undetermined ∧ (art78FalseApplicationBar.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art78FalseApplicationBar.expected .established .established .undetermined .established).1 = .established ∧ (art78FalseApplicationBar.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art78FalseApplicationBar.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art78FalseApplicationBar.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art78_false_application_bar_provision_article : art78FalseApplicationBar.provision.article = .ordinary 78 := by decide

theorem art79_fraudulent_license_sanctions_states :
    (art79FraudulentLicenseSanctions.expected .established .established .established .established .established .established).1 = .established ∧ (art79FraudulentLicenseSanctions.expected .established .established .established .established .established .established).2 = .established ∧
    (art79FraudulentLicenseSanctions.expected .established .negated .established .established .established .established).1 = .negated ∧ (art79FraudulentLicenseSanctions.expected .established .negated .established .established .established .established).2 = .established ∧
    (art79FraudulentLicenseSanctions.expected .established .undetermined .established .established .established .established).1 = .undetermined ∧ (art79FraudulentLicenseSanctions.expected .established .undetermined .established .established .established .established).2 = .established ∧
    (art79FraudulentLicenseSanctions.expected .established .established .established .established .established .undetermined).1 = .established ∧ (art79FraudulentLicenseSanctions.expected .established .established .established .established .established .undetermined).2 = .established := by decide

theorem art79_fraudulent_license_sanctions_components_distinct :
    (art79FraudulentLicenseSanctions.expected .established .established .established .negated .established .negated).1 = .established ∧ (art79FraudulentLicenseSanctions.expected .established .established .established .negated .established .negated).2 = .negated := by decide

theorem art79_fraudulent_license_sanctions_gate_undetermined_witness :
    (art79FraudulentLicenseSanctions.expected .undetermined .established .established .established .established .established).1 = .undetermined ∧ (art79FraudulentLicenseSanctions.expected .undetermined .established .established .established .established .established).2 = .undetermined ∧
    (art79FraudulentLicenseSanctions.expected .established .established .undetermined .established .established .established).1 = .established ∧ (art79FraudulentLicenseSanctions.expected .established .established .undetermined .established .established .established).2 = .undetermined ∧
    (art79FraudulentLicenseSanctions.expected .undetermined .established .undetermined .established .established .established).1 = .undetermined ∧ (art79FraudulentLicenseSanctions.expected .undetermined .established .undetermined .established .established .established).2 = .undetermined ∧
    (art79FraudulentLicenseSanctions.expected .established .established .established .established .undetermined .established).1 = .established ∧ (art79FraudulentLicenseSanctions.expected .established .established .established .established .undetermined .established).2 = .established := by decide

theorem art79_fraudulent_license_sanctions_provision_article : art79FraudulentLicenseSanctions.provision.article = .ordinary 79 := by decide

theorem art80_licensee_violation_sanctions_states :
    (art80LicenseeViolationSanctions.expected .established .established .established .established).1 = .established ∧ (art80LicenseeViolationSanctions.expected .established .established .established .established).2 = .established ∧
    (art80LicenseeViolationSanctions.expected .established .negated .established .established).1 = .negated ∧ (art80LicenseeViolationSanctions.expected .established .negated .established .established).2 = .established ∧
    (art80LicenseeViolationSanctions.expected .established .undetermined .established .established).1 = .undetermined ∧ (art80LicenseeViolationSanctions.expected .established .undetermined .established .established).2 = .established ∧
    (art80LicenseeViolationSanctions.expected .established .established .established .undetermined).1 = .established ∧ (art80LicenseeViolationSanctions.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art80_licensee_violation_sanctions_components_distinct :
    (art80LicenseeViolationSanctions.expected .established .established .established .negated).1 = .established ∧ (art80LicenseeViolationSanctions.expected .established .established .established .negated).2 = .negated := by decide

theorem art80_licensee_violation_sanctions_gate_undetermined_witness :
    (art80LicenseeViolationSanctions.expected .undetermined .established .established .established).1 = .undetermined ∧ (art80LicenseeViolationSanctions.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art80LicenseeViolationSanctions.expected .established .established .undetermined .established).1 = .established ∧ (art80LicenseeViolationSanctions.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art80LicenseeViolationSanctions.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art80LicenseeViolationSanctions.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art80_licensee_violation_sanctions_provision_article : art80LicenseeViolationSanctions.provision.article = .ordinary 80 := by decide

theorem art81_unlicensed_activity_sanctions_states :
    (art81UnlicensedActivitySanctions.expected .established .established .established .established).1 = .established ∧ (art81UnlicensedActivitySanctions.expected .established .established .established .established).2 = .established ∧
    (art81UnlicensedActivitySanctions.expected .established .negated .established .established).1 = .negated ∧ (art81UnlicensedActivitySanctions.expected .established .negated .established .established).2 = .established ∧
    (art81UnlicensedActivitySanctions.expected .established .undetermined .established .established).1 = .undetermined ∧ (art81UnlicensedActivitySanctions.expected .established .undetermined .established .established).2 = .established ∧
    (art81UnlicensedActivitySanctions.expected .established .established .established .undetermined).1 = .established ∧ (art81UnlicensedActivitySanctions.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art81_unlicensed_activity_sanctions_components_distinct :
    (art81UnlicensedActivitySanctions.expected .established .established .established .negated).1 = .established ∧ (art81UnlicensedActivitySanctions.expected .established .established .established .negated).2 = .negated := by decide

theorem art81_unlicensed_activity_sanctions_gate_undetermined_witness :
    (art81UnlicensedActivitySanctions.expected .undetermined .established .established .established).1 = .undetermined ∧ (art81UnlicensedActivitySanctions.expected .undetermined .established .established .established).2 = .undetermined ∧
    (art81UnlicensedActivitySanctions.expected .established .established .undetermined .established).1 = .established ∧ (art81UnlicensedActivitySanctions.expected .established .established .undetermined .established).2 = .undetermined ∧
    (art81UnlicensedActivitySanctions.expected .undetermined .established .undetermined .established).1 = .undetermined ∧ (art81UnlicensedActivitySanctions.expected .undetermined .established .undetermined .established).2 = .undetermined := by decide

theorem art81_unlicensed_activity_sanctions_provision_article : art81UnlicensedActivitySanctions.provision.article = .ordinary 81 := by decide

end CnLaw.Semantics.Administrative.Licensing.SupervisionAndLiability
