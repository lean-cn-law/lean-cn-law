import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国注册会计师法》第7—22条 · 考试和注册、业务范围和规则
1993-10-31 第八届全国人民代表大会常务委员会第四次会议通过，1994-01-01 施行；
2014-08-31 第十二届全国人民代表大会常务委员会第十次会议修正（本版 edition 与 effective 均为 2014-08-31），
共7章46条。官方法条全文与仓库固定镜像 CnLawNational.N.Economic.S017（i_8—i_31 对应 s_7—s_22）
及 corpus/national/cn_05_017/articles 逐条双向核对；本次为 2014 年修正后现行文本，
与 2027-01-01 起施行的 2026 年修正版条号体系严格分开，无新旧条号位移混淆。

本模块落入既有权威目录 CnLaw/Semantics/Economic/MarketDuties，覆盖第二章考试和注册第7—13条
（全国统一考试制度与职权分工、考试资格与部分科目免考、注册申请与准予注册、不予注册情形、
备案与通知撤销、书面通知与复议、发证、撤销注册与复议及重新申请），以及第三章业务范围和规则
第14—22条（法定审计业务与报告证明效力、会计咨询服务、事务所统一受理与民事责任、查阅权限、
回避与委托人要求回避权、保密义务、拒绝出具报告、工作程序与出具报告禁止行为、应当知道的转致、
注册会计师七类禁止行为）。

所有未核实事实用 CnLaw.Kernel.Organization 的 FactStatus 三值表示，
合取由 negated 主导、析取由 established 主导（强克莱尼）；「可以」裁量授权与
「应当」羁束义务分列，禁止规范作恒等映射不以 .not 倒置，授权、批准、认定与「除……外」
作必要条失败关闭，开放列举与兜底由外部事实核定，范围外保持未定。
第9条二年审计业务工作、第10条五年与二年期间、第11条与第13条十五日、第13条满一年、
第22条第（一）项期限均由外部核定，本模块不硬编码天数、金额或技术清单；
第1—6条立法目的与政策宣示、第四章第23—32条会计师事务所、第五章第33—38条注册会计师协会、
第六章第39—45条法律责任与第46条附则不在本专题范围。
-/

namespace CnLaw.Semantics.Economic.MarketDuties.CpaRegistrationAndPractice
open CnLaw CnLaw.Organization

/-- 国家实行注册会计师全国统一考试制度；全国统一考试办法由国务院财政部门制定，由中国注册会计师协会组织实施。 -/
@[legal_model] def art7ExamAuthorityDivision : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 7) "1"
       "国家实行注册会计师全国统一考试制度。注册会计师全国统一考试办法，由国务院财政部门制定，由中国注册会计师协会组织实施。"
     methods := [.literal, .systematic]
     conclusion := "国家实行注册会计师全国统一考试制度；全国统一考试办法由国务院财政部门制定，由中国注册会计师协会组织实施。"
     scopeNote := "两分量逐分量锁死：考试办法制定权与考试组织实施权按主体相对性分列，不合并为单一全局谓词；制度设立本身属制度性宣示，本模型仅锁定两项职权分工，考试办法内容与组织细则由外部核定。"
     externalFacts := ["是否属注册会计师全国统一考试制度范围", "考试办法是否由国务院财政部门制定", "考试是否由中国注册会计师协会组织实施"] },
   fun examSystemScope rulesFormulatedByFinance examOrganizedByAssociation => (if examSystemScope = .established then rulesFormulatedByFinance else .undetermined, if examSystemScope = .established then examOrganizedByAssociation else .undetermined)⟩

/-- 具有高等专科以上学校毕业的学历、或者具有会计或者相关专业中级以上技术职称的中国公民，可以申请参加注册会计师全国统一考试。 -/
@[legal_model] def art8ExamEligibility : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 8) "1"
       "具有高等专科以上学校毕业的学历、或者具有会计或者相关专业中级以上技术职称的中国公民，可以申请参加注册会计师全国统一考试；"
     methods := [.literal, .systematic]
     conclusion := "具有高等专科以上学校毕业的学历、或者具有会计或者相关专业中级以上技术职称的中国公民，可以申请参加注册会计师全国统一考试。"
     scopeNote := "「或者」为两类资格择一析取、established 主导；中国公民与两类资格之一为合取必要条失败关闭；「可以申请参加」为裁量授权（权利性）恒等映射，不推导为必须参加考试的义务；学历与职称的具体档次由外部核定。"
     externalFacts := ["是否为中国公民", "是否具有高等专科以上学校毕业的学历", "是否具有会计或者相关专业中级以上技术职称", "是否申请参加注册会计师全国统一考试"] },
   fun chineseCitizen academicQualification intermediateTitle maySitExam => if (chineseCitizen).and ((academicQualification).or (intermediateTitle)) = .established then maySitExam else .undetermined⟩

/-- 具有会计或者相关专业高级技术职称的人员，可以免予部分科目的考试。 -/
@[legal_model] def art8SubjectExemption : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 8) "1"
       "具有会计或者相关专业高级技术职称的人员，可以免予部分科目的考试。"
     methods := [.literal, .systematic]
     conclusion := "具有会计或者相关专业高级技术职称的人员，可以免予部分科目的考试。"
     scopeNote := "「可以免予部分科目的考试」为裁量授权恒等映射，以具有高级技术职称为必要条失败关闭；免予哪些科目由外部核定，不臆断科目清单，也不推导为必须免考的义务。"
     externalFacts := ["是否具有会计或者相关专业高级技术职称", "是否免予部分科目的考试"] },
   fun seniorTitle mayExemptPartSubjects => if seniorTitle = .established then mayExemptPartSubjects else .undetermined⟩

/-- 参加注册会计师全国统一考试成绩合格，并从事审计业务工作二年以上的，可以向省、自治区、直辖市注册会计师协会申请注册。 -/
@[legal_model] def art9RegistrationApplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 9) "1"
       "参加注册会计师全国统一考试成绩合格，并从事审计业务工作二年以上的，可以向省、自治区、直辖市注册会计师协会申请注册。"
     methods := [.literal, .systematic]
     conclusion := "参加注册会计师全国统一考试成绩合格，并从事审计业务工作二年以上的，可以向省、自治区、直辖市注册会计师协会申请注册。"
     scopeNote := "成绩合格与从事审计业务工作二年以上为两项合取必要条失败关闭；「可以向……申请注册」为裁量授权恒等映射；二年期间起算与审计业务工作认定由外部核定，不硬编码天数；受理协会级别由外部核定。"
     externalFacts := ["是否参加注册会计师全国统一考试成绩合格", "是否从事审计业务工作二年以上", "是否向省、自治区、直辖市注册会计师协会申请注册"] },
   fun examPassed twoYearsAuditWork mayApplyRegistration => if (examPassed).and (twoYearsAuditWork) = .established then mayApplyRegistration else .undetermined⟩

/-- 除有本法第十条所列情形外，受理申请的注册会计师协会应当准予注册。 -/
@[legal_model] def art9DutyToRegister : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 9) "2"
       "除有本法第十条所列情形外，受理申请的注册会计师协会应当准予注册。"
     methods := [.literal, .systematic]
     conclusion := "除有本法第十条所列情形外，受理申请的注册会计师协会应当准予注册。"
     scopeNote := "「除……外」但书以「有第十条所列情形」这一事实的否定为必要条：该事实未定时整体保持未定，不越级准予注册；受理申请与但书合取失败关闭；「应当准予注册」为羁束义务，与第9条第1款申请注册的裁量授权分列不互推。"
     externalFacts := ["受理申请的注册会计师协会是否已受理申请", "是否有本法第十条所列情形", "受理申请的注册会计师协会是否准予注册"] },
   fun applicationAccepted article10Grounds shallRegister => if (applicationAccepted).and ((article10Grounds).not) = .established then shallRegister else .undetermined⟩

/-- 有下列情形之一的，受理申请的注册会计师协会不予注册；第（五）项为国务院财政部门规定的其他不予注册的情形。 -/
@[legal_model] def art10NonRegistrationGrounds : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 10) "1"
       "有下列情形之一的，受理申请的注册会计师协会不予注册："
     methods := [.literal, .systematic]
     conclusion := "有下列情形之一的，受理申请的注册会计师协会不予注册；第（五）项为国务院财政部门规定的其他不予注册的情形。"
     scopeNote := "五类情形为「有下列情形之一」择一析取、established 主导，不收窄为封闭必选合取；第（五）项「国务院财政部门规定的其他不予注册的情形」为开放兜底由外部核定，不臆断穷尽；各情形所含五年、二年期间与刑罚执行完毕之日起算由外部核定，不硬编码天数；受理申请为外层必要条失败关闭。"
     externalFacts := ["是否已受理注册申请", "是否不具有完全民事行为能力", "是否因受刑事处罚且自刑罚执行完毕之日起至申请注册之日止不满五年", "是否因严重错误受行政处罚、撤职以上处分且自处罚、处分决定之日起至申请注册之日止不满二年", "是否受吊销注册会计师证书的处罚且自处罚决定之日起至申请注册之日止不满五年", "是否属国务院财政部门规定的其他不予注册的情形", "受理申请的注册会计师协会是否不予注册"] },
   fun applicationAccepted incapacity criminalWithinFiveYears seriousErrorWithinTwoYears certificateRevokedWithinFiveYears otherGroundsByFinance nonRegistration => if applicationAccepted = .established then if ((((incapacity).or (criminalWithinFiveYears)).or (seriousErrorWithinTwoYears)).or (certificateRevokedWithinFiveYears)).or (otherGroundsByFinance) = .established then nonRegistration else .undetermined else .undetermined⟩

/-- 注册会计师协会应当将准予注册的人员名单报国务院财政部门备案；国务院财政部门发现注册会计师协会的注册不符合本法规定的，应当通知有关的注册会计师协会撤销注册。 -/
@[legal_model] def art11FilingAndRevocation : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 11) "1"
       "国务院财政部门发现注册会计师协会的注册不符合本法规定的，应当通知有关的注册会计师协会撤销注册。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师协会应当将准予注册的人员名单报国务院财政部门备案；国务院财政部门发现注册会计师协会的注册不符合本法规定的，应当通知有关的注册会计师协会撤销注册。"
     scopeNote := "两分量逐分量锁死：协会备案羁束义务与财政部门发现不符合本法规定后的通知撤销羁束义务按主体相对性分列，不互推、不合并为单一谓词；「发现……不符合本法规定」为第二分量的必要条失败关闭，范围外与事实未定保持未定。"
     externalFacts := ["是否属注册会计师协会准予注册后的备案事项", "是否将准予注册的人员名单报国务院财政部门备案", "国务院财政部门是否发现注册会计师协会的注册不符合本法规定", "是否通知有关的注册会计师协会撤销注册"] },
   fun associationScope filingOfRegisteredList financeFindingNonCompliance notifyRevocation => (if associationScope = .established then filingOfRegisteredList else .undetermined, if financeFindingNonCompliance = .established then notifyRevocation else .undetermined)⟩

/-- 注册会计师协会依照本法第十条的规定不予注册的，应当自决定之日起十五日内书面通知申请人。 -/
@[legal_model] def art11WrittenNoticeDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 11) "2"
       "注册会计师协会依照本法第十条的规定不予注册的，应当自决定之日起十五日内书面通知申请人。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师协会依照本法第十条的规定不予注册的，应当自决定之日起十五日内书面通知申请人。"
     scopeNote := "依第10条不予注册为必要条失败关闭；「应当……书面通知」为羁束义务；十五日期间与「自决定之日起」起算锚点由外部核定，不硬编码天数近似，也不与第11条第2款后段复议权利互推。"
     externalFacts := ["注册会计师协会是否依照本法第十条的规定不予注册", "是否自决定之日起十五日内书面通知申请人"] },
   fun nonRegistrationDecision writtenNoticeWithinFifteenDays => if nonRegistrationDecision = .established then writtenNoticeWithinFifteenDays else .undetermined⟩

/-- 申请人有异议的，可以自收到通知之日起十五日内向国务院财政部门或者省、自治区、直辖市人民政府财政部门申请复议。 -/
@[legal_model] def art11ReconsiderationRight : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 11) "2"
       "申请人有异议的，可以自收到通知之日起十五日内向国务院财政部门或者省、自治区、直辖市人民政府财政部门申请复议。"
     methods := [.literal, .systematic]
     conclusion := "申请人有异议的，可以自收到通知之日起十五日内向国务院财政部门或者省、自治区、直辖市人民政府财政部门申请复议。"
     scopeNote := "「可以……申请复议」为权利性裁量授权恒等映射，不推导为必须申请复议的义务；「有异议」与收到通知为合取必要条；十五日期间起算、受理财政部门层级由外部核定，不硬编码天数。"
     externalFacts := ["申请人是否有异议", "申请人是否收到不予注册的通知", "是否向国务院财政部门或者省、自治区、直辖市人民政府财政部门申请复议"] },
   fun applicantObjection noticeReceived mayApplyReconsideration => if (applicantObjection).and (noticeReceived) = .established then mayApplyReconsideration else .undetermined⟩

/-- 准予注册的申请人，由注册会计师协会发给国务院财政部门统一制定的注册会计师证书。 -/
@[legal_model] def art12CertificateIssuance : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 12) "1"
       "准予注册的申请人，由注册会计师协会发给国务院财政部门统一制定的注册会计师证书。"
     methods := [.literal, .systematic]
     conclusion := "准予注册的申请人，由注册会计师协会发给国务院财政部门统一制定的注册会计师证书。"
     scopeNote := "准予注册为必要条失败关闭；发证为程序性羁束义务恒等映射；证书由国务院财政部门统一制定属格式要求由外部核定，不与第13条撤销注册收回证书互推。"
     externalFacts := ["申请人是否准予注册", "注册会计师协会是否发给国务院财政部门统一制定的注册会计师证书"] },
   fun registrationGranted certificateIssued => if registrationGranted = .established then certificateIssued else .undetermined⟩

/-- 已取得注册会计师证书的人员，除本法第十一条第一款规定的情形外，注册后有下列情形之一的，由准予注册的注册会计师协会撤销注册，收回注册会计师证书。 -/
@[legal_model] def art13RevocationGrounds : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 13) "1"
       "已取得注册会计师证书的人员，除本法第十一条第一款规定的情形外，注册后有下列情形之一的，由准予注册的注册会计师协会撤销注册，收回注册会计师证书："
     methods := [.literal, .systematic]
     conclusion := "已取得注册会计师证书的人员，除本法第十一条第一款规定的情形外，注册后有下列情形之一的，由准予注册的注册会计师协会撤销注册，收回注册会计师证书。"
     scopeNote := "已取得证书、注册后有法定情形之一、且不属于第11条第1款规定情形，三项合取失败关闭；四类情形（完全丧失民事行为能力、受刑事处罚、严重错误受行政处罚撤职以上处分、自行停止执行注册会计师业务满一年）为择一析取由外部核定，「除……外」但书以其否定为必要条；「满一年」期间由外部核定不硬编码天数；撤销主体为原准予注册的协会由外部核定。"
     externalFacts := ["是否为已取得注册会计师证书的人员", "注册后是否有第13条第1款所列四类情形之一", "是否属本法第十一条第一款规定的情形", "准予注册的注册会计师协会是否撤销注册并收回注册会计师证书"] },
   fun certificateHolder oneOfFourRevocationGrounds article11Para1Exception revocationAndRecall => if ((certificateHolder).and (oneOfFourRevocationGrounds)).and ((article11Para1Exception).not) = .established then revocationAndRecall else .undetermined⟩

/-- 被撤销注册的当事人有异议的，可以自接到撤销注册、收回注册会计师证书的通知之日起十五日内向国务院财政部门或者省、自治区、直辖市人民政府财政部门申请复议。 -/
@[legal_model] def art13ReconsiderationRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 13) "2"
       "被撤销注册的当事人有异议的，可以自接到撤销注册、收回注册会计师证书的通知之日起十五日内向国务院财政部门或者省、自治区、直辖市人民政府财政部门申请复议。"
     methods := [.literal, .systematic]
     conclusion := "被撤销注册的当事人有异议的，可以自接到撤销注册、收回注册会计师证书的通知之日起十五日内向国务院财政部门或者省、自治区、直辖市人民政府财政部门申请复议。"
     scopeNote := "「有异议」为必要条失败关闭；「可以……申请复议」为权利性裁量授权恒等映射，不推导为义务；十五日期间起算与受理财政部门层级由外部核定，不硬编码天数；与第13条第3款重新申请注册分列。"
     externalFacts := ["被撤销注册的当事人是否有异议", "是否向国务院财政部门或者省、自治区、直辖市人民政府财政部门申请复议"] },
   fun revokedPartyObjection mayApplyReconsideration => if revokedPartyObjection = .established then mayApplyReconsideration else .undetermined⟩

/-- 依照第一款规定被撤销注册的人员可以重新申请注册，但必须符合本法第九条、第十条的规定。 -/
@[legal_model] def art13Reapplication : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 13) "3"
       "依照第一款规定被撤销注册的人员可以重新申请注册，但必须符合本法第九条、第十条的规定。"
     methods := [.literal, .systematic]
     conclusion := "依照第一款规定被撤销注册的人员可以重新申请注册，但必须符合本法第九条、第十条的规定。"
     scopeNote := "「可以重新申请注册」为裁量授权恒等映射；「依第一款被撤销」与「必须符合第9条、第10条」两项条件合取失败关闭，任一未定不越级；第9、10条具体要件由外部核定，本模型不重复编码其内容。"
     externalFacts := ["是否属依照第13条第一款规定被撤销注册的人员", "是否符合本法第九条规定", "是否符合本法第十条规定", "是否重新申请注册"] },
   fun revokedUnderParagraph1 meetsArticle9 meetsArticle10 mayReapplyRegistration => if (revokedUnderParagraph1).and ((meetsArticle9).and (meetsArticle10)) = .established then mayReapplyRegistration else .undetermined⟩

/-- 注册会计师承办下列审计业务；第（四）项为法律、行政法规规定的其他审计业务。 -/
@[legal_model] def art14AuditBusinessScope : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 14) "1"
       "注册会计师承办下列审计业务："
     methods := [.literal, .systematic]
     conclusion := "注册会计师承办下列审计业务；第（四）项为法律、行政法规规定的其他审计业务。"
     scopeNote := "四类审计业务为法定列举，第（四）项「法律、行政法规规定的其他审计业务」为开放兜底由外部核定，不臆断穷尽、不收窄为封闭清单；「承办」为业务范围授权恒等映射，不推导为必须承办的义务。"
     externalFacts := ["是否属注册会计师承办业务", "是否承办审查企业会计报表出具审计报告、验证企业资本出具验资报告、办理企业合并分立清算事宜中的审计业务出具有关报告，或者法律、行政法规规定的其他审计业务"] },
   fun cpaScope oneOfFourAuditBusinesses => if cpaScope = .established then oneOfFourAuditBusinesses else .undetermined⟩

/-- 注册会计师依法执行审计业务出具的报告，具有证明效力。 -/
@[legal_model] def art14ReportProbativeEffect : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 14) "2"
       "注册会计师依法执行审计业务出具的报告，具有证明效力。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师依法执行审计业务出具的报告，具有证明效力。"
     scopeNote := "「依法执行审计业务出具」为两项合取必要条失败关闭，范围外与未依法执行保持未定；「具有证明效力」为效力性恒等映射，不推导报告内容真实性或对其他机关的拘束力，也不与第21条出具报告禁止行为互推。"
     externalFacts := ["是否属注册会计师执行审计业务出具的报告", "是否依法执行审计业务", "该报告是否具有证明效力"] },
   fun auditBusiness lawfulExecution reportProbativeEffect => if (auditBusiness).and (lawfulExecution) = .established then reportProbativeEffect else .undetermined⟩

/-- 注册会计师可以承办会计咨询、会计服务业务。 -/
@[legal_model] def art15ConsultingServices : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 15) "1"
       "注册会计师可以承办会计咨询、会计服务业务。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师可以承办会计咨询、会计服务业务。"
     scopeNote := "「可以承办」为裁量授权恒等映射，不推导为必须承办的义务，也不与第14条法定审计业务范围合并；会计咨询与会计服务的具体项目由外部核定。"
     externalFacts := ["是否属注册会计师业务范围", "是否承办会计咨询、会计服务业务"] },
   fun cpaScope mayUndertakeConsulting => if cpaScope = .established then mayUndertakeConsulting else .undetermined⟩

/-- 注册会计师承办业务，由其所在的会计师事务所统一受理并与委托人签订委托合同。 -/
@[legal_model] def art16UnifiedAcceptance : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 16) "1"
       "注册会计师承办业务，由其所在的会计师事务所统一受理并与委托人签订委托合同。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师承办业务，由其所在的会计师事务所统一受理并与委托人签订委托合同。"
     scopeNote := "「由其所在的会计师事务所统一受理」与「与委托人签订委托合同」为两项羁束义务合取失败关闭，negated 主导；承办业务为必要条；事务所与委托人的主体相对性由外部核定，不与第16条第2款民事责任互推。"
     externalFacts := ["注册会计师是否承办业务", "是否由其所在的会计师事务所统一受理", "是否与委托人签订委托合同"] },
   fun cpaUndertaking firmUnifiedAcceptance contractWithClient => if cpaUndertaking = .established then (firmUnifiedAcceptance).and (contractWithClient) else .undetermined⟩

/-- 会计师事务所对本所注册会计师依照前款规定承办的业务，承担民事责任。 -/
@[legal_model] def art16FirmCivilLiability : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 16) "2"
       "会计师事务所对本所注册会计师依照前款规定承办的业务，承担民事责任。"
     methods := [.literal, .systematic]
     conclusion := "会计师事务所对本所注册会计师依照前款规定承办的业务，承担民事责任。"
     scopeNote := "事务所主体与「本所注册会计师依前款规定承办的业务」为两项合取必要条失败关闭；民事责任承担为恒等映射，责任范围、归责与数额由外部核定，不臆断；与注册会计师个人责任按主体相对性分列不互推。"
     externalFacts := ["是否属本会计师事务所", "是否属本所注册会计师依照第16条第一款规定承办的业务", "会计师事务所是否承担民事责任"] },
   fun firmScope businessUnderParagraph1 civilLiability => if (firmScope).and (businessUnderParagraph1) = .established then civilLiability else .undetermined⟩

/-- 注册会计师执行业务，可以根据需要查阅委托人的有关会计资料和文件，查看委托人的业务现场和设施，要求委托人提供其他必要的协助。 -/
@[legal_model] def art17AccessPermission : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 17) "1"
       "注册会计师执行业务，可以根据需要查阅委托人的有关会计资料和文件，查看委托人的业务现场和设施，要求委托人提供其他必要的协助。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师执行业务，可以根据需要查阅委托人的有关会计资料和文件，查看委托人的业务现场和设施，要求委托人提供其他必要的协助。"
     scopeNote := "「执行业务」与「根据需要」为两项合取必要条失败关闭；「可以查阅、查看、要求协助」为裁量授权恒等映射，不推导为委托人的对应强制义务；三项权限为开放列举由外部核定，不臆断穷尽。"
     externalFacts := ["注册会计师是否执行业务", "是否根据需要", "是否查阅委托人的有关会计资料和文件、查看委托人的业务现场和设施，或者要求委托人提供其他必要的协助"] },
   fun executingBusiness asNeeded mayAccessAssistance => if (executingBusiness).and (asNeeded) = .established then mayAccessAssistance else .undetermined⟩

/-- 注册会计师与委托人有利害关系的，应当回避；委托人有权要求其回避。 -/
@[legal_model] def art18RecusalAndClientRight : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 18) "1"
       "注册会计师与委托人有利害关系的，应当回避；"
     methods := [.literal, .systematic]
     conclusion := "注册会计师与委托人有利害关系的，应当回避；委托人有权要求其回避。"
     scopeNote := "两分量逐分量锁死：注册会计师「应当回避」羁束义务与委托人「有权要求其回避」权利性规范按主体相对性分列，不互推、不把权利推导为义务；「与委托人有利害关系」为共同必要条失败关闭，利害关系认定由外部核定。"
     externalFacts := ["注册会计师与委托人是否有利害关系", "注册会计师是否回避", "委托人是否要求其回避"] },
   fun interestWithClient shallRecuse clientRecusalRight => (if interestWithClient = .established then shallRecuse else .undetermined, if interestWithClient = .established then clientRecusalRight else .undetermined)⟩

/-- 注册会计师对在执行业务中知悉的商业秘密，负有保密义务。 -/
@[legal_model] def art19Confidentiality : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 19) "1"
       "注册会计师对在执行业务中知悉的商业秘密，负有保密义务。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师对在执行业务中知悉的商业秘密，负有保密义务。"
     scopeNote := "「在执行业务中」与「知悉商业秘密」为两项合取必要条失败关闭；「负有保密义务」为羁束义务恒等映射；商业秘密范围与保密例外由外部核定，不臆断穷尽。"
     externalFacts := ["是否属注册会计师执行业务过程", "是否在执行业务中知悉商业秘密", "注册会计师是否对该商业秘密履行保密义务"] },
   fun inCourseOfBusiness tradeSecretKnown confidentialityDuty => if (inCourseOfBusiness).and (tradeSecretKnown) = .established then confidentialityDuty else .undetermined⟩

/-- 注册会计师执行审计业务，遇有下列情形之一的，应当拒绝出具有关报告。 -/
@[legal_model] def art20RefusalToIssueReport : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 20) "1"
       "注册会计师执行审计业务，遇有下列情形之一的，应当拒绝出具有关报告："
     methods := [.literal, .systematic]
     conclusion := "注册会计师执行审计业务，遇有下列情形之一的，应当拒绝出具有关报告。"
     scopeNote := "「执行审计业务」与三类情形择一析取为合取必要条失败关闭，析取 established 主导、不收窄为封闭必选合取；三类情形为委托人示意作不实或不当证明、故意不提供有关会计资料和文件、因其他不合理要求致报告不能对财务会计的重要事项作出正确表述，由外部核定；「应当拒绝出具有关报告」为羁束义务恒等映射。"
     externalFacts := ["注册会计师是否执行审计业务", "委托人是否示意其作不实或者不当证明", "委托人是否故意不提供有关会计资料和文件", "是否因委托人有其他不合理要求致使注册会计师出具的报告不能对财务会计的重要事项作出正确表述", "注册会计师是否拒绝出具有关报告"] },
   fun auditEngagement clientInstructsFalseProof clientWithholdsMaterials otherUnreasonableRequest shallRefuseReport => if (auditEngagement).and (((clientInstructsFalseProof).or (clientWithholdsMaterials)).or (otherUnreasonableRequest)) = .established then shallRefuseReport else .undetermined⟩

/-- 注册会计师执行审计业务，必须按照执业准则、规则确定的工作程序出具报告。 -/
@[legal_model] def art21WorkingProcedure : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 21) "1"
       "注册会计师执行审计业务，必须按照执业准则、规则确定的工作程序出具报告。"
     methods := [.literal, .systematic]
     conclusion := "注册会计师执行审计业务，必须按照执业准则、规则确定的工作程序出具报告。"
     scopeNote := "「执行审计业务」为必要条失败关闭；「必须按照执业准则、规则确定的工作程序出具报告」为羁束义务恒等映射；执业准则、规则及其工作程序的具体内容由外部核定，不臆造程序清单。"
     externalFacts := ["注册会计师是否执行审计业务", "是否按照执业准则、规则确定的工作程序出具报告"] },
   fun auditEngagement workProcedureCompliance => if auditEngagement = .established then workProcedureCompliance else .undetermined⟩

/-- 注册会计师执行审计业务出具报告时，不得有下列行为。 -/
@[legal_model] def art21ProhibitedReportActs : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 21) "2"
       "注册会计师执行审计业务出具报告时，不得有下列行为："
     methods := [.literal, .systematic]
     conclusion := "注册会计师执行审计业务出具报告时，不得有下列行为。"
     scopeNote := "「不得有下列行为」为禁止规范恒等映射，以被禁止事实成立为触发取 established，不以 .not 倒置造成「无禁止事实反而禁止成立」；四类禁止行为（明知抵触而不予指明、明知直接损害利益而隐瞒或作不实报告、明知导致重大误解而不予指明、明知重要事项有其他不实内容而不予指明）为择一析取由外部核定，不臆断穷尽；出具报告时点为必要条。"
     externalFacts := ["注册会计师是否执行审计业务出具报告时", "是否有第21条第2款所列四类行为之一", "第21条第2款禁止规范是否因所列行为成立而触发"] },
   fun issuingAuditReport oneOfFourProhibitedActs prohibitedActEstablished => if (issuingAuditReport).and (oneOfFourProhibitedActs) = .established then prohibitedActEstablished else .undetermined⟩

/-- 对委托人有前款所列行为，注册会计师按照执业准则、规则应当知道的，适用前款规定。 -/
@[legal_model] def art21ShouldKnowExtension : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 21) "3"
       "对委托人有前款所列行为，注册会计师按照执业准则、规则应当知道的，适用前款规定。"
     methods := [.literal, .systematic]
     conclusion := "对委托人有前款所列行为，注册会计师按照执业准则、规则应当知道的，适用前款规定。"
     scopeNote := "「委托人有前款所列行为」与「注册会计师按照执业准则、规则应当知道」为两项合取必要条失败关闭；「适用前款规定」为转致链接恒等映射，不另造实体责任；「前款所列行为」的指代范围与主体称谓按原文作外部核定，本模型不擅自改写条款文字、不据指代疑义推断立法瑕疵。"
     externalFacts := ["委托人是否有第21条第2款所列行为", "注册会计师按照执业准则、规则是否应当知道", "第21条第2款规定是否适用"] },
   fun clientHasPrecedingActs shouldKnowPerStandards precedingParagraphApplies => if (clientHasPrecedingActs).and (shouldKnowPerStandards) = .established then precedingParagraphApplies else .undetermined⟩

/-- 注册会计师不得有下列行为；第（七）项为违反法律、行政法规的其他行为。 -/
@[legal_model] def art22CpaProhibitions : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_017", "2014-08-31"⟩ (.ordinary 22) "1"
       "注册会计师不得有下列行为："
     methods := [.literal, .systematic]
     conclusion := "注册会计师不得有下列行为；第（七）项为违反法律、行政法规的其他行为。"
     scopeNote := "「不得有下列行为」为禁止规范恒等映射，以被禁止事实成立为触发取 established，不以 .not 倒置；七类行为为择一析取由外部核定，第（七）项「违反法律、行政法规的其他行为」为开放兜底不臆断穷尽；第（一）项所含「法律、行政法规规定不得买卖……的期限」由外部核定，不硬编码期限。"
     externalFacts := ["是否属注册会计师不得有的行为范围", "是否有第22条所列七类行为之一", "第22条禁止规范是否因所列行为成立而触发"] },
   fun cpaScope oneOfSevenProhibitedActs prohibitionEstablished => if (cpaScope).and (oneOfSevenProhibitedActs) = .established then prohibitionEstablished else .undetermined⟩

theorem art7_exam_authority_division_states :
    (art7ExamAuthorityDivision.expected .established .established .established).1 = .established ∧ (art7ExamAuthorityDivision.expected .established .established .established).2 = .established ∧
    (art7ExamAuthorityDivision.expected .established .negated .established).1 = .negated ∧ (art7ExamAuthorityDivision.expected .established .negated .established).2 = .established ∧
    (art7ExamAuthorityDivision.expected .established .undetermined .established).1 = .undetermined ∧ (art7ExamAuthorityDivision.expected .established .undetermined .established).2 = .established ∧
    (art7ExamAuthorityDivision.expected .established .established .undetermined).1 = .established ∧ (art7ExamAuthorityDivision.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art7_exam_authority_division_components_distinct :
    (art7ExamAuthorityDivision.expected .established .established .negated).1 = .established ∧ (art7ExamAuthorityDivision.expected .established .established .negated).2 = .negated := by decide

theorem art7_exam_authority_division_gate_undetermined_witness :
    (art7ExamAuthorityDivision.expected .undetermined .established .established).1 = .undetermined ∧ (art7ExamAuthorityDivision.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art7_exam_authority_division_provision_article : art7ExamAuthorityDivision.provision.article = .ordinary 7 := by decide

theorem art8_exam_eligibility_states :
    art8ExamEligibility.expected .established .established .established .established = .established ∧
    art8ExamEligibility.expected .established .established .established .negated = .negated ∧
    art8ExamEligibility.expected .established .established .established .undetermined = .undetermined := by decide

theorem art8_exam_eligibility_established_iff (chineseCitizen : FactStatus) (academicQualification : FactStatus) (intermediateTitle : FactStatus) (maySitExam : FactStatus) :
    art8ExamEligibility.expected chineseCitizen academicQualification intermediateTitle maySitExam = .established ↔ ((chineseCitizen = .established ∧ (academicQualification = .established ∨ intermediateTitle = .established)) ∧ maySitExam = .established) := by
  cases chineseCitizen <;> cases academicQualification <;> cases intermediateTitle <;> cases maySitExam <;> decide

theorem art8_exam_eligibility_gate_undetermined_witness :
    art8ExamEligibility.expected .established .undetermined .established .established = .established ∧
    art8ExamEligibility.expected .undetermined .established .established .established = .undetermined ∧
    art8ExamEligibility.expected .established .established .undetermined .established = .established ∧
    art8ExamEligibility.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art8_exam_eligibility_provision_article : art8ExamEligibility.provision.article = .ordinary 8 := by decide

theorem art8_subject_exemption_states :
    art8SubjectExemption.expected .established .established = .established ∧
    art8SubjectExemption.expected .established .negated = .negated ∧
    art8SubjectExemption.expected .established .undetermined = .undetermined := by decide

theorem art8_subject_exemption_established_iff (seniorTitle : FactStatus) (mayExemptPartSubjects : FactStatus) :
    art8SubjectExemption.expected seniorTitle mayExemptPartSubjects = .established ↔ (seniorTitle = .established ∧ mayExemptPartSubjects = .established) := by
  cases seniorTitle <;> cases mayExemptPartSubjects <;> decide

theorem art8_subject_exemption_negated_iff (seniorTitle : FactStatus) (mayExemptPartSubjects : FactStatus) :
    art8SubjectExemption.expected seniorTitle mayExemptPartSubjects = .negated ↔ (seniorTitle = .established ∧ mayExemptPartSubjects = .negated) := by
  cases seniorTitle <;> cases mayExemptPartSubjects <;> decide

theorem art8_subject_exemption_gate_undetermined_witness :
    art8SubjectExemption.expected .undetermined .established = .undetermined := by decide

theorem art8_subject_exemption_provision_article : art8SubjectExemption.provision.article = .ordinary 8 := by decide

theorem art9_registration_application_states :
    art9RegistrationApplication.expected .established .established .established = .established ∧
    art9RegistrationApplication.expected .established .established .negated = .negated ∧
    art9RegistrationApplication.expected .established .established .undetermined = .undetermined := by decide

theorem art9_registration_application_established_iff (examPassed : FactStatus) (twoYearsAuditWork : FactStatus) (mayApplyRegistration : FactStatus) :
    art9RegistrationApplication.expected examPassed twoYearsAuditWork mayApplyRegistration = .established ↔ ((examPassed = .established ∧ twoYearsAuditWork = .established) ∧ mayApplyRegistration = .established) := by
  cases examPassed <;> cases twoYearsAuditWork <;> cases mayApplyRegistration <;> decide

theorem art9_registration_application_negated_iff (examPassed : FactStatus) (twoYearsAuditWork : FactStatus) (mayApplyRegistration : FactStatus) :
    art9RegistrationApplication.expected examPassed twoYearsAuditWork mayApplyRegistration = .negated ↔ ((examPassed = .established ∧ twoYearsAuditWork = .established) ∧ mayApplyRegistration = .negated) := by
  cases examPassed <;> cases twoYearsAuditWork <;> cases mayApplyRegistration <;> decide

theorem art9_registration_application_gate_undetermined_witness :
    art9RegistrationApplication.expected .undetermined .established .established = .undetermined ∧
    art9RegistrationApplication.expected .established .undetermined .established = .undetermined ∧
    art9RegistrationApplication.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_registration_application_provision_article : art9RegistrationApplication.provision.article = .ordinary 9 := by decide

theorem art9_duty_to_register_states :
    art9DutyToRegister.expected .established .negated .established = .established ∧
    art9DutyToRegister.expected .established .negated .negated = .negated ∧
    art9DutyToRegister.expected .established .established .established = .undetermined ∧
    art9DutyToRegister.expected .established .established .undetermined = .undetermined := by decide

theorem art9_duty_to_register_established_iff (applicationAccepted : FactStatus) (article10Grounds : FactStatus) (shallRegister : FactStatus) :
    art9DutyToRegister.expected applicationAccepted article10Grounds shallRegister = .established ↔ ((applicationAccepted = .established ∧ article10Grounds = .negated) ∧ shallRegister = .established) := by
  cases applicationAccepted <;> cases article10Grounds <;> cases shallRegister <;> decide

theorem art9_duty_to_register_negated_iff (applicationAccepted : FactStatus) (article10Grounds : FactStatus) (shallRegister : FactStatus) :
    art9DutyToRegister.expected applicationAccepted article10Grounds shallRegister = .negated ↔ ((applicationAccepted = .established ∧ article10Grounds = .negated) ∧ shallRegister = .negated) := by
  cases applicationAccepted <;> cases article10Grounds <;> cases shallRegister <;> decide

theorem art9_duty_to_register_gate_undetermined_witness :
    art9DutyToRegister.expected .undetermined .established .established = .undetermined ∧
    art9DutyToRegister.expected .established .undetermined .established = .undetermined ∧
    art9DutyToRegister.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art9_duty_to_register_provision_article : art9DutyToRegister.provision.article = .ordinary 9 := by decide

theorem art10_non_registration_grounds_states :
    art10NonRegistrationGrounds.expected .established .established .established .established .established .established .established = .established ∧
    art10NonRegistrationGrounds.expected .established .established .established .established .established .established .negated = .negated ∧
    art10NonRegistrationGrounds.expected .established .established .established .established .established .established .undetermined = .undetermined := by decide

theorem art10_non_registration_grounds_gate_undetermined_witness :
    art10NonRegistrationGrounds.expected .undetermined .established .established .established .established .established .established = .undetermined ∧
    art10NonRegistrationGrounds.expected .established .established .established .established .undetermined .established .established = .established ∧
    art10NonRegistrationGrounds.expected .established .established .undetermined .established .established .established .established = .established ∧
    art10NonRegistrationGrounds.expected .established .undetermined .established .established .established .established .established = .established ∧
    art10NonRegistrationGrounds.expected .established .established .established .established .established .undetermined .established = .established ∧
    art10NonRegistrationGrounds.expected .established .established .established .undetermined .established .established .established = .established ∧
    art10NonRegistrationGrounds.expected .established .undetermined .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art10_non_registration_grounds_provision_article : art10NonRegistrationGrounds.provision.article = .ordinary 10 := by decide

theorem art11_filing_and_revocation_states :
    (art11FilingAndRevocation.expected .established .established .established .established).1 = .established ∧ (art11FilingAndRevocation.expected .established .established .established .established).2 = .established ∧
    (art11FilingAndRevocation.expected .established .negated .established .established).1 = .negated ∧ (art11FilingAndRevocation.expected .established .negated .established .established).2 = .established ∧
    (art11FilingAndRevocation.expected .established .undetermined .established .established).1 = .undetermined ∧ (art11FilingAndRevocation.expected .established .undetermined .established .established).2 = .established ∧
    (art11FilingAndRevocation.expected .established .established .established .undetermined).1 = .established ∧ (art11FilingAndRevocation.expected .established .established .established .undetermined).2 = .undetermined := by decide

theorem art11_filing_and_revocation_components_distinct :
    (art11FilingAndRevocation.expected .established .established .established .negated).1 = .established ∧ (art11FilingAndRevocation.expected .established .established .established .negated).2 = .negated := by decide

theorem art11_filing_and_revocation_gate_undetermined_witness :
    (art11FilingAndRevocation.expected .undetermined .established .established .established).1 = .undetermined ∧ (art11FilingAndRevocation.expected .undetermined .established .established .established).2 = .established ∧
    (art11FilingAndRevocation.expected .established .established .undetermined .established).1 = .established ∧ (art11FilingAndRevocation.expected .established .established .undetermined .established).2 = .undetermined := by decide

theorem art11_filing_and_revocation_provision_article : art11FilingAndRevocation.provision.article = .ordinary 11 := by decide

theorem art11_written_notice_duty_states :
    art11WrittenNoticeDuty.expected .established .established = .established ∧
    art11WrittenNoticeDuty.expected .established .negated = .negated ∧
    art11WrittenNoticeDuty.expected .established .undetermined = .undetermined := by decide

theorem art11_written_notice_duty_established_iff (nonRegistrationDecision : FactStatus) (writtenNoticeWithinFifteenDays : FactStatus) :
    art11WrittenNoticeDuty.expected nonRegistrationDecision writtenNoticeWithinFifteenDays = .established ↔ (nonRegistrationDecision = .established ∧ writtenNoticeWithinFifteenDays = .established) := by
  cases nonRegistrationDecision <;> cases writtenNoticeWithinFifteenDays <;> decide

theorem art11_written_notice_duty_negated_iff (nonRegistrationDecision : FactStatus) (writtenNoticeWithinFifteenDays : FactStatus) :
    art11WrittenNoticeDuty.expected nonRegistrationDecision writtenNoticeWithinFifteenDays = .negated ↔ (nonRegistrationDecision = .established ∧ writtenNoticeWithinFifteenDays = .negated) := by
  cases nonRegistrationDecision <;> cases writtenNoticeWithinFifteenDays <;> decide

theorem art11_written_notice_duty_gate_undetermined_witness :
    art11WrittenNoticeDuty.expected .undetermined .established = .undetermined := by decide

theorem art11_written_notice_duty_provision_article : art11WrittenNoticeDuty.provision.article = .ordinary 11 := by decide

theorem art11_reconsideration_right_states :
    art11ReconsiderationRight.expected .established .established .established = .established ∧
    art11ReconsiderationRight.expected .established .established .negated = .negated ∧
    art11ReconsiderationRight.expected .established .established .undetermined = .undetermined := by decide

theorem art11_reconsideration_right_established_iff (applicantObjection : FactStatus) (noticeReceived : FactStatus) (mayApplyReconsideration : FactStatus) :
    art11ReconsiderationRight.expected applicantObjection noticeReceived mayApplyReconsideration = .established ↔ ((applicantObjection = .established ∧ noticeReceived = .established) ∧ mayApplyReconsideration = .established) := by
  cases applicantObjection <;> cases noticeReceived <;> cases mayApplyReconsideration <;> decide

theorem art11_reconsideration_right_negated_iff (applicantObjection : FactStatus) (noticeReceived : FactStatus) (mayApplyReconsideration : FactStatus) :
    art11ReconsiderationRight.expected applicantObjection noticeReceived mayApplyReconsideration = .negated ↔ ((applicantObjection = .established ∧ noticeReceived = .established) ∧ mayApplyReconsideration = .negated) := by
  cases applicantObjection <;> cases noticeReceived <;> cases mayApplyReconsideration <;> decide

theorem art11_reconsideration_right_gate_undetermined_witness :
    art11ReconsiderationRight.expected .undetermined .established .established = .undetermined ∧
    art11ReconsiderationRight.expected .established .undetermined .established = .undetermined ∧
    art11ReconsiderationRight.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art11_reconsideration_right_provision_article : art11ReconsiderationRight.provision.article = .ordinary 11 := by decide

theorem art12_certificate_issuance_states :
    art12CertificateIssuance.expected .established .established = .established ∧
    art12CertificateIssuance.expected .established .negated = .negated ∧
    art12CertificateIssuance.expected .established .undetermined = .undetermined := by decide

theorem art12_certificate_issuance_established_iff (registrationGranted : FactStatus) (certificateIssued : FactStatus) :
    art12CertificateIssuance.expected registrationGranted certificateIssued = .established ↔ (registrationGranted = .established ∧ certificateIssued = .established) := by
  cases registrationGranted <;> cases certificateIssued <;> decide

theorem art12_certificate_issuance_negated_iff (registrationGranted : FactStatus) (certificateIssued : FactStatus) :
    art12CertificateIssuance.expected registrationGranted certificateIssued = .negated ↔ (registrationGranted = .established ∧ certificateIssued = .negated) := by
  cases registrationGranted <;> cases certificateIssued <;> decide

theorem art12_certificate_issuance_gate_undetermined_witness :
    art12CertificateIssuance.expected .undetermined .established = .undetermined := by decide

theorem art12_certificate_issuance_provision_article : art12CertificateIssuance.provision.article = .ordinary 12 := by decide

theorem art13_revocation_grounds_states :
    art13RevocationGrounds.expected .established .established .negated .established = .established ∧
    art13RevocationGrounds.expected .established .established .negated .negated = .negated ∧
    art13RevocationGrounds.expected .established .established .established .established = .undetermined ∧
    art13RevocationGrounds.expected .established .established .established .undetermined = .undetermined := by decide

theorem art13_revocation_grounds_established_iff (certificateHolder : FactStatus) (oneOfFourRevocationGrounds : FactStatus) (article11Para1Exception : FactStatus) (revocationAndRecall : FactStatus) :
    art13RevocationGrounds.expected certificateHolder oneOfFourRevocationGrounds article11Para1Exception revocationAndRecall = .established ↔ (((certificateHolder = .established ∧ oneOfFourRevocationGrounds = .established) ∧ article11Para1Exception = .negated) ∧ revocationAndRecall = .established) := by
  cases certificateHolder <;> cases oneOfFourRevocationGrounds <;> cases article11Para1Exception <;> cases revocationAndRecall <;> decide

theorem art13_revocation_grounds_gate_undetermined_witness :
    art13RevocationGrounds.expected .established .established .undetermined .established = .undetermined ∧
    art13RevocationGrounds.expected .undetermined .established .established .established = .undetermined ∧
    art13RevocationGrounds.expected .established .undetermined .established .established = .undetermined ∧
    art13RevocationGrounds.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art13_revocation_grounds_provision_article : art13RevocationGrounds.provision.article = .ordinary 13 := by decide

theorem art13_reconsideration_right_states :
    art13ReconsiderationRight.expected .established .established = .established ∧
    art13ReconsiderationRight.expected .established .negated = .negated ∧
    art13ReconsiderationRight.expected .established .undetermined = .undetermined := by decide

theorem art13_reconsideration_right_established_iff (revokedPartyObjection : FactStatus) (mayApplyReconsideration : FactStatus) :
    art13ReconsiderationRight.expected revokedPartyObjection mayApplyReconsideration = .established ↔ (revokedPartyObjection = .established ∧ mayApplyReconsideration = .established) := by
  cases revokedPartyObjection <;> cases mayApplyReconsideration <;> decide

theorem art13_reconsideration_right_negated_iff (revokedPartyObjection : FactStatus) (mayApplyReconsideration : FactStatus) :
    art13ReconsiderationRight.expected revokedPartyObjection mayApplyReconsideration = .negated ↔ (revokedPartyObjection = .established ∧ mayApplyReconsideration = .negated) := by
  cases revokedPartyObjection <;> cases mayApplyReconsideration <;> decide

theorem art13_reconsideration_right_gate_undetermined_witness :
    art13ReconsiderationRight.expected .undetermined .established = .undetermined := by decide

theorem art13_reconsideration_right_provision_article : art13ReconsiderationRight.provision.article = .ordinary 13 := by decide

theorem art13_reapplication_states :
    art13Reapplication.expected .established .established .established .established = .established ∧
    art13Reapplication.expected .established .established .established .negated = .negated ∧
    art13Reapplication.expected .established .established .established .undetermined = .undetermined := by decide

theorem art13_reapplication_established_iff (revokedUnderParagraph1 : FactStatus) (meetsArticle9 : FactStatus) (meetsArticle10 : FactStatus) (mayReapplyRegistration : FactStatus) :
    art13Reapplication.expected revokedUnderParagraph1 meetsArticle9 meetsArticle10 mayReapplyRegistration = .established ↔ ((revokedUnderParagraph1 = .established ∧ (meetsArticle9 = .established ∧ meetsArticle10 = .established)) ∧ mayReapplyRegistration = .established) := by
  cases revokedUnderParagraph1 <;> cases meetsArticle9 <;> cases meetsArticle10 <;> cases mayReapplyRegistration <;> decide

theorem art13_reapplication_gate_undetermined_witness :
    art13Reapplication.expected .established .established .undetermined .established = .undetermined ∧
    art13Reapplication.expected .established .undetermined .established .established = .undetermined ∧
    art13Reapplication.expected .undetermined .established .established .established = .undetermined ∧
    art13Reapplication.expected .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art13_reapplication_provision_article : art13Reapplication.provision.article = .ordinary 13 := by decide

theorem art14_audit_business_scope_states :
    art14AuditBusinessScope.expected .established .established = .established ∧
    art14AuditBusinessScope.expected .established .negated = .negated ∧
    art14AuditBusinessScope.expected .established .undetermined = .undetermined := by decide

theorem art14_audit_business_scope_established_iff (cpaScope : FactStatus) (oneOfFourAuditBusinesses : FactStatus) :
    art14AuditBusinessScope.expected cpaScope oneOfFourAuditBusinesses = .established ↔ (cpaScope = .established ∧ oneOfFourAuditBusinesses = .established) := by
  cases cpaScope <;> cases oneOfFourAuditBusinesses <;> decide

theorem art14_audit_business_scope_negated_iff (cpaScope : FactStatus) (oneOfFourAuditBusinesses : FactStatus) :
    art14AuditBusinessScope.expected cpaScope oneOfFourAuditBusinesses = .negated ↔ (cpaScope = .established ∧ oneOfFourAuditBusinesses = .negated) := by
  cases cpaScope <;> cases oneOfFourAuditBusinesses <;> decide

theorem art14_audit_business_scope_gate_undetermined_witness :
    art14AuditBusinessScope.expected .undetermined .established = .undetermined := by decide

theorem art14_audit_business_scope_provision_article : art14AuditBusinessScope.provision.article = .ordinary 14 := by decide

theorem art14_report_probative_effect_states :
    art14ReportProbativeEffect.expected .established .established .established = .established ∧
    art14ReportProbativeEffect.expected .established .established .negated = .negated ∧
    art14ReportProbativeEffect.expected .established .established .undetermined = .undetermined := by decide

theorem art14_report_probative_effect_established_iff (auditBusiness : FactStatus) (lawfulExecution : FactStatus) (reportProbativeEffect : FactStatus) :
    art14ReportProbativeEffect.expected auditBusiness lawfulExecution reportProbativeEffect = .established ↔ ((auditBusiness = .established ∧ lawfulExecution = .established) ∧ reportProbativeEffect = .established) := by
  cases auditBusiness <;> cases lawfulExecution <;> cases reportProbativeEffect <;> decide

theorem art14_report_probative_effect_negated_iff (auditBusiness : FactStatus) (lawfulExecution : FactStatus) (reportProbativeEffect : FactStatus) :
    art14ReportProbativeEffect.expected auditBusiness lawfulExecution reportProbativeEffect = .negated ↔ ((auditBusiness = .established ∧ lawfulExecution = .established) ∧ reportProbativeEffect = .negated) := by
  cases auditBusiness <;> cases lawfulExecution <;> cases reportProbativeEffect <;> decide

theorem art14_report_probative_effect_gate_undetermined_witness :
    art14ReportProbativeEffect.expected .undetermined .established .established = .undetermined ∧
    art14ReportProbativeEffect.expected .established .undetermined .established = .undetermined ∧
    art14ReportProbativeEffect.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art14_report_probative_effect_provision_article : art14ReportProbativeEffect.provision.article = .ordinary 14 := by decide

theorem art15_consulting_services_states :
    art15ConsultingServices.expected .established .established = .established ∧
    art15ConsultingServices.expected .established .negated = .negated ∧
    art15ConsultingServices.expected .established .undetermined = .undetermined := by decide

theorem art15_consulting_services_established_iff (cpaScope : FactStatus) (mayUndertakeConsulting : FactStatus) :
    art15ConsultingServices.expected cpaScope mayUndertakeConsulting = .established ↔ (cpaScope = .established ∧ mayUndertakeConsulting = .established) := by
  cases cpaScope <;> cases mayUndertakeConsulting <;> decide

theorem art15_consulting_services_negated_iff (cpaScope : FactStatus) (mayUndertakeConsulting : FactStatus) :
    art15ConsultingServices.expected cpaScope mayUndertakeConsulting = .negated ↔ (cpaScope = .established ∧ mayUndertakeConsulting = .negated) := by
  cases cpaScope <;> cases mayUndertakeConsulting <;> decide

theorem art15_consulting_services_gate_undetermined_witness :
    art15ConsultingServices.expected .undetermined .established = .undetermined := by decide

theorem art15_consulting_services_provision_article : art15ConsultingServices.provision.article = .ordinary 15 := by decide

theorem art16_unified_acceptance_states :
    art16UnifiedAcceptance.expected .established .established .established = .established ∧
    art16UnifiedAcceptance.expected .established .established .negated = .negated ∧
    art16UnifiedAcceptance.expected .established .established .undetermined = .undetermined := by decide

theorem art16_unified_acceptance_established_iff (cpaUndertaking : FactStatus) (firmUnifiedAcceptance : FactStatus) (contractWithClient : FactStatus) :
    art16UnifiedAcceptance.expected cpaUndertaking firmUnifiedAcceptance contractWithClient = .established ↔ (cpaUndertaking = .established ∧ (firmUnifiedAcceptance = .established ∧ contractWithClient = .established)) := by
  cases cpaUndertaking <;> cases firmUnifiedAcceptance <;> cases contractWithClient <;> decide

theorem art16_unified_acceptance_negated_iff (cpaUndertaking : FactStatus) (firmUnifiedAcceptance : FactStatus) (contractWithClient : FactStatus) :
    art16UnifiedAcceptance.expected cpaUndertaking firmUnifiedAcceptance contractWithClient = .negated ↔ (cpaUndertaking = .established ∧ (firmUnifiedAcceptance = .negated ∨ contractWithClient = .negated)) := by
  cases cpaUndertaking <;> cases firmUnifiedAcceptance <;> cases contractWithClient <;> decide

theorem art16_unified_acceptance_gate_undetermined_witness :
    art16UnifiedAcceptance.expected .undetermined .established .established = .undetermined := by decide

theorem art16_unified_acceptance_provision_article : art16UnifiedAcceptance.provision.article = .ordinary 16 := by decide

theorem art16_firm_civil_liability_states :
    art16FirmCivilLiability.expected .established .established .established = .established ∧
    art16FirmCivilLiability.expected .established .established .negated = .negated ∧
    art16FirmCivilLiability.expected .established .established .undetermined = .undetermined := by decide

theorem art16_firm_civil_liability_established_iff (firmScope : FactStatus) (businessUnderParagraph1 : FactStatus) (civilLiability : FactStatus) :
    art16FirmCivilLiability.expected firmScope businessUnderParagraph1 civilLiability = .established ↔ ((firmScope = .established ∧ businessUnderParagraph1 = .established) ∧ civilLiability = .established) := by
  cases firmScope <;> cases businessUnderParagraph1 <;> cases civilLiability <;> decide

theorem art16_firm_civil_liability_negated_iff (firmScope : FactStatus) (businessUnderParagraph1 : FactStatus) (civilLiability : FactStatus) :
    art16FirmCivilLiability.expected firmScope businessUnderParagraph1 civilLiability = .negated ↔ ((firmScope = .established ∧ businessUnderParagraph1 = .established) ∧ civilLiability = .negated) := by
  cases firmScope <;> cases businessUnderParagraph1 <;> cases civilLiability <;> decide

theorem art16_firm_civil_liability_gate_undetermined_witness :
    art16FirmCivilLiability.expected .established .undetermined .established = .undetermined ∧
    art16FirmCivilLiability.expected .undetermined .established .established = .undetermined ∧
    art16FirmCivilLiability.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art16_firm_civil_liability_provision_article : art16FirmCivilLiability.provision.article = .ordinary 16 := by decide

theorem art17_access_permission_states :
    art17AccessPermission.expected .established .established .established = .established ∧
    art17AccessPermission.expected .established .established .negated = .negated ∧
    art17AccessPermission.expected .established .established .undetermined = .undetermined := by decide

theorem art17_access_permission_established_iff (executingBusiness : FactStatus) (asNeeded : FactStatus) (mayAccessAssistance : FactStatus) :
    art17AccessPermission.expected executingBusiness asNeeded mayAccessAssistance = .established ↔ ((executingBusiness = .established ∧ asNeeded = .established) ∧ mayAccessAssistance = .established) := by
  cases executingBusiness <;> cases asNeeded <;> cases mayAccessAssistance <;> decide

theorem art17_access_permission_negated_iff (executingBusiness : FactStatus) (asNeeded : FactStatus) (mayAccessAssistance : FactStatus) :
    art17AccessPermission.expected executingBusiness asNeeded mayAccessAssistance = .negated ↔ ((executingBusiness = .established ∧ asNeeded = .established) ∧ mayAccessAssistance = .negated) := by
  cases executingBusiness <;> cases asNeeded <;> cases mayAccessAssistance <;> decide

theorem art17_access_permission_gate_undetermined_witness :
    art17AccessPermission.expected .established .undetermined .established = .undetermined ∧
    art17AccessPermission.expected .undetermined .established .established = .undetermined ∧
    art17AccessPermission.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art17_access_permission_provision_article : art17AccessPermission.provision.article = .ordinary 17 := by decide

theorem art18_recusal_and_client_right_states :
    (art18RecusalAndClientRight.expected .established .established .established).1 = .established ∧ (art18RecusalAndClientRight.expected .established .established .established).2 = .established ∧
    (art18RecusalAndClientRight.expected .established .negated .established).1 = .negated ∧ (art18RecusalAndClientRight.expected .established .negated .established).2 = .established ∧
    (art18RecusalAndClientRight.expected .established .undetermined .established).1 = .undetermined ∧ (art18RecusalAndClientRight.expected .established .undetermined .established).2 = .established ∧
    (art18RecusalAndClientRight.expected .established .established .undetermined).1 = .established ∧ (art18RecusalAndClientRight.expected .established .established .undetermined).2 = .undetermined := by decide

theorem art18_recusal_and_client_right_components_distinct :
    (art18RecusalAndClientRight.expected .established .established .negated).1 = .established ∧ (art18RecusalAndClientRight.expected .established .established .negated).2 = .negated := by decide

theorem art18_recusal_and_client_right_gate_undetermined_witness :
    (art18RecusalAndClientRight.expected .undetermined .established .established).1 = .undetermined ∧ (art18RecusalAndClientRight.expected .undetermined .established .established).2 = .undetermined := by decide

theorem art18_recusal_and_client_right_provision_article : art18RecusalAndClientRight.provision.article = .ordinary 18 := by decide

theorem art19_confidentiality_states :
    art19Confidentiality.expected .established .established .established = .established ∧
    art19Confidentiality.expected .established .established .negated = .negated ∧
    art19Confidentiality.expected .established .established .undetermined = .undetermined := by decide

theorem art19_confidentiality_established_iff (inCourseOfBusiness : FactStatus) (tradeSecretKnown : FactStatus) (confidentialityDuty : FactStatus) :
    art19Confidentiality.expected inCourseOfBusiness tradeSecretKnown confidentialityDuty = .established ↔ ((inCourseOfBusiness = .established ∧ tradeSecretKnown = .established) ∧ confidentialityDuty = .established) := by
  cases inCourseOfBusiness <;> cases tradeSecretKnown <;> cases confidentialityDuty <;> decide

theorem art19_confidentiality_negated_iff (inCourseOfBusiness : FactStatus) (tradeSecretKnown : FactStatus) (confidentialityDuty : FactStatus) :
    art19Confidentiality.expected inCourseOfBusiness tradeSecretKnown confidentialityDuty = .negated ↔ ((inCourseOfBusiness = .established ∧ tradeSecretKnown = .established) ∧ confidentialityDuty = .negated) := by
  cases inCourseOfBusiness <;> cases tradeSecretKnown <;> cases confidentialityDuty <;> decide

theorem art19_confidentiality_gate_undetermined_witness :
    art19Confidentiality.expected .undetermined .established .established = .undetermined ∧
    art19Confidentiality.expected .established .undetermined .established = .undetermined ∧
    art19Confidentiality.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art19_confidentiality_provision_article : art19Confidentiality.provision.article = .ordinary 19 := by decide

theorem art20_refusal_to_issue_report_states :
    art20RefusalToIssueReport.expected .established .established .established .established .established = .established ∧
    art20RefusalToIssueReport.expected .established .established .established .established .negated = .negated ∧
    art20RefusalToIssueReport.expected .established .established .established .established .undetermined = .undetermined := by decide

theorem art20_refusal_to_issue_report_gate_undetermined_witness :
    art20RefusalToIssueReport.expected .undetermined .established .established .established .established = .undetermined ∧
    art20RefusalToIssueReport.expected .established .undetermined .established .established .established = .established ∧
    art20RefusalToIssueReport.expected .established .established .undetermined .established .established = .established ∧
    art20RefusalToIssueReport.expected .established .established .established .undetermined .established = .established ∧
    art20RefusalToIssueReport.expected .undetermined .undetermined .undetermined .undetermined .established = .undetermined := by decide

theorem art20_refusal_to_issue_report_provision_article : art20RefusalToIssueReport.provision.article = .ordinary 20 := by decide

theorem art21_working_procedure_states :
    art21WorkingProcedure.expected .established .established = .established ∧
    art21WorkingProcedure.expected .established .negated = .negated ∧
    art21WorkingProcedure.expected .established .undetermined = .undetermined := by decide

theorem art21_working_procedure_established_iff (auditEngagement : FactStatus) (workProcedureCompliance : FactStatus) :
    art21WorkingProcedure.expected auditEngagement workProcedureCompliance = .established ↔ (auditEngagement = .established ∧ workProcedureCompliance = .established) := by
  cases auditEngagement <;> cases workProcedureCompliance <;> decide

theorem art21_working_procedure_negated_iff (auditEngagement : FactStatus) (workProcedureCompliance : FactStatus) :
    art21WorkingProcedure.expected auditEngagement workProcedureCompliance = .negated ↔ (auditEngagement = .established ∧ workProcedureCompliance = .negated) := by
  cases auditEngagement <;> cases workProcedureCompliance <;> decide

theorem art21_working_procedure_gate_undetermined_witness :
    art21WorkingProcedure.expected .undetermined .established = .undetermined := by decide

theorem art21_working_procedure_provision_article : art21WorkingProcedure.provision.article = .ordinary 21 := by decide

theorem art21_prohibited_report_acts_states :
    art21ProhibitedReportActs.expected .established .established .established = .established ∧
    art21ProhibitedReportActs.expected .established .established .negated = .negated ∧
    art21ProhibitedReportActs.expected .established .established .undetermined = .undetermined := by decide

theorem art21_prohibited_report_acts_established_iff (issuingAuditReport : FactStatus) (oneOfFourProhibitedActs : FactStatus) (prohibitedActEstablished : FactStatus) :
    art21ProhibitedReportActs.expected issuingAuditReport oneOfFourProhibitedActs prohibitedActEstablished = .established ↔ ((issuingAuditReport = .established ∧ oneOfFourProhibitedActs = .established) ∧ prohibitedActEstablished = .established) := by
  cases issuingAuditReport <;> cases oneOfFourProhibitedActs <;> cases prohibitedActEstablished <;> decide

theorem art21_prohibited_report_acts_negated_iff (issuingAuditReport : FactStatus) (oneOfFourProhibitedActs : FactStatus) (prohibitedActEstablished : FactStatus) :
    art21ProhibitedReportActs.expected issuingAuditReport oneOfFourProhibitedActs prohibitedActEstablished = .negated ↔ ((issuingAuditReport = .established ∧ oneOfFourProhibitedActs = .established) ∧ prohibitedActEstablished = .negated) := by
  cases issuingAuditReport <;> cases oneOfFourProhibitedActs <;> cases prohibitedActEstablished <;> decide

theorem art21_prohibited_report_acts_gate_undetermined_witness :
    art21ProhibitedReportActs.expected .undetermined .established .established = .undetermined ∧
    art21ProhibitedReportActs.expected .established .undetermined .established = .undetermined ∧
    art21ProhibitedReportActs.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art21_prohibited_report_acts_provision_article : art21ProhibitedReportActs.provision.article = .ordinary 21 := by decide

theorem art21_should_know_extension_states :
    art21ShouldKnowExtension.expected .established .established .established = .established ∧
    art21ShouldKnowExtension.expected .established .established .negated = .negated ∧
    art21ShouldKnowExtension.expected .established .established .undetermined = .undetermined := by decide

theorem art21_should_know_extension_established_iff (clientHasPrecedingActs : FactStatus) (shouldKnowPerStandards : FactStatus) (precedingParagraphApplies : FactStatus) :
    art21ShouldKnowExtension.expected clientHasPrecedingActs shouldKnowPerStandards precedingParagraphApplies = .established ↔ ((clientHasPrecedingActs = .established ∧ shouldKnowPerStandards = .established) ∧ precedingParagraphApplies = .established) := by
  cases clientHasPrecedingActs <;> cases shouldKnowPerStandards <;> cases precedingParagraphApplies <;> decide

theorem art21_should_know_extension_negated_iff (clientHasPrecedingActs : FactStatus) (shouldKnowPerStandards : FactStatus) (precedingParagraphApplies : FactStatus) :
    art21ShouldKnowExtension.expected clientHasPrecedingActs shouldKnowPerStandards precedingParagraphApplies = .negated ↔ ((clientHasPrecedingActs = .established ∧ shouldKnowPerStandards = .established) ∧ precedingParagraphApplies = .negated) := by
  cases clientHasPrecedingActs <;> cases shouldKnowPerStandards <;> cases precedingParagraphApplies <;> decide

theorem art21_should_know_extension_gate_undetermined_witness :
    art21ShouldKnowExtension.expected .undetermined .established .established = .undetermined ∧
    art21ShouldKnowExtension.expected .established .undetermined .established = .undetermined ∧
    art21ShouldKnowExtension.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art21_should_know_extension_provision_article : art21ShouldKnowExtension.provision.article = .ordinary 21 := by decide

theorem art22_cpa_prohibitions_states :
    art22CpaProhibitions.expected .established .established .established = .established ∧
    art22CpaProhibitions.expected .established .established .negated = .negated ∧
    art22CpaProhibitions.expected .established .established .undetermined = .undetermined := by decide

theorem art22_cpa_prohibitions_established_iff (cpaScope : FactStatus) (oneOfSevenProhibitedActs : FactStatus) (prohibitionEstablished : FactStatus) :
    art22CpaProhibitions.expected cpaScope oneOfSevenProhibitedActs prohibitionEstablished = .established ↔ ((cpaScope = .established ∧ oneOfSevenProhibitedActs = .established) ∧ prohibitionEstablished = .established) := by
  cases cpaScope <;> cases oneOfSevenProhibitedActs <;> cases prohibitionEstablished <;> decide

theorem art22_cpa_prohibitions_negated_iff (cpaScope : FactStatus) (oneOfSevenProhibitedActs : FactStatus) (prohibitionEstablished : FactStatus) :
    art22CpaProhibitions.expected cpaScope oneOfSevenProhibitedActs prohibitionEstablished = .negated ↔ ((cpaScope = .established ∧ oneOfSevenProhibitedActs = .established) ∧ prohibitionEstablished = .negated) := by
  cases cpaScope <;> cases oneOfSevenProhibitedActs <;> cases prohibitionEstablished <;> decide

theorem art22_cpa_prohibitions_gate_undetermined_witness :
    art22CpaProhibitions.expected .undetermined .established .established = .undetermined ∧
    art22CpaProhibitions.expected .established .undetermined .established = .undetermined ∧
    art22CpaProhibitions.expected .undetermined .undetermined .established = .undetermined := by decide

theorem art22_cpa_prohibitions_provision_article : art22CpaProhibitions.provision.article = .ordinary 22 := by decide

end CnLaw.Semantics.Economic.MarketDuties.CpaRegistrationAndPractice
