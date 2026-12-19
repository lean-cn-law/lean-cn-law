import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国保险法 — 理赔核定、索赔时效、保险欺诈、再保险与格式条款解释（第22—31条）

1995-06-30 第八届全国人大常委会第十四次会议通过，2002-10-28 第一次修正，
2009-02-28 修订，2014-08-31 第二次修正，2015-04-24 第十二届全国人大常委会
第十四次会议《关于修改〈中华人民共和国计量法〉等五部法律的决定》第三次修正
（主席令第二十六号），2015-04-24 施行，全法 8 章 185 条；本区间自 2009 修订以来
条号未位移，不存在旧版条号陷阱。

第二章「保险合同」第一节「一般规定」第22—30条与第二节「人身保险合同」第31条。

原文逐字核对国家金融监督管理总局官网（nfra.gov.cn，docId=879931）现行全文、
中国法院网法律库、检察日报正义智库与上海市市场监管局公开文本，
与仓库固定镜像逐条规范层（CnLawNational.N.CivilCommercial.S010，
Layer-1 骨架 CnLawNational.S.CivilCommercial.S010，295 款、365 条规范，
锚点 lexifina/china-law@8cfb75cfc5）双向一致。
本模块 quotation 一律以镜像逐字子串为准，官方全文逐字内容在中英映射与 PR 正文披露。

本专题只核第22、23、24、25、26、27、28、29、30、31条共十条：
第22条证明资料提供义务与一次性补充通知；
第23条及时核定、复杂情形三十日但书、核定结果通知、十日内赔付、约定期限、
迟延赔偿损失与不得非法干预；第24条拒赔通知三日并说明理由；
第25条六十日不能确定时先予支付与最终差额；第26条非人寿二年／人寿五年诉讼时效；
第27条谎称事故、故意制造事故、虚报部分免责与退回赔偿；
第28条再保险定义与分出人书面告知；第29条再保险三层独立性禁止；
第30条格式条款通常理解解释与两种以上解释时有利于被保险人受益人的解释；
第31条四类保险利益明列、同意视为与订立时无保险利益合同无效。

避开的相邻条款（同法不同专题可并存，不重证）：
第16条如实告知（merged PR #1015）、第21条迟延通知（merged PR #1093）、
第37条复效协议（在审 PR #2697 独立复核）、第47/49/50/52/57条（已登记分片）、
第60—62条代位权（merged PR #1019）、第65条责任保险直索（merged PR #1056）。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第22条第一款「按照保险合同请求……时」为触发前提，且限于「其所能提供的」
   证明资料；两项作必要条件合取（negated 主导、fail-closed），任一未核定不得推出
   义务成立，也不因范围外事实编码为义务违反。第二款一次性通知以「保险人按照合同
   的约定，认为有关的证明和资料不完整」为触发，合同约定与不完整认定分列，
   不把「及时一次性」擅自解释为可多次通知。
2. 第23条第一款前段「应当及时作出核定」为羁束义务；「情形复杂的，应当在三十
   日内作出核定，但合同另有约定的除外」以情形复杂与「合同无另行约定」合取为
   必要条件，但书不得静默删除（合同另有约定时该三十日规则不适用，返回未定，
   不编码为禁止核定）；核定结果通知、达成协议后十日内赔付、约定期限按约履行、
   迟延赔偿损失各为独立分支，不合并为同一布尔变量。第三款「不得非法干预……
   也不得限制……」为以干预／限制事实为触发的禁止（恒等映射，严禁取反，
   否则语义倒置为「无干预事实反而禁止成立」）。
3. 第24条拒赔通知义务以「依照第23条作出核定」且「不属于保险责任」两项合取为
   必要条件；三日期间与说明理由为该义务内容，起算（作出核定之日）由外部核定，
   模型不臆断日历计算。
4. 第25条先予支付以「自收到请求和有关证明、资料之日起六十日内」且「数额不能
   确定」合取为必要条件；「根据已有证明和资料可以确定的数额」为外部核定的数额，
   模型不臆造金额。最终确定数额后支付差额为独立羁束义务。
5. 第26条「人寿保险以外的其他保险」二年与「人寿保险」五年为两类互斥法定期限
   （法律术语相对性），分列建模，不合并为单一时效变量；起算点「知道或者应当
   知道保险事故发生之日」由外部核定，不作日历推演。
6. 第27条第一款「未发生保险事故」且「谎称发生并提出请求」为保险人解除权
   （有权＝裁量授权，非羁束义务）的必要条件合取；第二款故意制造事故另有
   「除本法第四十三条规定外」例外，作为 scopeNote 明示，不静默吞并；
   第三款「对其虚报的部分」为范围限定，仅虚报部分免责，不得扩张为全部免责；
   第四款退回或赔偿须以「有前三款行为之一」且「致使保险人支付保险金或者支出
   费用」合取为必要条件（negated 主导、fail-closed）。
7. 第28条再保险定义限于「以分保形式部分转移给其他保险人」；第29条三款分别
   禁止再保险接受人向原投保人索费、原被保险人受益人向再保险接受人索赔、
   分出人以再保险接受人未履责为由拒绝或迟延履行原保险责任，是三个不同方向的
   独立性禁止（主体／客体术语相对性），各自独立建模，不合并为一项「再保险独立」。
8. 第30条第一款「采用保险人提供的格式条款」且「对合同条款有争议」为按通常
   理解解释的必要条件；第二层「对合同条款有两种以上解释」为不利解释规则的
   单独门控：两种以上解释成立时按前述通常理解前提给出有利于被保险人和受益人
   的解释，仅有一种解释或未核定时保持未定（不越级、不编码为「不得作有利解释」）。
   法院或者仲裁机构为解释主体，模型不臆断具体解释内容。
9. 第31条第一款四类人员为法定明列穷尽列举，是否属四类由外部核定，不因「其他
   成员、近亲属」等用语自动扩张为开放兜底；第二款「被保险人同意」视为具有
   保险利益为法律拟制，与第一款明列并列；第三款「订立合同时」无保险利益则
   合同无效，为以订立时点事实为触发的效力效果，不编码为「具有保险利益」。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
请求赔偿事实、所能提供范围、合同约定与不完整认定、情形复杂与但书、
核定与协议达成、六十日与数额能否确定、人寿／非人寿类别与时效起算、
各类欺诈事实与虚报部分、分保转移与书面告知要求、格式条款与两种以上解释、
四类人员与同意及订立时点等一律作为外部核定输入，不臆造事实。
-/

namespace CnLaw.Semantics.CivilCommercial.Insurance.ClaimsAndReinsurance
open CnLaw CnLaw.Organization

-- ============ 第22条 证明资料提供义务与一次性补充通知 ============

@[legal_source] def srcArt22p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 22, "1"⟩
  quotation := "保险事故发生后，按照保险合同请求保险人赔偿或者给付保险金时，投保人、被保险人或者受益人应当向保险人提供其所能提供的与确认保险事故的性质、原因、损失程度等有关的证明和资料。"

@[legal_source] def srcArt22p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 22, "2"⟩
  quotation := "保险人按照合同的约定，认为有关的证明和资料不完整的，应当及时一次性通知投保人、被保险人或者受益人补充提供。"

/-- 第22条第一款：证明资料提供义务以请求赔偿且属其所能提供范围为必要条件。 -/
@[legal_model] def claimantEvidenceDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt22p1
     methods := [.literal, .systematic]
     conclusion := "按保险合同请求赔偿或者给付保险金时，投保人、被保险人或者受益人应当提供其所能提供的与确认事故性质、原因、损失程度等有关的证明和资料；请求事实与所能提供范围均为必要条件。"
     scopeNote := "羁束义务（应当）与第23条保险人核定羁束义务主体相对，分列建模；两项未定时不得推出义务成立，也不编码为义务违反；不把『其所能提供的』擅自收窄为全部资料。"
     externalFacts := ["是否已按照保险合同提出赔偿或者给付保险金请求", "有关证明和资料是否属其所能提供范围"] },
   fun claimMade ableToProvide => claimMade.and ableToProvide⟩

theorem claimantEvidenceDuty_established_iff (a b : FactStatus) :
    claimantEvidenceDuty.expected a b = a.and b := by cases a <;> cases b <;> decide

theorem claimantEvidenceDuty_negated_dominates :
    claimantEvidenceDuty.expected .negated .established = .negated := by decide

theorem claimantEvidenceDuty_unknown_stays :
    claimantEvidenceDuty.expected .undetermined .established = .undetermined := by decide

/-- 第22条第二款：一次性补充通知义务以合同约定且认定资料不完整为必要条件。 -/
@[legal_model] def supplementNoticeOnce : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt22p2
     methods := [.literal]
     conclusion := "保险人按照合同的约定认为有关的证明和资料不完整的，应当及时一次性通知补充提供；合同约定与不完整认定均为必要条件。"
     scopeNote := "『及时一次性』为通知方式限定，不解释为可多次通知；事实未定保持未定，不编码为无需通知；认定主体为保险人、补充提供相对人为投保人、被保险人或者受益人。"
     externalFacts := ["合同是否有关于证明和资料完整性的约定", "保险人是否已按约定认定有关证明和资料不完整"] },
   fun contractBasis incompleteFound => contractBasis.and incompleteFound⟩

theorem supplementNoticeOnce_established_iff (a b : FactStatus) :
    supplementNoticeOnce.expected a b = a.and b := by cases a <;> cases b <;> decide

theorem supplementNoticeOnce_negated_dominates :
    supplementNoticeOnce.expected .established .negated = .negated := by decide

theorem supplementNoticeOnce_unknown_stays :
    supplementNoticeOnce.expected .undetermined .established = .undetermined := by decide

-- ============ 第23条 核定、三十日但书、通知、赔付与禁止非法干预 ============

@[legal_source] def srcArt23p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "1"⟩
  quotation := "保险人收到被保险人或者受益人的赔偿或者给付保险金的请求后，应当及时作出核定；情形复杂的，应当在三十日内作出核定，但合同另有约定的除外。"

@[legal_source] def srcArt23p1Complex : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "1"⟩
  quotation := "情形复杂的，应当在三十日内作出核定，但合同另有约定的除外。"

@[legal_source] def srcArt23p1Notice : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "1"⟩
  quotation := "保险人应当将核定结果通知被保险人或者受益人；"

@[legal_source] def srcArt23p1TenDays : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "1"⟩
  quotation := "对属于保险责任的，在与被保险人或者受益人达成赔偿或者给付保险金的协议后十日内，履行赔偿或者给付保险金义务。"

@[legal_source] def srcArt23p1AgreedTerm : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "1"⟩
  quotation := "保险合同对赔偿或者给付保险金的期限有约定的，保险人应当按照约定履行赔偿或者给付保险金义务。"

@[legal_source] def srcArt23p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "2"⟩
  quotation := "保险人未及时履行前款规定义务的，除支付保险金外，应当赔偿被保险人或者受益人因此受到的损失。"

@[legal_source] def srcArt23p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 23, "3"⟩
  quotation := "任何单位和个人不得非法干预保险人履行赔偿或者给付保险金的义务，也不得限制被保险人或者受益人取得保险金的权利。"

/-- 第23条第一款前段：及时核定为以收到请求为触发的羁束义务。 -/
@[legal_model] def timelyAssessment : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt23p1
     methods := [.literal]
     conclusion := "保险人收到赔偿或者给付保险金的请求后，应当及时作出核定。"
     scopeNote := "羁束义务（应当），与第22条请求方证明资料提供义务主体相对；事实未定保持未定，不编码为已核定或违反义务。"
     externalFacts := ["保险人是否已收到被保险人或者受益人的赔偿或者给付保险金请求"] },
   fun requestReceived => requestReceived⟩

theorem timelyAssessment_identity (a : FactStatus) :
    timelyAssessment.expected a = a := by rfl

theorem timelyAssessment_unknown_stays :
    timelyAssessment.expected .undetermined = .undetermined := by decide

/-- 第23条第一款但书：复杂情形三十日核定须以合同无另行约定为必要条件。 -/
@[legal_model] def thirtyDayAssessment : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt23p1Complex
     methods := [.literal, .systematic]
     conclusion := "情形复杂的，应当在三十日内作出核定，但合同另有约定的除外；情形复杂与合同无另行约定均为必要条件。"
     scopeNote := "但书不得静默删除：合同另有约定时本三十日规则不适用，返回未定而非禁止核定；三十日为法定期间，其起算由外部核定，模型不臆断日历计算。"
     externalFacts := ["案件是否属情形复杂", "保险合同是否另有关于核定期限的约定"] },
   fun complexCase noOtherAgreement => complexCase.and noOtherAgreement⟩

theorem thirtyDayAssessment_established_iff (a b : FactStatus) :
    thirtyDayAssessment.expected a b = a.and b := by cases a <;> cases b <;> decide

theorem thirtyDayAssessment_butForBlocks :
    thirtyDayAssessment.expected .established .negated = .negated := by decide

theorem thirtyDayAssessment_unknown_stays :
    thirtyDayAssessment.expected .undetermined .established = .undetermined := by decide

/-- 第23条第一款：核定结果通知为独立羁束义务分支。 -/
@[legal_model] def assessmentResultNotice : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt23p1Notice
     methods := [.literal]
     conclusion := "保险人应当将核定结果通知被保险人或者受益人。"
     scopeNote := "与第24条拒赔通知（三日并说明理由）为不同义务分支，不合并；事实未定保持未定。"
     externalFacts := ["核定结果是否已作出并通知"] },
   fun assessmentMade => assessmentMade⟩

theorem assessmentResultNotice_identity (a : FactStatus) :
    assessmentResultNotice.expected a = a := by rfl

/-- 第23条第一款：属于保险责任且达成协议后十日内赔付。 -/
@[legal_model] def paymentWithinTenDays : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt23p1TenDays
     methods := [.literal]
     conclusion := "对属于保险责任的，在与被保险人或者受益人达成赔偿或者给付保险金的协议后十日内，履行赔付义务；属于保险责任与达成协议均为必要条件。"
     scopeNote := "十日期间自达成协议起算，由外部核定，不臆断日历计算；与约定期限、第25条先予支付为不同分支。"
     externalFacts := ["是否属于保险责任", "是否已与被保险人或者受益人达成赔偿或者给付保险金协议"] },
   fun covered agreementReached => covered.and agreementReached⟩

theorem paymentWithinTenDays_established_iff (a b : FactStatus) :
    paymentWithinTenDays.expected a b = a.and b := by cases a <;> cases b <;> decide

theorem paymentWithinTenDays_agreement_required :
    paymentWithinTenDays.expected .established .negated = .negated := by decide

theorem paymentWithinTenDays_unknown_stays :
    paymentWithinTenDays.expected .undetermined .established = .undetermined := by decide

/-- 第23条第一款：合同约定期限时按约定履行赔付义务。 -/
@[legal_model] def contractualPaymentTerm : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt23p1AgreedTerm
     methods := [.literal]
     conclusion := "保险合同对赔偿或者给付保险金的期限有约定的，保险人应当按照约定履行赔付义务。"
     scopeNote := "与第一款三十日核定但书中的『合同另有约定』为同一合同自治线索但不同效果分支，不合并为同一布尔变量；约定内容由外部核定。"
     externalFacts := ["保险合同是否约定赔偿或者给付保险金的期限及其内容"] },
   fun termAgreed => termAgreed⟩

theorem contractualPaymentTerm_identity (a : FactStatus) :
    contractualPaymentTerm.expected a = a := by rfl

/-- 第23条第二款：未及时履行前款义务须另行赔偿因此受到的损失。 -/
@[legal_model] def delayLossCompensation : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt23p2
     methods := [.literal]
     conclusion := "保险人未及时履行前款规定义务的，除支付保险金外，应当赔偿被保险人或者受益人因此受到的损失。"
     scopeNote := "以『未及时履行』为触发的附加赔偿义务，不与保险金支付义务混同；损失数额与因果关系由外部核定，模型不臆造金额。"
     externalFacts := ["保险人是否未及时履行前款规定义务", "被保险人或者受益人因此受到的损失"] },
   fun delayOccurred => delayOccurred⟩

theorem delayLossCompensation_identity (a : FactStatus) :
    delayLossCompensation.expected a = a := by rfl

/-- 第23条第三款：不得非法干预赔付义务、不得限制取得保险金权利的禁止。 -/
@[legal_model] def noIllegalInterference : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt23p3
     methods := [.literal]
     conclusion := "任何单位和个人不得非法干预保险人履行赔付义务，也不得限制被保险人或者受益人取得保险金的权利；以非法干预或者限制事实成立为触发。"
     scopeNote := "禁止规范建模为以被禁止事实成立为触发的恒等映射（established 事实→established 禁止成立），严禁取反导致『无干预事实反而禁止成立』的语义倒置；干预主体『任何单位和个人』与受保护权利主体分列。"
     externalFacts := ["是否存在非法干预保险人履行赔付义务或者限制取得保险金权利的事实"] },
   fun interferenceEstablished => interferenceEstablished⟩

theorem noIllegalInterference_identity (a : FactStatus) :
    noIllegalInterference.expected a = a := by rfl

theorem noIllegalInterference_unknown_stays :
    noIllegalInterference.expected .undetermined = .undetermined := by decide

-- ============ 第24条 拒赔通知三日并说明理由 ============

@[legal_source] def srcArt24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 24, "1"⟩
  quotation := "保险人依照本法第二十三条的规定作出核定后，对不属于保险责任的，应当自作出核定之日起三日内向被保险人或者受益人发出拒绝赔偿或者拒绝给付保险金通知书，并说明理由。"

/-- 第24条：拒赔通知以已核定且不属于保险责任为必要条件。 -/
@[legal_model] def refusalNoticeDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt24p1
     methods := [.literal, .systematic]
     conclusion := "依照第23条作出核定后，对不属于保险责任的，应当自作出核定之日起三日内发出拒绝赔偿或者拒绝给付保险金通知书并说明理由；已核定与不属于保险责任均为必要条件。"
     scopeNote := "三日期间起算（作出核定之日）与说明理由内容由外部核定，模型不臆断日历计算或理由内容；与第23条核定结果通知为不同义务分支。"
     supporting := [⟨srcArt23p1, .relatedProvision, "第23条规定核定义务，本条以『依照本法第二十三条的规定作出核定后』为前提。"⟩]
     externalFacts := ["是否已依照第23条作出核定", "是否不属于保险责任", "作出核定之日与三日期间"] },
   fun assessed notCovered => assessed.and notCovered⟩

theorem refusalNoticeDuty_established_iff (a b : FactStatus) :
    refusalNoticeDuty.expected a b = a.and b := by cases a <;> cases b <;> decide

theorem refusalNoticeDuty_notCovered_required :
    refusalNoticeDuty.expected .established .negated = .negated := by decide

theorem refusalNoticeDuty_unknown_stays :
    refusalNoticeDuty.expected .undetermined .established = .undetermined := by decide

-- ============ 第25条 六十日不能确定时先予支付与最终差额 ============

@[legal_source] def srcArt25p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 25, "1"⟩
  quotation := "保险人自收到赔偿或者给付保险金的请求和有关证明、资料之日起六十日内，对其赔偿或者给付保险金的数额不能确定的，应当根据已有证明和资料可以确定的数额先予支付；"

@[legal_source] def srcArt25p1Balance : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 25, "1"⟩
  quotation := "保险人最终确定赔偿或者给付保险金的数额后，应当支付相应的差额。"

/-- 第25条前段：先予支付以六十日内且数额不能确定为必要条件。 -/
@[legal_model] def advancePaymentDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt25p1
     methods := [.literal]
     conclusion := "自收到请求和有关证明、资料之日起六十日内，赔偿或者给付保险金的数额不能确定的，应当根据已有证明和资料可以确定的数额先予支付；六十日内与数额不能确定均为必要条件。"
     scopeNote := "『可以确定的数额』与六十日起算由外部核定，模型不臆造金额或日历计算；与第23条达成协议后十日内赔付、第25条后段差额支付为不同分支。"
     externalFacts := ["是否自收到请求和有关证明、资料之日起六十日内", "赔偿或者给付保险金的数额是否不能确定", "已有证明和资料可以确定的数额"] },
   fun withinSixty undeterminable => withinSixty.and undeterminable⟩

theorem advancePaymentDuty_established_iff (a b : FactStatus) :
    advancePaymentDuty.expected a b = a.and b := by cases a <;> cases b <;> decide

theorem advancePaymentDuty_undeterminable_required :
    advancePaymentDuty.expected .established .negated = .negated := by decide

theorem advancePaymentDuty_unknown_stays :
    advancePaymentDuty.expected .undetermined .established = .undetermined := by decide

/-- 第25条后段：最终确定数额后支付相应差额。 -/
@[legal_model] def balancePaymentDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt25p1Balance
     methods := [.literal]
     conclusion := "保险人最终确定赔偿或者给付保险金的数额后，应当支付相应的差额。"
     scopeNote := "以最终确定数额为触发的羁束义务；差额数额由外部核定，模型不臆造金额；先予支付已付部分不重复计入。"
     externalFacts := ["赔偿或者给付保险金的数额是否已最终确定", "相应差额"] },
   fun amountFinallyDetermined => amountFinallyDetermined⟩

theorem balancePaymentDuty_identity (a : FactStatus) :
    balancePaymentDuty.expected a = a := by rfl

-- ============ 第26条 非人寿二年／人寿五年诉讼时效（术语相对性分列） ============

@[legal_source] def srcArt26p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 26, "1"⟩
  quotation := "人寿保险以外的其他保险的被保险人或者受益人，向保险人请求赔偿或者给付保险金的诉讼时效期间为二年，自其知道或者应当知道保险事故发生之日起计算。"

@[legal_source] def srcArt26p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 26, "2"⟩
  quotation := "人寿保险的被保险人或者受益人向保险人请求给付保险金的诉讼时效期间为五年，自其知道或者应当知道保险事故发生之日起计算。"

/-- 第26条第一款：非人寿保险适用二年诉讼时效。 -/
@[legal_model] def nonLifeLimitation : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt26p1
     methods := [.literal, .systematic]
     conclusion := "人寿保险以外的其他保险的被保险人或者受益人请求赔偿或者给付保险金的诉讼时效期间为二年。"
     scopeNote := "与第二款人寿保险五年时效为互斥的两类法定期限（术语相对性），分列建模，不合并为单一时效变量；起算点『知道或者应当知道保险事故发生之日』由外部核定，模型不臆断日历计算。"
     externalFacts := ["保险是否属人寿保险以外的其他保险", "知道或者应当知道保险事故发生之日"] },
   fun nonLifeInsurance => nonLifeInsurance⟩

theorem nonLifeLimitation_identity (a : FactStatus) :
    nonLifeLimitation.expected a = a := by rfl

theorem nonLifeLimitation_unknown_stays :
    nonLifeLimitation.expected .undetermined = .undetermined := by decide

/-- 第26条第二款：人寿保险适用五年诉讼时效。 -/
@[legal_model] def lifeLimitation : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt26p2
     methods := [.literal, .systematic]
     conclusion := "人寿保险的被保险人或者受益人请求给付保险金的诉讼时效期间为五年。"
     scopeNote := "仅规制『人寿保险』，与第一款『人寿保险以外的其他保险』外延互斥；起算点由外部核定，不臆断日历计算；两个模型并列，不互相取反。"
     supporting := [⟨srcArt26p1, .relatedProvision, "第一款给出人寿保险以外其他保险的二年时效，第二款给出人寿保险的五年时效。"⟩]
     externalFacts := ["保险是否属人寿保险", "知道或者应当知道保险事故发生之日"] },
   fun lifeInsurance => lifeInsurance⟩

theorem lifeLimitation_identity (a : FactStatus) :
    lifeLimitation.expected a = a := by rfl

theorem lifeLimitation_unknown_stays :
    lifeLimitation.expected .undetermined = .undetermined := by decide

-- ============ 第27条 保险欺诈四类后果 ============

@[legal_source] def srcArt27p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 27, "1"⟩
  quotation := "未发生保险事故，被保险人或者受益人谎称发生了保险事故，向保险人提出赔偿或者给付保险金请求的，保险人有权解除合同，并不退还保险费。"

@[legal_source] def srcArt27p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 27, "2"⟩
  quotation := "投保人、被保险人故意制造保险事故的，保险人有权解除合同，不承担赔偿或者给付保险金的责任；除本法第四十三条规定外，不退还保险费。"

@[legal_source] def srcArt27p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 27, "3"⟩
  quotation := "保险事故发生后，投保人、被保险人或者受益人以伪造、变造的有关证明、资料或者其他证据，编造虚假的事故原因或者夸大损失程度的，保险人对其虚报的部分不承担赔偿或者给付保险金的责任。"

@[legal_source] def srcArt27p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 27, "4"⟩
  quotation := "投保人、被保险人或者受益人有前三款规定行为之一，致使保险人支付保险金或者支出费用的，应当退回或者赔偿。"

/-- 第27条第一款：谎称事故解除权以未发生事故且谎称提出请求为必要条件。 -/
@[legal_model] def falseClaimTermination : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt27p1
     methods := [.literal]
     conclusion := "未发生保险事故，被保险人或者受益人谎称发生事故并提出请求时，保险人有权解除合同，并不退还保险费；未发生事故与谎称提出请求均为必要条件。"
     scopeNote := "『有权』为裁量授权，非羁束义务，不编码为『应当解除』；不退还保险费为解除后的效果，由外部核定是否已解除；与第27条第二款故意制造事故为不同触发事实。"
     externalFacts := ["是否未发生保险事故", "被保险人或者受益人是否谎称发生事故并提出赔偿或者给付保险金请求"] },
   fun noAccident falseClaimMade => noAccident.and falseClaimMade⟩

theorem falseClaimTermination_established_iff (a b : FactStatus) :
    falseClaimTermination.expected a b = a.and b := by cases a <;> cases b <;> decide

theorem falseClaimTermination_noAccident_required :
    falseClaimTermination.expected .negated .established = .negated := by decide

theorem falseClaimTermination_unknown_stays :
    falseClaimTermination.expected .undetermined .established = .undetermined := by decide

/-- 第27条第二款：故意制造事故的解除权与不承担责任，含第43条例外。 -/
@[legal_model] def intentionalLossTermination : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt27p2
     methods := [.literal, .systematic]
     conclusion := "投保人、被保险人故意制造保险事故的，保险人有权解除合同，不承担赔偿或者给付保险金的责任；除本法第四十三条规定外，不退还保险费。"
     scopeNote := "『有权』为裁量授权；『除本法第四十三条规定外』为不退还保险费的例外，不得静默删除，是否落入第43条由外部核定；不承担责任与不退还保险费分列，不与第一款谎称事故合并。"
     externalFacts := ["投保人、被保险人是否故意制造保险事故", "是否属本法第四十三条规定的情形"] },
   fun intentionalLoss => intentionalLoss⟩

theorem intentionalLossTermination_identity (a : FactStatus) :
    intentionalLossTermination.expected a = a := by rfl

/-- 第27条第三款：仅对虚报部分不承担赔付责任。 -/
@[legal_model] def exaggeratedPartExemption : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt27p3
     methods := [.literal]
     conclusion := "以伪造、变造的证明资料或者其他证据编造虚假事故原因或者夸大损失程度的，保险人对其虚报的部分不承担赔偿或者给付保险金的责任。"
     scopeNote := "『对其虚报的部分』为范围限定，不得扩张为全部免责；真实部分仍依合同与第23条核定义务处理；虚报部分由外部核定，模型不臆造金额。"
     externalFacts := ["是否存在伪造、变造证明资料或者编造虚假事故原因、夸大损失程度的事实", "虚报的部分"] },
   fun exaggeratedPart => exaggeratedPart⟩

theorem exaggeratedPartExemption_identity (a : FactStatus) :
    exaggeratedPartExemption.expected a = a := by rfl

/-- 第27条第四款：退回或赔偿须以有前三款行为且致保险人支付或支出费用为必要条件。 -/
@[legal_model] def fraudRefundDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt27p4
     methods := [.literal]
     conclusion := "有前三款规定行为之一，致使保险人支付保险金或者支出费用的，应当退回或者赔偿；行为与致支付或支出费用均为必要条件。"
     scopeNote := "『有前三款规定行为之一』为析取性列举但由外部核定，不自动从本条取得结论；因果关系与退回或赔偿数额由外部核定；事实未定保持未定（negated 主导、fail-closed）。"
     externalFacts := ["是否存在前三款规定行为之一", "是否因此致使保险人支付保险金或者支出费用"] },
   fun fraudAct causedPayment => fraudAct.and causedPayment⟩

theorem fraudRefundDuty_established_iff (a b : FactStatus) :
    fraudRefundDuty.expected a b = a.and b := by cases a <;> cases b <;> decide

theorem fraudRefundDuty_causation_required :
    fraudRefundDuty.expected .established .negated = .negated := by decide

-- ============ 第28条 再保险定义与分出人书面告知 ============

@[legal_source] def srcArt28p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 28, "1"⟩
  quotation := "保险人将其承担的保险业务，以分保形式部分转移给其他保险人的，为再保险。"

@[legal_source] def srcArt28p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 28, "2"⟩
  quotation := "应再保险接受人的要求，再保险分出人应当将其自负责任及原保险的有关情况书面告知再保险接受人。"

/-- 第28条第一款：再保险定义限于以分保形式部分转移。 -/
@[legal_model] def reinsuranceDefinition : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt28p1
     methods := [.literal]
     conclusion := "保险人将其承担的保险业务以分保形式部分转移给其他保险人的，为再保险。"
     scopeNote := "限于『部分转移』，不扩张到全部转移或原保险合同本身；是否以分保形式部分转移由外部核定，未定保持未定；定义限定于本法再保险语境。"
     externalFacts := ["保险人是否将其承担的保险业务以分保形式部分转移给其他保险人"] },
   fun partialCession => partialCession⟩

theorem reinsuranceDefinition_identity (a : FactStatus) :
    reinsuranceDefinition.expected a = a := by rfl

/-- 第28条第二款：应再保险接受人要求，分出人负书面告知义务。 -/
@[legal_model] def cedantDisclosureDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt28p2
     methods := [.literal]
     conclusion := "应再保险接受人的要求，再保险分出人应当将其自负责任及原保险的有关情况书面告知再保险接受人。"
     scopeNote := "以『应再保险接受人的要求』为触发的羁束义务（应当），非自动发生；告知主体为分出人、相对人为再保险接受人、方式为书面，主体相对性不与第29条三款禁止混用。"
     externalFacts := ["再保险接受人是否提出要求", "自负责任及原保险的有关情况是否已书面告知"] },
   fun reinsurerRequest => reinsurerRequest⟩

theorem cedantDisclosureDuty_identity (a : FactStatus) :
    cedantDisclosureDuty.expected a = a := by rfl

theorem cedantDisclosureDuty_unknown_stays :
    cedantDisclosureDuty.expected .undetermined = .undetermined := by decide

-- ============ 第29条 再保险三层独立性禁止 ============

@[legal_source] def srcArt29p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 29, "1"⟩
  quotation := "再保险接受人不得向原保险的投保人要求支付保险费。"

@[legal_source] def srcArt29p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 29, "2"⟩
  quotation := "原保险的被保险人或者受益人不得向再保险接受人提出赔偿或者给付保险金的请求。"

@[legal_source] def srcArt29p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 29, "3"⟩
  quotation := "再保险分出人不得以再保险接受人未履行再保险责任为由，拒绝履行或者迟延履行其原保险责任。"

/-- 第29条第一款：再保险接受人不得向原投保人索费的禁止。 -/
@[legal_model] def reinsurerNoPremiumClaim : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29p1
     methods := [.literal]
     conclusion := "再保险接受人不得向原保险的投保人要求支付保险费。"
     scopeNote := "禁止规范以被禁止的索费事实成立为触发的恒等映射，严禁取反；与第29条第二款（原被保险人受益人不得向再保险接受人索赔）、第三款（分出人不得拒履原保险责任）为三个方向不同的独立性禁止，不合并为单一布尔变量。"
     externalFacts := ["再保险接受人是否向原保险的投保人要求支付保险费"] },
   fun premiumClaimOnPolicyholder => premiumClaimOnPolicyholder⟩

theorem reinsurerNoPremiumClaim_identity (a : FactStatus) :
    reinsurerNoPremiumClaim.expected a = a := by rfl

/-- 第29条第二款：原被保险人受益人不得向再保险接受人索赔的禁止。 -/
@[legal_model] def originalInsuredNoReinsurerClaim : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29p2
     methods := [.literal]
     conclusion := "原保险的被保险人或者受益人不得向再保险接受人提出赔偿或者给付保险金的请求。"
     scopeNote := "禁止恒等映射；请求方向为原被保险人／受益人→再保险接受人，与第一款索费方向、第三款分出人抗辩方向均不同（法律术语相对性）。"
     externalFacts := ["原保险的被保险人或者受益人是否向再保险接受人提出赔偿或者给付保险金请求"] },
   fun claimOnReinsurer => claimOnReinsurer⟩

theorem originalInsuredNoReinsurerClaim_identity (a : FactStatus) :
    originalInsuredNoReinsurerClaim.expected a = a := by rfl

/-- 第29条第三款：分出人不得以再保险接受人未履责为由拒绝或迟延履行原保险责任。 -/
@[legal_model] def cedantNoRefusalByReinsurerDefault : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt29p3
     methods := [.literal]
     conclusion := "再保险分出人不得以再保险接受人未履行再保险责任为由，拒绝履行或者迟延履行其原保险责任。"
     scopeNote := "禁止恒等映射；『以再保险接受人未履行再保险责任为由』为特定抗辩理由，不扩张为一切抗辩；原保险责任仍独立存在，与第23条核定义务衔接但不合并。"
     supporting := [⟨srcArt23p1, .relatedProvision, "第23条规定保险人对原保险请求及时核定的义务，本条禁止分出人以再保险接受人未履责为由拒绝或迟延履行。"⟩]
     externalFacts := ["再保险接受人是否未履行再保险责任", "分出人是否以此为由拒绝履行或者迟延履行其原保险责任"] },
   fun refusalByReinsurerDefault => refusalByReinsurerDefault⟩

theorem cedantNoRefusalByReinsurerDefault_identity (a : FactStatus) :
    cedantNoRefusalByReinsurerDefault.expected a = a := by rfl

theorem cedantNoRefusal_unknown_stays :
    cedantNoRefusalByReinsurerDefault.expected .undetermined = .undetermined := by decide

-- ============ 第30条 格式条款通常理解解释与不利解释门控 ============

@[legal_source] def srcArt30p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 30, "1"⟩
  quotation := "采用保险人提供的格式条款订立的保险合同，保险人与投保人、被保险人或者受益人对合同条款有争议的，应当按照通常理解予以解释。对合同条款有两种以上解释的，人民法院或者仲裁机构应当作出有利于被保险人和受益人的解释。"

/-- 第30条前段：格式条款且有争议时按通常理解解释。 -/
@[legal_model] def ordinaryUnderstanding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p1
     methods := [.literal, .systematic]
     conclusion := "采用保险人提供的格式条款订立的保险合同，对合同条款有争议的，应当按照通常理解予以解释；采用格式条款与存在争议均为必要条件。"
     scopeNote := "限于『保险人提供的格式条款』，不扩张到投保人自拟条款或经协商条款；解释方法为通常理解，不自动跳至不利解释；解释主体为人民法院或者仲裁机构，模型不臆断具体解释内容。"
     externalFacts := ["保险合同是否采用保险人提供的格式条款订立", "保险人与投保人、被保险人或者受益人对合同条款是否有争议"] },
   fun standardTerms dispute => standardTerms.and dispute⟩

theorem ordinaryUnderstanding_established_iff (a b : FactStatus) :
    ordinaryUnderstanding.expected a b = a.and b := by cases a <;> cases b <;> decide

theorem ordinaryUnderstanding_dispute_required :
    ordinaryUnderstanding.expected .established .negated = .negated := by decide

/-- 第30条后段：两种以上解释为不利解释规则的单独门控。 -/
@[legal_model] def favorableInterpretation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt30p1
     methods := [.literal, .systematic, .purposive]
     conclusion := "对合同条款有两种以上解释的，人民法院或者仲裁机构应当作出有利于被保险人和受益人的解释；以有两种以上解释为门控，且以前段格式条款争议前提成立为必要条件。"
     scopeNote := "两种以上解释未成立或未核定时保持未定，不越级给出有利解释，也不编码为『不得作有利解释』；不利解释为第二层规则，须先经通常理解，不得跳过前段前提。"
     externalFacts := ["对合同条款是否有两种以上解释", "前段格式条款与争议前提是否成立"] },
   fun multipleReadings standardTermsDispute =>
     match multipleReadings with
     | .established => standardTermsDispute
     | .negated => .undetermined
     | .undetermined => .undetermined⟩

theorem favorableInterpretation_established :
    favorableInterpretation.expected .established .established = .established := by decide

theorem favorableInterpretation_singleReading_stays :
    favorableInterpretation.expected .negated .established = .undetermined := by decide

theorem favorableInterpretation_unknown_stays :
    favorableInterpretation.expected .undetermined .established = .undetermined := by decide

theorem favorableInterpretation_prerequisite_required :
    favorableInterpretation.expected .established .negated = .negated := by decide

-- ============ 第31条 保险利益明列、同意视为与订立时无利益合同无效 ============

@[legal_source] def srcArt31p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 31, "1"⟩
  quotation := "投保人对下列人员具有保险利益：（一）本人；（二）配偶、子女、父母；（三）前项以外与投保人有抚养、赡养或者扶养关系的家庭其他成员、近亲属；（四）与投保人有劳动关系的劳动者。"

@[legal_source] def srcArt31p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 31, "2"⟩
  quotation := "除前款规定外，被保险人同意投保人为其订立合同的，视为投保人对被保险人具有保险利益。"

@[legal_source] def srcArt31p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_010", "2015-04-24", 31, "3"⟩
  quotation := "订立合同时，投保人对被保险人不具有保险利益的，合同无效。"

/-- 第31条第一款：四类人员为法定明列，是否属明列范围由外部核定。 -/
@[legal_model] def insurableInterestEnumeration : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt31p1
     methods := [.literal]
     conclusion := "投保人对本人、配偶子女父母、有抚养赡养或者扶养关系的家庭其他成员近亲属、有劳动关系的劳动者四类人员具有保险利益；具体人员是否属明列范围由外部核定。"
     scopeNote := "四项为法定明列穷尽列举，不因『家庭其他成员、近亲属』用语自动扩张为开放兜底，也不虚构第五类词项；与第二款『同意视为』为并列的两条取得路径，不合并为单一谓词。"
     externalFacts := ["具体被保险人与投保人的关系是否已核定属四类明列人员之一"] },
   fun enumeratedPerson => enumeratedPerson⟩

theorem insurableInterestEnumeration_identity (a : FactStatus) :
    insurableInterestEnumeration.expected a = a := by rfl

/-- 第31条第二款：被保险人同意订立合同视为具有保险利益。 -/
@[legal_model] def consentDeemedInterest : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt31p2
     methods := [.literal]
     conclusion := "除前款规定外，被保险人同意投保人为其订立合同的，视为投保人对被保险人具有保险利益。"
     scopeNote := "『视为』为法律拟制，与第一款明列人员并列，不互相取反；是否同意由外部核定，未定保持未定；定义限定于本法保险利益，不与第12条财产保险的保险利益时点混用。"
     supporting := [⟨srcArt31p1, .relatedProvision, "第一款明列四类人员，第二款以『除前款规定外』另设被保险人同意的拟制路径。"⟩]
     externalFacts := ["被保险人是否同意投保人为其订立合同"] },
   fun insuredConsent => insuredConsent⟩

theorem consentDeemedInterest_identity (a : FactStatus) :
    consentDeemedInterest.expected a = a := by rfl

/-- 第31条第三款：订立合同时无保险利益则合同无效。 -/
@[legal_model] def noInterestVoidContract : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt31p3
     methods := [.literal, .systematic]
     conclusion := "订立合同时，投保人对被保险人不具有保险利益的，合同无效。"
     scopeNote := "以『订立合同时』不具有保险利益为触发的效力效果，不编码为『具有保险利益』的肯定义务；时点与保险利益有无由外部核定；与第12条财产保险『保险事故发生时』时点不同（术语相对性），分列建模。"
     supporting := [⟨srcArt31p1, .relatedProvision, "第一款与第二款给出人身保险保险利益的两条取得路径，第三款据此规定订立合同时不具有保险利益的效果。"⟩]
     externalFacts := ["订立合同时投保人对被保险人是否具有保险利益"] },
   fun noInterestAtFormation => noInterestAtFormation⟩

theorem noInterestVoidContract_identity (a : FactStatus) :
    noInterestVoidContract.expected a = a := by rfl

theorem noInterestVoidContract_unknown_stays :
    noInterestVoidContract.expected .undetermined = .undetermined := by decide

end CnLaw.Semantics.CivilCommercial.Insurance.ClaimsAndReinsurance
