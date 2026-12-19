import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国治安管理处罚法》第117至122条 · 听证、办理期限、当场处罚、救济与拘留执行

2025年修订、2026年1月1日起施行文本（版本键
2026-01-01），全法共144条。原文逐字核对仓库固定
镜像的逐条规范层（CnLawNational.N.Administrative.S046）。
在审专题第1至11、24条、第12至23、25条、第26、
28至35条、第36至46条、第47至60条、第61至74条、
第75至89条、第90至95条、第102至107条与第111至
116条、既有登记第27条、传唤询问专题（第96至101、
108至110条）与条号转致专题不触碰；本专题接续其
未覆盖的第117至122条。

本专题只核第四章处罚程序第117至122条：第117条
听证告知、举行、不公开与不得加重；第118条办理
期限、延长与不计入期间；第119条当场处罚许可；
第120条当场处罚程序、决定书载明、一名警察决定
与备案；第121条行政复议与行政诉讼救济；第122条
拘留送执行、期满解除与异地执行。

第117、118、120、122条部分引文分属镜像规范层
多项规范、逐句子串拼合，均在范围说明中写明。
并列主体、情形与处置逐项独立入参；合取与析取为
强克莱尼语义，任一析取分支确立时析取即确立，未定
只在可能影响结果时传播、不塌陷为否定、也不污染
无关结论。结论字段依次为第一至第四项处置触发
状态，未设该处置者记为否定；否定只表示本条该项
处置未触发，不表示其他条文无相应义务或者权利，
见各模型范围说明。罚款金额以整数分计，四千元为
400000分、五百元为50000分，含本数边界逐项断言；
三十日、二十四小时为条文直写期限，不另行近似。
-/

namespace CnLaw.Semantics.Administrative.PublicSecurityPenalty.HearingDeadlineOnsiteRemedy
open CnLaw CnLaw.Organization

/-- 程序处置结论：第一至第四项处置触发状态；未设该处置者记为否定。 -/
@[legal_model] structure ProcedureOutcome where
  first : FactStatus
  second : FactStatus
  third : FactStatus
  fourth : FactStatus
  deriving DecidableEq, Repr


@[legal_model] def article117Paragraph1 :
    LegalModel (FactStatus → Nat → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 117, "1"⟩, "公安机关作出吊销许可证件、处四千元以上罚款的治安管理处罚决定或者采取责令停业整顿措施前，应当告知违反治安管理行为人有权要求举行听证；违反治安管理行为人要求听证的，公安机关应当及时依法举行听证。"⟩
     methods := [.literal]
     conclusion := "公安机关作出吊销许可证件、处四千元以上罚款的治安管理处罚决定或者采取责令停业整顿措施前，应当告知违反治安管理行为人有权要求举行听证；违反治安管理行为人要求听证的，公安机关应当及时依法举行听证。"
     scopeNote := "只核第117条第1款两项处置：告知有权要求举行听证以吊销许可证件、四千元以上罚款、责令停业整顿三类情形逐项独立入参、任一确立即触发，罚款以整数分计、四千元即400000分、含本数；及时依法举行听证另以违反治安管理行为人要求听证为条件，未要求时否定只表示本款听证义务未触发。引文两句分属镜像规范层两项规范、逐句子串拼合。及时的时限认定待法学复核。"
     externalFacts := ["是否作出吊销许可证件的治安管理处罚决定", "拟处罚款金额（整数分）", "是否采取责令停业整顿措施", "违反治安管理行为人是否要求听证"] },
   fun revokeLicense fineCents suspendBusiness hearingRequested => ⟨(revokeLicense.or ((if 400000 ≤ fineCents then FactStatus.established else FactStatus.negated).or suspendBusiness)), ((revokeLicense.or ((if 400000 ≤ fineCents then FactStatus.established else FactStatus.negated).or suspendBusiness)).and hearingRequested), .negated, .negated⟩⟩

theorem article117Paragraph1_established :
    article117Paragraph1.expected .negated 400000 .undetermined .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article117Paragraph1.expected .negated 399999 .negated .established = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article117Paragraph1.expected .undetermined 0 .undetermined .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ := by
  decide

theorem article117Paragraph1_gates :
    (article117Paragraph1.expected .undetermined 0 .undetermined .undetermined).first = .undetermined ∧
    (article117Paragraph1.expected .negated 0 .negated .negated).first = .negated := by
  decide

theorem article117Paragraph1_characterization (revokeLicense : FactStatus) (fineCents : Nat) (suspendBusiness : FactStatus) (hearingRequested : FactStatus) :
    (article117Paragraph1.expected revokeLicense fineCents suspendBusiness hearingRequested).first = (revokeLicense.or ((if 400000 ≤ fineCents then FactStatus.established else FactStatus.negated).or suspendBusiness)) ∧
    (article117Paragraph1.expected revokeLicense fineCents suspendBusiness hearingRequested).second = ((revokeLicense.or ((if 400000 ≤ fineCents then FactStatus.established else FactStatus.negated).or suspendBusiness)).and hearingRequested) :=
  ⟨rfl, rfl⟩

@[legal_model] def article117Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 117, "2"⟩, "对依照本法第二十三条第二款规定可能执行行政拘留的未成年人，公安机关应当告知未成年人和其监护人有权要求举行听证；未成年人和其监护人要求听证的，公安机关应当及时依法举行听证。对未成年人案件的听证不公开举行。"⟩
     methods := [.literal]
     conclusion := "对依照本法第二十三条第二款规定可能执行行政拘留的未成年人，公安机关应当告知未成年人和其监护人有权要求举行听证；未成年人和其监护人要求听证的，公安机关应当及时依法举行听证；对未成年人案件的听证不公开举行。"
     scopeNote := "只核第117条第2款三项处置：告知未成年人和其监护人有权要求举行听证以依照本法第二十三条第二款规定可能执行行政拘留的未成年人为门控，该转致情形为带条款限定的外部事实；及时依法举行听证另以未成年人和其监护人要求听证为条件；不公开举行以未成年人案件且本款听证已触发为条件。引文三句分属镜像规范层三项规范、逐句子串拼合。"
     externalFacts := ["是否为依照本法第二十三条第二款规定可能执行行政拘留的未成年人", "未成年人和其监护人是否要求听证", "是否为未成年人案件"] },
   fun minorMayBeDetained hearingRequested minorCase => ⟨minorMayBeDetained, (minorMayBeDetained.and hearingRequested), (minorCase.and (minorMayBeDetained.and hearingRequested)), .negated⟩⟩

theorem article117Paragraph2_established :
    article117Paragraph2.expected .established .undetermined .established = ⟨.established, .undetermined, .undetermined, .negated⟩ ∧
    article117Paragraph2.expected .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article117Paragraph2_gates :
    (article117Paragraph2.expected .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article117Paragraph2.expected .negated .negated .negated).first = .negated := by
  decide

theorem article117Paragraph2_characterization (minorMayBeDetained : FactStatus) (hearingRequested : FactStatus) (minorCase : FactStatus) :
    (article117Paragraph2.expected minorMayBeDetained hearingRequested minorCase).first = minorMayBeDetained ∧
    (article117Paragraph2.expected minorMayBeDetained hearingRequested minorCase).second = (minorMayBeDetained.and hearingRequested) ∧
    (article117Paragraph2.expected minorMayBeDetained hearingRequested minorCase).third = (minorCase.and (minorMayBeDetained.and hearingRequested)) :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article117Paragraph3 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 117, "3"⟩, "前两款规定以外的案情复杂或者具有重大社会影响的案件，违反治安管理行为人要求听证，公安机关认为必要的，应当及时依法举行听证。"⟩
     methods := [.literal]
     conclusion := "前两款规定以外的案情复杂或者具有重大社会影响的案件，违反治安管理行为人要求听证，公安机关认为必要的，应当及时依法举行听证。"
     scopeNote := "只核第117条第3款及时依法举行听证：以前两款规定以外为前提，案情复杂与具有重大社会影响逐项独立入参、任一确立，并合取违反治安管理行为人要求听证与公安机关认为必要；任一合取项未定而其余确立时听证项未定，不塌陷为否定。案情复杂与重大社会影响的认定待法学复核。"
     externalFacts := ["是否为前两款规定以外的案件", "案情是否复杂", "是否具有重大社会影响", "违反治安管理行为人是否要求听证", "公安机关是否认为必要"] },
   fun outsideFirstTwo complexCase majorSocialImpact hearingRequested organDeemsNecessary => ⟨(outsideFirstTwo.and ((complexCase.or majorSocialImpact).and (hearingRequested.and organDeemsNecessary))), .negated, .negated, .negated⟩⟩

theorem article117Paragraph3_established :
    article117Paragraph3.expected .established .undetermined .established .established .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article117Paragraph3.expected .established .negated .negated .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article117Paragraph3_gates :
    (article117Paragraph3.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article117Paragraph3.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article117Paragraph3_characterization (outsideFirstTwo : FactStatus) (complexCase : FactStatus) (majorSocialImpact : FactStatus) (hearingRequested : FactStatus) (organDeemsNecessary : FactStatus) :
    (article117Paragraph3.expected outsideFirstTwo complexCase majorSocialImpact hearingRequested organDeemsNecessary).first = (outsideFirstTwo.and ((complexCase.or majorSocialImpact).and (hearingRequested.and organDeemsNecessary))) :=
  rfl

@[legal_model] def article117Paragraph4 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 117, "4"⟩, "公安机关不得因违反治安管理行为人要求听证而加重其处罚。"⟩
     methods := [.literal]
     conclusion := "公安机关不得因违反治安管理行为人要求听证而加重其处罚。"
     scopeNote := "只核第117条第4款禁止：以违反治安管理行为人要求听证为门控，不得因之加重处罚；要求听证未定时禁止项未定，不塌陷为否定。"
     externalFacts := ["违反治安管理行为人是否要求听证"] },
   fun hearingRequested => ⟨hearingRequested, .negated, .negated, .negated⟩⟩

theorem article117Paragraph4_established :
    article117Paragraph4.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article117Paragraph4.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article117Paragraph4_gates :
    (article117Paragraph4.expected .undetermined).first = .undetermined ∧
    (article117Paragraph4.expected .negated).first = .negated := by
  decide

theorem article117Paragraph4_characterization (hearingRequested : FactStatus) :
    (article117Paragraph4.expected hearingRequested).first = hearingRequested :=
  rfl

@[legal_model] def article118Paragraph1 :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 118, "1"⟩, "公安机关办理治安案件的期限，自立案之日起不得超过三十日；案情重大、复杂的，经上一级公安机关批准，可以延长三十日。期限延长以二次为限。公安派出所办理的案件需要延长期限的，由所属公安机关批准。"⟩
     methods := [.literal]
     conclusion := "公安机关办理治安案件的期限，自立案之日起不得超过三十日；案情重大、复杂的，经上一级公安机关批准，可以延长三十日，期限延长以二次为限；公安派出所办理的案件需要延长期限的，由所属公安机关批准。"
     scopeNote := "只核第118条第1款三项处置：三十日期限以治安案件已立案为门控，三十日为条文直写期限、不另设计算；延长三十日以案情重大、复杂且经上一级公安机关批准且已延长期限次数未满二次为合取条件，次数为自然数、已延长二次时不得再延长；公安派出所案件延长期限由所属公安机关批准以派出所办理且需要延长期限为条件。引文两句分属镜像规范层两项规范、逐句子串拼合。案情重大、复杂的认定与期限起算待法学复核。"
     externalFacts := ["治安案件是否已经立案", "案情是否重大、复杂", "是否经上一级公安机关批准", "已经延长期限的次数", "是否为公安派出所办理的案件", "是否需要延长期限"] },
   fun caseFiled majorComplex superiorApproved extensionsUsed stationCase extensionNeeded => ⟨caseFiled, (majorComplex.and (superiorApproved.and (if extensionsUsed < 2 then FactStatus.established else FactStatus.negated))), (stationCase.and extensionNeeded), .negated⟩⟩

theorem article118Paragraph1_established :
    article118Paragraph1.expected .established .established .established 1 .established .undetermined = ⟨.established, .established, .undetermined, .negated⟩ ∧
    article118Paragraph1.expected .established .established .established 2 .negated .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article118Paragraph1.expected .undetermined .undetermined .undetermined 0 .undetermined .undetermined = ⟨.undetermined, .undetermined, .undetermined, .negated⟩ := by
  decide

theorem article118Paragraph1_gates :
    (article118Paragraph1.expected .undetermined .undetermined .undetermined 0 .undetermined .undetermined).first = .undetermined ∧
    (article118Paragraph1.expected .negated .negated .negated 0 .negated .negated).first = .negated := by
  decide

theorem article118Paragraph1_characterization (caseFiled : FactStatus) (majorComplex : FactStatus) (superiorApproved : FactStatus) (extensionsUsed : Nat) (stationCase : FactStatus) (extensionNeeded : FactStatus) :
    (article118Paragraph1.expected caseFiled majorComplex superiorApproved extensionsUsed stationCase extensionNeeded).first = caseFiled ∧
    (article118Paragraph1.expected caseFiled majorComplex superiorApproved extensionsUsed stationCase extensionNeeded).second = (majorComplex.and (superiorApproved.and (if extensionsUsed < 2 then FactStatus.established else FactStatus.negated))) ∧
    (article118Paragraph1.expected caseFiled majorComplex superiorApproved extensionsUsed stationCase extensionNeeded).third = (stationCase.and extensionNeeded) :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article118Paragraph2 :
    LegalModel (FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 118, "2"⟩, "为了查明案情进行鉴定的期间、听证的期间，不计入办理治安案件的期限。"⟩
     methods := [.literal]
     conclusion := "为了查明案情进行鉴定的期间、听证的期间，不计入办理治安案件的期限。"
     scopeNote := "只核第118条第2款两项不计入：为了查明案情进行鉴定的期间与听证的期间逐项独立入参、各以其期间存在为门控，互不污染；否定只表示该项期间不计入规则未触发。"
     externalFacts := ["是否存在为了查明案情进行鉴定的期间", "是否存在听证的期间"] },
   fun appraisalPeriod hearingPeriod => ⟨appraisalPeriod, hearingPeriod, .negated, .negated⟩⟩

theorem article118Paragraph2_established :
    article118Paragraph2.expected .established .undetermined = ⟨.established, .undetermined, .negated, .negated⟩ ∧
    article118Paragraph2.expected .negated .established = ⟨.negated, .established, .negated, .negated⟩ := by
  decide

theorem article118Paragraph2_gates :
    (article118Paragraph2.expected .undetermined .undetermined).first = .undetermined ∧
    (article118Paragraph2.expected .negated .negated).first = .negated := by
  decide

theorem article118Paragraph2_characterization (appraisalPeriod : FactStatus) (hearingPeriod : FactStatus) :
    (article118Paragraph2.expected appraisalPeriod hearingPeriod).first = appraisalPeriod ∧
    (article118Paragraph2.expected appraisalPeriod hearingPeriod).second = hearingPeriod :=
  ⟨rfl, rfl⟩

@[legal_model] def article119 :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 119, "1"⟩, "违反治安管理行为事实清楚，证据确凿，处警告或者五百元以下罚款的，可以当场作出治安管理处罚决定。"⟩
     methods := [.literal]
     conclusion := "违反治安管理行为事实清楚，证据确凿，处警告或者五百元以下罚款的，可以当场作出治安管理处罚决定。"
     scopeNote := "只核第119条当场作出治安管理处罚决定之许可：以事实清楚与证据确凿合取，并合取处警告或者五百元以下罚款，罚款以整数分计、五百元即50000分、含本数；处警告确立时罚款金额不影响许可，金额超过五百元且不处警告时许可否定。"
     externalFacts := ["违反治安管理行为事实是否清楚", "证据是否确凿", "是否处警告", "拟处罚款金额（整数分）"] },
   fun factsClear evidenceConclusive warningImposed fineCents => ⟨(factsClear.and (evidenceConclusive.and (warningImposed.or (if fineCents ≤ 50000 then FactStatus.established else FactStatus.negated)))), .negated, .negated, .negated⟩⟩

theorem article119_established :
    article119.expected .established .established .negated 50000 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article119.expected .established .established .negated 50001 = ⟨.negated, .negated, .negated, .negated⟩ ∧
    article119.expected .established .established .established 999999 = ⟨.established, .negated, .negated, .negated⟩ ∧
    article119.expected .undetermined .established .negated 0 = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article119_gates :
    (article119.expected .undetermined .undetermined .undetermined 0).first = .undetermined ∧
    (article119.expected .negated .negated .negated 0).first = .negated := by
  decide

theorem article119_characterization (factsClear : FactStatus) (evidenceConclusive : FactStatus) (warningImposed : FactStatus) (fineCents : Nat) :
    (article119.expected factsClear evidenceConclusive warningImposed fineCents).first = (factsClear.and (evidenceConclusive.and (warningImposed.or (if fineCents ≤ 50000 then FactStatus.established else FactStatus.negated)))) :=
  rfl

@[legal_model] def article120Paragraph1 :
    LegalModel (FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 120, "1"⟩, "当场作出治安管理处罚决定的，人民警察应当向违反治安管理行为人出示人民警察证，并填写处罚决定书。处罚决定书应当当场交付被处罚人；有被侵害人的，并应当将决定书送达被侵害人。"⟩
     methods := [.literal]
     conclusion := "当场作出治安管理处罚决定的，人民警察应当向违反治安管理行为人出示人民警察证，并填写处罚决定书；处罚决定书应当当场交付被处罚人，有被侵害人的，并应当将决定书送达被侵害人。"
     scopeNote := "只核第120条第1款三项处置：出示人民警察证并填写处罚决定书与当场交付被处罚人均以当场作出治安管理处罚决定为共同门控；送达被侵害人另以有被侵害人为条件，无被侵害人时该项否定而不污染前两项。"
     externalFacts := ["是否当场作出治安管理处罚决定", "是否有被侵害人"] },
   fun onSpotDecision hasVictim => ⟨onSpotDecision, onSpotDecision, (onSpotDecision.and hasVictim), .negated⟩⟩

theorem article120Paragraph1_established :
    article120Paragraph1.expected .established .undetermined = ⟨.established, .established, .undetermined, .negated⟩ ∧
    article120Paragraph1.expected .established .negated = ⟨.established, .established, .negated, .negated⟩ := by
  decide

theorem article120Paragraph1_gates :
    (article120Paragraph1.expected .undetermined .undetermined).first = .undetermined ∧
    (article120Paragraph1.expected .negated .negated).first = .negated := by
  decide

theorem article120Paragraph1_characterization (onSpotDecision : FactStatus) (hasVictim : FactStatus) :
    (article120Paragraph1.expected onSpotDecision hasVictim).first = onSpotDecision ∧
    (article120Paragraph1.expected onSpotDecision hasVictim).second = onSpotDecision ∧
    (article120Paragraph1.expected onSpotDecision hasVictim).third = (onSpotDecision.and hasVictim) :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article120Paragraph2 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 120, "2"⟩, "前款规定的处罚决定书，应当载明被处罚人的姓名、违法行为、处罚依据、罚款数额、时间、地点以及公安机关名称，并由经办的人民警察签名或者盖章。"⟩
     methods := [.literal]
     conclusion := "前款规定的处罚决定书，应当载明被处罚人的姓名、违法行为、处罚依据、罚款数额、时间、地点以及公安机关名称，并由经办的人民警察签名或者盖章。"
     scopeNote := "只核第120条第2款两项处置：载明被处罚人的姓名、违法行为、处罚依据、罚款数额、时间、地点以及公安机关名称，与由经办的人民警察签名或者盖章，均以前款规定的处罚决定书为共同门控；签名与盖章为并列方式、不要求两者同时具备，载明事项为并列组成、不要求分别触发。"
     externalFacts := ["是否为前款规定的处罚决定书"] },
   fun onSpotDocument => ⟨onSpotDocument, onSpotDocument, .negated, .negated⟩⟩

theorem article120Paragraph2_established :
    article120Paragraph2.expected .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article120Paragraph2.expected .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ := by
  decide

theorem article120Paragraph2_gates :
    (article120Paragraph2.expected .undetermined).first = .undetermined ∧
    (article120Paragraph2.expected .negated).first = .negated := by
  decide

theorem article120Paragraph2_characterization (onSpotDocument : FactStatus) :
    (article120Paragraph2.expected onSpotDocument).first = onSpotDocument ∧
    (article120Paragraph2.expected onSpotDocument).second = onSpotDocument :=
  ⟨rfl, rfl⟩

@[legal_model] def article120Paragraph3 :
    LegalModel (FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 120, "3"⟩, "适用当场处罚，被处罚人对拟作出治安管理处罚的内容及事实、理由、依据没有异议的，可以由一名人民警察作出治安管理处罚决定，并应当全程同步录音录像。"⟩
     methods := [.literal]
     conclusion := "适用当场处罚，被处罚人对拟作出治安管理处罚的内容及事实、理由、依据没有异议的，可以由一名人民警察作出治安管理处罚决定，并应当全程同步录音录像。"
     scopeNote := "只核第120条第3款两项处置：可以由一名人民警察作出决定与应当全程同步录音录像，均以适用当场处罚且被处罚人对拟作出处罚的内容及事实、理由、依据没有异议为合取门控；有异议时两项均否定，未定不塌陷为否定。"
     externalFacts := ["是否适用当场处罚", "被处罚人对拟作出治安管理处罚的内容及事实、理由、依据是否没有异议"] },
   fun onSpotApplicable noObjection => ⟨(onSpotApplicable.and noObjection), (onSpotApplicable.and noObjection), .negated, .negated⟩⟩

theorem article120Paragraph3_established :
    article120Paragraph3.expected .established .undetermined = ⟨.undetermined, .undetermined, .negated, .negated⟩ ∧
    article120Paragraph3.expected .established .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article120Paragraph3_gates :
    (article120Paragraph3.expected .undetermined .undetermined).first = .undetermined ∧
    (article120Paragraph3.expected .negated .negated).first = .negated := by
  decide

theorem article120Paragraph3_characterization (onSpotApplicable : FactStatus) (noObjection : FactStatus) :
    (article120Paragraph3.expected onSpotApplicable noObjection).first = (onSpotApplicable.and noObjection) ∧
    (article120Paragraph3.expected onSpotApplicable noObjection).second = (onSpotApplicable.and noObjection) :=
  ⟨rfl, rfl⟩

@[legal_model] def article120Paragraph4 :
    LegalModel (FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 120, "4"⟩, "当场作出治安管理处罚决定的，经办的人民警察应当在二十四小时以内报所属公安机关备案。"⟩
     methods := [.literal]
     conclusion := "当场作出治安管理处罚决定的，经办的人民警察应当在二十四小时以内报所属公安机关备案。"
     scopeNote := "只核第120条第4款备案义务：以当场作出治安管理处罚决定为门控，经办的人民警察应当在二十四小时以内报所属公安机关备案，二十四小时为条文直写期限、不另设计算。"
     externalFacts := ["是否当场作出治安管理处罚决定"] },
   fun onSpotDecision => ⟨onSpotDecision, .negated, .negated, .negated⟩⟩

theorem article120Paragraph4_established :
    article120Paragraph4.expected .established = ⟨.established, .negated, .negated, .negated⟩ ∧
    article120Paragraph4.expected .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ := by
  decide

theorem article120Paragraph4_gates :
    (article120Paragraph4.expected .undetermined).first = .undetermined ∧
    (article120Paragraph4.expected .negated).first = .negated := by
  decide

theorem article120Paragraph4_characterization (onSpotDecision : FactStatus) :
    (article120Paragraph4.expected onSpotDecision).first = onSpotDecision :=
  rfl

@[legal_model] def article121 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 121, "1"⟩, "被处罚人、被侵害人对公安机关依照本法规定作出的治安管理处罚决定，作出的收缴、追缴决定，或者采取的有关限制性、禁止性措施等不服的，可以依法申请行政复议或者提起行政诉讼。"⟩
     methods := [.literal]
     conclusion := "被处罚人、被侵害人对公安机关依照本法规定作出的治安管理处罚决定，作出的收缴、追缴决定，或者采取的有关限制性、禁止性措施等不服的，可以依法申请行政复议或者提起行政诉讼。"
     scopeNote := "只核第121条两项救济权利：依法申请行政复议与提起行政诉讼，均以主体为被处罚人或者被侵害人且对治安管理处罚决定、收缴追缴决定、有关限制性禁止性措施之一不服为合取门控，主体与不服对象逐项独立入参、任一确立即满足该组条件；申请行政复议与提起行政诉讼为并列救济途径、不要求两者同时行使。等字所指其他措施的范围待法学复核。"
     externalFacts := ["主体是否为被处罚人", "主体是否为被侵害人", "是否对治安管理处罚决定不服", "是否对收缴、追缴决定不服", "是否对有关限制性、禁止性措施不服"] },
   fun isPunished isVictim dissatisfiedPunishment dissatisfiedSeizure dissatisfiedRestrictive => ⟨((isPunished.or isVictim).and ((dissatisfiedPunishment.or dissatisfiedSeizure).or dissatisfiedRestrictive)), ((isPunished.or isVictim).and ((dissatisfiedPunishment.or dissatisfiedSeizure).or dissatisfiedRestrictive)), .negated, .negated⟩⟩

theorem article121_established :
    article121.expected .undetermined .established .negated .undetermined .established = ⟨.established, .established, .negated, .negated⟩ ∧
    article121.expected .negated .negated .established .established .established = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article121_gates :
    (article121.expected .undetermined .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article121.expected .negated .negated .negated .negated .negated).first = .negated := by
  decide

theorem article121_characterization (isPunished : FactStatus) (isVictim : FactStatus) (dissatisfiedPunishment : FactStatus) (dissatisfiedSeizure : FactStatus) (dissatisfiedRestrictive : FactStatus) :
    (article121.expected isPunished isVictim dissatisfiedPunishment dissatisfiedSeizure dissatisfiedRestrictive).first = ((isPunished.or isVictim).and ((dissatisfiedPunishment.or dissatisfiedSeizure).or dissatisfiedRestrictive)) ∧
    (article121.expected isPunished isVictim dissatisfiedPunishment dissatisfiedSeizure dissatisfiedRestrictive).second = ((isPunished.or isVictim).and ((dissatisfiedPunishment.or dissatisfiedSeizure).or dissatisfiedRestrictive)) :=
  ⟨rfl, rfl⟩

@[legal_model] def article122Paragraph1 :
    LegalModel (FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 122, "1"⟩, "对被决定给予行政拘留处罚的人，由作出决定的公安机关送拘留所执行。执行期满，拘留所应当按时解除拘留，发给解除拘留证明书。"⟩
     methods := [.literal]
     conclusion := "对被决定给予行政拘留处罚的人，由作出决定的公安机关送拘留所执行；执行期满，拘留所应当按时解除拘留，发给解除拘留证明书。"
     scopeNote := "只核第122条第1款三项处置：由作出决定的公安机关送拘留所执行以被决定给予行政拘留处罚为门控；按时解除拘留与发给解除拘留证明书均以执行期满为共同门控，与送执行项互不污染。引文两句分属镜像规范层两项规范、逐句子串拼合，第一句句末标点据拼合补齐。"
     externalFacts := ["是否被决定给予行政拘留处罚", "执行是否期满"] },
   fun detentionDecided termExpired => ⟨detentionDecided, termExpired, termExpired, .negated⟩⟩

theorem article122Paragraph1_established :
    article122Paragraph1.expected .established .undetermined = ⟨.established, .undetermined, .undetermined, .negated⟩ ∧
    article122Paragraph1.expected .negated .established = ⟨.negated, .established, .established, .negated⟩ := by
  decide

theorem article122Paragraph1_gates :
    (article122Paragraph1.expected .undetermined .undetermined).first = .undetermined ∧
    (article122Paragraph1.expected .negated .negated).first = .negated := by
  decide

theorem article122Paragraph1_characterization (detentionDecided : FactStatus) (termExpired : FactStatus) :
    (article122Paragraph1.expected detentionDecided termExpired).first = detentionDecided ∧
    (article122Paragraph1.expected detentionDecided termExpired).second = termExpired ∧
    (article122Paragraph1.expected detentionDecided termExpired).third = termExpired :=
  ⟨rfl, rfl, rfl⟩

@[legal_model] def article122Paragraph2 :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → ProcedureOutcome) :=
  ⟨{ source := ⟨⟨.registered "cn_04_046", "2026-01-01", 122, "2"⟩, "被决定给予行政拘留处罚的人在异地被抓获或者有其他有必要在异地拘留所执行情形的，经异地拘留所主管公安机关批准，可以在异地执行。"⟩
     methods := [.literal]
     conclusion := "被决定给予行政拘留处罚的人在异地被抓获或者有其他有必要在异地拘留所执行情形的，经异地拘留所主管公安机关批准，可以在异地执行。"
     scopeNote := "只核第122条第2款异地执行许可：以被决定给予行政拘留处罚为前提，在异地被抓获与其他有必要在异地拘留所执行情形逐项独立入参、任一确立，并合取经异地拘留所主管公安机关批准；未批准时许可否定，批准未定时许可未定。其他有必要情形的认定待法学复核。"
     externalFacts := ["是否被决定给予行政拘留处罚", "是否在异地被抓获", "是否有其他有必要在异地拘留所执行情形", "是否经异地拘留所主管公安机关批准"] },
   fun detentionDecided caughtElsewhere otherNecessityElsewhere elsewhereApproved => ⟨(detentionDecided.and ((caughtElsewhere.or otherNecessityElsewhere).and elsewhereApproved)), .negated, .negated, .negated⟩⟩

theorem article122Paragraph2_established :
    article122Paragraph2.expected .established .undetermined .established .undetermined = ⟨.undetermined, .negated, .negated, .negated⟩ ∧
    article122Paragraph2.expected .established .established .negated .negated = ⟨.negated, .negated, .negated, .negated⟩ := by
  decide

theorem article122Paragraph2_gates :
    (article122Paragraph2.expected .undetermined .undetermined .undetermined .undetermined).first = .undetermined ∧
    (article122Paragraph2.expected .negated .negated .negated .negated).first = .negated := by
  decide

theorem article122Paragraph2_characterization (detentionDecided : FactStatus) (caughtElsewhere : FactStatus) (otherNecessityElsewhere : FactStatus) (elsewhereApproved : FactStatus) :
    (article122Paragraph2.expected detentionDecided caughtElsewhere otherNecessityElsewhere elsewhereApproved).first = (detentionDecided.and ((caughtElsewhere.or otherNecessityElsewhere).and elsewhereApproved)) :=
  rfl
