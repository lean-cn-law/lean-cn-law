import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国信托法 — 信托设立要件与信托财产独立性（第7—12、14—16条）

2001-04-28 第九届全国人大常委会第二十一次会议通过，主席令第五十号公布，
2001-10-01 施行，全法 74 条；施行以来未作修正，本专题条款无条号位移。
第二章「信托的设立」第7—12条、第三章「信托财产」第14—16条。

原文逐字核对中国人大网现行全文（npc.gov.cn，主席令第五十号）、
国务院公报 2001 年第 20 号、司法部全国行政复议服务平台转录，
与仓库固定镜像逐条规范层（CnLawNational.N.CivilCommercial.S016，
Layer-1 骨架 CnLawNational.S.CivilCommercial.S016，116 款、136 条规范，
锚点 lexifina/china-law@8cfb75cfc5）双向一致。
网络转录括号码位（(一)／（一））与镜像规范化字形不同，
本模块 quotation 一律以镜像逐字子串为准，官方全文逐字内容在映射与 PR 正文披露。

本专题只核第7、8、9、10、11、12、14、15、16条共九条：
第7条确定的信托财产与合法所有、财产含合法的财产权利；
第8条书面形式、形式开放列举与两类成立时点；
第9条应载明事项与可以载明事项；
第10条应办登记与不补办不产生效力；
第11条六项无效情形（第（六）项为开放兜底）；
第12条债权人撤销权、善意受益人已得利益不受影响、一年申请权消灭；
第14条信托财产范围、禁止流通与限制流通经批准；
第15条委托人死亡／解散／撤销／破产时信托财产与受益权的归属分流；
第16条信托财产与受托人固有财产相区别、不属于受托人遗产或清算财产。

避开的相邻条款（同法不同专题可并存，不重证）：
第13条遗嘱信托与受托人选任（在审 PR #2146 覆盖第13条第二款）、
第17条执行隔离（merged PR #1087）、第22/23/30/31/32/49条、
第43—48条受益人资格与受益权（在审 PR #2922）、
第54—58条终止后归属（merged PR #2282）。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第7条「必须有确定的信托财产，并且该信托财产必须是委托人合法所有的财产」
   为两项必要条件合取（negated 主导、fail-closed）；任一未核定不得推出设立要件满足，
   也不因未核定而编码为禁止设立。第7条第二款「本法所称财产包括合法的财产权利」
   限定本法作用域，不与第14条「信托财产」的范围判断混为单一全局谓词。
2. 第8条「应当采取书面形式」为羁束义务；第二款「包括……等」为开放列举，
   未穷尽具体形式不得编码为排除；第三款两类形式对应两个成立时点
   （信托合同签订时／受托人承诺时），分列建模，不合并成同一触发事件。
3. 第9条第一款五项「应当载明」事项作合取羁束义务（negated 主导）；
   第二款「可以载明……等事项」为裁量授权兼开放列举，不编码为义务，
   未载明不产生义务违反，也不因兜底用语自动取得权限。
4. 第10条「有关法律、行政法规规定应当办理登记手续」为外部核定的必要条件，
   登记义务以该条件成立为触发；第二款失败分支「不补办的，该信托不产生效力」
   作 fail-closed：应登记且未补办时效力被阻断，是否补办未定时效力保持未定；
   无需登记时仅表示登记障碍不存在，不代替第8条成立、第11条无效等其他生效要件。
5. 第11条无效情形为法定明列五项加第（六）项「法律、行政法规规定的其他情形」
   开放兜底，析取主导（established 主导 or）；列举外事由未经核定不得自动认定无效，
   也不得从「等／其他情形」自动取得无效结论；第（六）项由外部核定。
6. 第12条「有权申请人民法院撤销」为裁量授权（可以类），非羁束义务；
   「不影响善意受益人已经取得的信托利益」为豁免／例外，以撤销成立为触发；
   「一年内不行使归于消灭」的期间起算（知道或应当知道撤销原因之日）由外部核定，
   模型不臆断具体日期或日历计算。
7. 第14条禁止流通「不得作为信托财产」以「属于禁止流通的财产」为触发的禁止
   （恒等映射，严禁取反，否则语义倒置）；限制流通「经批准后可以」为
   「属于限制流通」且「依法经有关主管部门批准」两项合取的许可必要条件，
   非限制流通财产时本款许可不适用（negated 表示不适用，非禁止）。
   「或者其他情形」为开放列举，不穷尽。
8. 第15条三种法律效果分流：委托人是唯一受益人时信托终止、信托财产作为遗产或
   清算财产；不是唯一受益人时信托存续、信托财产不作为遗产或清算财产；
   作为共同受益人的委托人发生该事件时，其信托受益权作为遗产或清算财产。
   「唯一受益人」与「共同受益人」为互斥事实，均由外部核定，未定保持未定，
   不越级推断终止或存续；信托财产与信托受益权为不同客体（术语相对性），分列建模。
9. 第16条「不得归入受托人的固有财产或者成为固有财产的一部分」为以归入事实为
   触发的禁止；第二款「不属于其遗产或者清算财产」为以受托人终止事件为触发的排除效果，
   不编码为「属于」的肯定义务。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
财产确定性与合法所有、书面形式与具体形式、成立时点、载明事项、
登记规定与补办、各项无效事由与兜底、撤销原因与期间起算、
财产类别与批准、唯一／共同受益人、归入固有财产、终止事件，
均由外部核定；模型只计算规范效果，不臆断事实。
-/

namespace CnLaw.Semantics.CivilCommercial.Trust.EstablishmentAndProperty
open CnLaw CnLaw.Organization

-- ============ 第7条 确定的信托财产与合法所有 ============

@[legal_source] def srcArt7p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 7, "1"⟩
  quotation := "设立信托，必须有确定的信托财产，并且该信托财产必须是委托人合法所有的财产。"

@[legal_source] def srcArt7p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 7, "2"⟩
  quotation := "本法所称财产包括合法的财产权利。"

/-- 第7条第一款：财产确定与委托人合法所有为两项必要条件合取。 -/
@[legal_model] def trustPropertyRequired : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt7p1
     methods := [.literal, .systematic]
     conclusion := "设立信托须有确定的信托财产，并且该财产须为委托人合法所有；两项同时成立要件方成立。"
     scopeNote := "仅计算设立要件的合取结果；任一事实未核定时保持未定，不编码为禁止设立；不判断第8条形式、第10条登记、第11条无效等其余要件。"
     externalFacts := ["信托财产是否已确定", "该财产是否为委托人合法所有"] },
   fun determined lawfulOwnership => determined.and lawfulOwnership⟩

theorem trustPropertyRequired_established_iff (a b : FactStatus) :
    trustPropertyRequired.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem trustPropertyRequired_negated_dominates :
    trustPropertyRequired.expected .negated .established = .negated := by decide

theorem trustPropertyRequired_undetermined_stays :
    trustPropertyRequired.expected .undetermined .established = .undetermined := by decide

theorem trustPropertyRequired_both_established :
    trustPropertyRequired.expected .established .established = .established := by decide

/-- 第7条第二款：「本法所称财产」为本法作用域内的定义，含合法的财产权利。 -/
@[legal_model] def propertyIncludesRights : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt7p2
     methods := [.literal, .systematic]
     conclusion := "本法所称财产包括合法的财产权利；财产权利是否属本法所称财产由外部核定。"
     scopeNote := "定义限定于本法；不与第14条信托财产范围、第16条固有财产的术语混用；未核定时保持未定，不编码为排除。"
     externalFacts := ["该财产权利是否已核定为合法的财产权利"] },
   fun rightQualified => rightQualified⟩

theorem propertyIncludesRights_identity (a : FactStatus) :
    propertyIncludesRights.expected a = a := by rfl

theorem propertyIncludesRights_unknown_stays :
    propertyIncludesRights.expected .undetermined = .undetermined := by decide

-- ============ 第8条 书面形式、开放列举与成立时点 ============

@[legal_source] def srcArt8p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 8, "1"⟩
  quotation := "设立信托，应当采取书面形式。"

@[legal_source] def srcArt8p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 8, "2"⟩
  quotation := "书面形式包括信托合同、遗嘱或者法律、行政法规规定的其他书面文件等。"

@[legal_source] def srcArt8p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 8, "3"⟩
  quotation := "采取信托合同形式设立信托的，信托合同签订时，信托成立。采取其他书面形式设立信托的，受托人承诺信托时，信托成立。"

/-- 第8条第一款：书面形式为羁束义务，是否采取由外部核定。 -/
@[legal_model] def writtenFormRequired : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt8p1
     methods := [.literal]
     conclusion := "设立信托应当采取书面形式；书面形式是否具备由外部核定。"
     scopeNote := "羁束义务（应当）与第9条第二款裁量授权（可以）分列；事实未定时保持未定，不编码为义务违反。"
     externalFacts := ["是否已采取书面形式"] },
   fun writtenForm => writtenForm⟩

theorem writtenFormRequired_identity (a : FactStatus) :
    writtenFormRequired.expected a = a := by rfl

theorem writtenFormRequired_unknown_stays :
    writtenFormRequired.expected .undetermined = .undetermined := by decide

/-- 第8条第二款：「包括……等」为开放列举，不穷尽具体书面形式。 -/
@[legal_model] def writtenFormOpenList : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt8p2
     methods := [.literal, .systematic]
     conclusion := "书面形式包括信托合同、遗嘱或者法律、行政法规规定的其他书面文件等；具体形式是否属列举范围由外部核定。"
     scopeNote := "『等』为开放兜底，不因未枚举具体形态而否定书面形式；不把开放列举自动转为授权取得；未核定保持未定。"
     externalFacts := ["具体书面形式是否已核定属列举或法定其他书面文件"] },
   fun formQualified => formQualified⟩

theorem writtenFormOpenList_identity (a : FactStatus) :
    writtenFormOpenList.expected a = a := by rfl

theorem writtenFormOpenList_unknown_not_excluded :
    writtenFormOpenList.expected .undetermined = .undetermined := by decide

/-- 第8条第三款前段：信托合同形式以合同签订时为成立时点。 -/
@[legal_model] def formationByContract : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt8p3
     methods := [.literal, .systematic]
     supporting := [⟨srcArt8p2, .relatedProvision,
       "第二款列举信托合同为书面形式之一，第三款据此给出合同形式的成立时点。"⟩]
     conclusion := "采取信托合同形式设立信托的，信托合同签订时信托成立。"
     scopeNote := "成立时点以合同签订事实为触发；合同是否签订由外部核定；不与『受托人承诺时』混为同一触发事件（程序分流／术语相对性）。"
     externalFacts := ["信托合同是否已签订"] },
   fun contractSigned => contractSigned⟩

theorem formationByContract_identity (a : FactStatus) :
    formationByContract.expected a = a := by rfl

theorem formationByContract_unknown_stays :
    formationByContract.expected .undetermined = .undetermined := by decide

/-- 第8条第三款后段：其他书面形式以受托人承诺时为成立时点。 -/
@[legal_model] def formationByOtherWriting : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt8p3
     methods := [.literal, .systematic]
     supporting := [⟨srcArt8p2, .relatedProvision,
       "第二款『其他书面文件等』为第三款后段『其他书面形式』的来源。"⟩]
     conclusion := "采取其他书面形式设立信托的，受托人承诺信托时信托成立。"
     scopeNote := "成立时点以受托人承诺事实为触发，与合同形式分列；承诺是否作出由外部核定，未定保持未定；不证明第10条登记或第11条无效要件。"
     externalFacts := ["受托人是否已承诺信托"] },
   fun trusteeAccepted => trusteeAccepted⟩

theorem formationByOtherWriting_identity (a : FactStatus) :
    formationByOtherWriting.expected a = a := by rfl

theorem formationByOtherWriting_unknown_stays :
    formationByOtherWriting.expected .undetermined = .undetermined := by decide

-- ============ 第9条 应载明事项与可以载明事项 ============

@[legal_source] def srcArt9p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 9, "1"⟩
  quotation := "设立信托，其书面文件应当载明下列事项：（一）信托目的；（二）委托人、受托人的姓名或者名称、住所；（三）受益人或者受益人范围；（四）信托财产的范围、种类及状况；（五）受益人取得信托利益的形式、方法。"

@[legal_source] def srcArt9p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 9, "2"⟩
  quotation := "除前款所列事项外，可以载明信托期限、信托财产的管理方法、受托人的报酬、新受托人的选任方式、信托终止事由等事项。"

/-- 第9条第一款：五项应载明事项为羁束义务合取（negated 主导、fail-closed）。 -/
@[legal_model] def mandatoryContents :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt9p1
     methods := [.literal]
     conclusion := "书面文件应当载明信托目的、当事人姓名或名称住所、受益人或者受益人范围、信托财产范围种类及状况、受益人取得信托利益的形式方法五项，五项同时具备该义务方满足。"
     scopeNote := "仅计算五项合取；任一未载明时结果 negated 表示义务未满足，任一未核定时保持未定；不推出信托当然无效（第11条另定无效情形），不代替第8条形式要件。"
     externalFacts := ["五项应载明事项是否分别已载明"] },
   fun purpose parties beneficiary scope method =>
     purpose.and (parties.and (beneficiary.and (scope.and method)))⟩

theorem mandatoryContents_all_present :
    mandatoryContents.expected .established .established .established .established .established
      = .established := by decide

theorem mandatoryContents_missing_blocks :
    mandatoryContents.expected .negated .established .established .established .established
      = .negated := by decide

theorem mandatoryContents_unknown_stays :
    mandatoryContents.expected .undetermined .established .established .established .established
      = .undetermined := by decide

theorem mandatoryContents_negated_dominates_last :
    mandatoryContents.expected .established .established .established .established .negated
      = .negated := by decide

/-- 第9条第二款：「可以载明……等事项」为裁量授权兼开放列举，非羁束义务。 -/
@[legal_model] def optionalContentsPermitted : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt9p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt9p1, .companionNorm,
       "第一款五项为『应当载明』的羁束义务；第二款『可以载明』为裁量授权，二者分列。"⟩]
     conclusion := "除前款所列事项外，可以载明信托期限、管理方法、报酬、新受托人选任方式、终止事由等事项；是否载明由当事人选择并经外部核定。"
     scopeNote := "授权成立不等于必须载明；未载明不编码为义务违反；『等事项』为开放兜底，不从兜底自动取得权限；未核定保持未定。"
     externalFacts := ["任意记载事项是否已在书面文件中载明"] },
   fun optionalDeclared => optionalDeclared⟩

theorem optionalContentsPermitted_identity (a : FactStatus) :
    optionalContentsPermitted.expected a = a := by rfl

theorem optionalContentsPermitted_absence_no_breach :
    optionalContentsPermitted.expected .negated = .negated := by decide

-- ============ 第10条 信托登记与不补办的效力阻断 ============

@[legal_source] def srcArt10p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 10, "1"⟩
  quotation := "设立信托，对于信托财产，有关法律、行政法规规定应当办理登记手续的，应当依法办理信托登记。"

@[legal_source] def srcArt10p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 10, "2"⟩
  quotation := "未依照前款规定办理信托登记的，应当补办登记手续；不补办的，该信托不产生效力。"

@[legal_source] def srcArt10p2Effect : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 10, "2"⟩
  quotation := "不补办的，该信托不产生效力。"

/-- 第10条第一款：登记义务以「有关法律、行政法规规定应当办理登记手续」为必要条件。 -/
@[legal_model] def registrationRequired : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt10p1
     methods := [.literal]
     conclusion := "有关法律、行政法规规定应当办理登记手续时，应当依法办理信托登记；该规定是否存在由外部核定。"
     scopeNote := "羁束义务以法定登记要求为触发；无此要求时本款义务不适用（非禁止登记）；未核定保持未定；具体登记机关与程序由外部核定。"
     externalFacts := ["有关法律、行政法规是否规定该信托财产应当办理登记手续"] },
   fun registrationPrescribed => registrationPrescribed⟩

theorem registrationRequired_identity (a : FactStatus) :
    registrationRequired.expected a = a := by rfl

theorem registrationRequired_unknown_stays :
    registrationRequired.expected .undetermined = .undetermined := by decide

/-- 第10条第二款：应登记且未办理时，已补办则登记障碍消除，不补办则效力被阻断。 -/
@[legal_model] def trustEffectiveness : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt10p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt10p1, .companionNorm,
       "第一款登记义务是第二款补办与不产生效力的前提；无登记要求时不触发本款。"⟩,
       ⟨srcArt10p2Effect, .relatedProvision,
         "同款第二项规范明示『不补办的，该信托不产生效力』，构成失败分支的法定依据。"⟩]
     conclusion := "登记障碍不存在（无需登记）或已经补办时，登记对效力不构成阻断；应登记而不补办时，该信托不产生效力。"
     scopeNote := "第一参数表示『按规定应当办理登记且未办理』，第二参数表示『是否已补办』；返回的是登记要件层面的效力判断，established 仅表示登记障碍不存在，不代替第8条成立、第11条无效等其余生效要件；是否补办未定时保持未定（fail-closed）。"
     externalFacts := ["是否属于应登记且未办理的情形", "是否已补办登记手续"] },
   fun mustRegister supplemented => mustRegister.not.or supplemented⟩

theorem trustEffectiveness_no_registration_need :
    trustEffectiveness.expected .negated .undetermined = .established := by decide

theorem trustEffectiveness_supplemented :
    trustEffectiveness.expected .established .established = .established := by decide

theorem trustEffectiveness_no_supplement_blocks :
    trustEffectiveness.expected .established .negated = .negated := by decide

theorem trustEffectiveness_unknown_stays :
    trustEffectiveness.expected .undetermined .undetermined = .undetermined := by decide

theorem trustEffectiveness_established_iff (a b : FactStatus) :
    trustEffectiveness.expected a b = .established ↔ a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

-- ============ 第11条 六项无效情形（第（六）项为开放兜底） ============

@[legal_source] def srcArt11Lead : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 11, "1"⟩
  quotation := "有下列情形之一的，信托无效："

@[legal_source] def srcArt11i1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 11, "1"⟩
  quotation := "（一）信托目的违反法律、行政法规或者损害社会公共利益；"

@[legal_source] def srcArt11i6 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 11, "1"⟩
  quotation := "（六）法律、行政法规规定的其他情形。"

/-- 第11条：明列五项加第（六）项开放兜底，析取主导（established 主导 or）。 -/
@[legal_model] def voidGroundOpenList :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt11Lead
     methods := [.literal, .systematic]
     supporting := [⟨srcArt11i1, .relatedProvision,
       "第（一）项为明列无效情形之一，与第（二）至（五）项并列。"⟩,
       ⟨srcArt11i6, .companionNorm,
         "第（六）项『法律、行政法规规定的其他情形』为开放兜底，由外部核定，不自动认定或排除。"⟩]
     conclusion := "有第（一）至（五）项之一或第（六）项经核定的其他情形时，信托无效；六项均未成立时不因本条认定无效。"
     scopeNote := "六参数依次为第（一）至（六）项事实是否已成立；established 主导 or：任一成立即无效成立，全部 negated 得 negated（本条不认定无效），存在未定且无成立项时保持未定；列举外事由不自动认定无效，也不从『其他情形』自动取得无效结论；不判断第10条登记阻断等其他效力原因。"
     externalFacts := ["第（一）至（六）项无效事由是否分别成立", "第（六）项其他情形是否由法律、行政法规规定并经核定"] },
   fun a b c d e f => a.or (b.or (c.or (d.or (e.or f))))⟩

theorem voidGround_enumerated_est :
    voidGroundOpenList.expected .established .negated .negated .negated .negated .negated
      = .established := by decide

theorem voidGround_open_item_est :
    voidGroundOpenList.expected .negated .negated .negated .negated .negated .established
      = .established := by decide

theorem voidGround_all_negated :
    voidGroundOpenList.expected .negated .negated .negated .negated .negated .negated
      = .negated := by decide

theorem voidGround_unknown_stays :
    voidGroundOpenList.expected .undetermined .undetermined .undetermined .undetermined .undetermined .negated
      = .undetermined := by decide

-- ============ 第12条 债权人撤销权、善意受益人与期间 ============

@[legal_source] def srcArt12p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 12, "1"⟩
  quotation := "委托人设立信托损害其债权人利益的，债权人有权申请人民法院撤销该信托。"

/- 镜像转录说明：官方全文为「人民法院依照前款规定撤销该信托的，不影响善意受益人已经取得的信托利益。」，
   镜像 Layer-2 引文脱「该」字作「撤销信托的」；quotation 依镜像逐字子串，官方逐字原文在映射与 PR 正文披露。 -/
@[legal_source] def srcArt12p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 12, "2"⟩
  quotation := "人民法院依照前款规定撤销信托的，不影响善意受益人已经取得的信托利益。"

@[legal_source] def srcArt12p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 12, "3"⟩
  quotation := "本条第一款规定的申请权，自债权人知道或者应当知道撤销原因之日起一年内不行使的，归于消灭。"

/-- 第12条第一款：债权人撤销申请权为裁量授权（有权），非羁束义务。 -/
@[legal_model] def creditorRevocationRight : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p1
     methods := [.literal]
     conclusion := "委托人设立信托损害其债权人利益时，债权人有权申请人民法院撤销该信托；损害事实由外部核定。"
     scopeNote := "『有权』为裁量授权，授权成立不等于必须申请；法院是否裁定撤销属外部裁量，本模型不臆断；未核定保持未定。"
     externalFacts := ["设立信托是否损害债权人利益"] },
   fun creditorPrejudiced => creditorPrejudiced⟩

theorem creditorRevocationRight_identity (a : FactStatus) :
    creditorRevocationRight.expected a = a := by rfl

theorem creditorRevocationRight_unknown_stays :
    creditorRevocationRight.expected .undetermined = .undetermined := by decide

/-- 第12条第二款：善意受益人已取得的信托利益不受撤销影响（豁免／例外）。 -/
@[legal_model] def goodFaithBeneficiaryProtected : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt12p1, .relatedProvision,
       "第一款撤销权成立并经法院撤销，是第二款『不影响』这一例外的触发前提。"⟩]
     conclusion := "人民法院依前款撤销该信托的，不影响善意受益人已经取得的信托利益；该保护以撤销成立为触发。"
     scopeNote := "仅计算保护效果，不判断受益人是否善意、利益是否已取得（外部核定）；撤销未成立时本例外的效果不成立，不等于保护被否定；未定保持未定。"
     externalFacts := ["法院是否已依前款撤销该信托", "受益人是否善意且已取得信托利益"] },
   fun revocationGranted => revocationGranted⟩

theorem goodFaithBeneficiaryProtected_identity (a : FactStatus) :
    goodFaithBeneficiaryProtected.expected a = a := by rfl

theorem goodFaithBeneficiaryProtected_unknown_stays :
    goodFaithBeneficiaryProtected.expected .undetermined = .undetermined := by decide

/-- 第12条第三款：一年申请权消灭的期间起算由外部核定，模型不臆断日历计算。 -/
@[legal_model] def revocationTimeBar : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt12p3
     methods := [.literal]
     conclusion := "申请权自债权人知道或者应当知道撤销原因之日起一年内不行使的，归于消灭；期间是否届满由外部核定。"
     scopeNote := "知道或应当知道之日为外部事实，本模型不臆断具体日期、不自定义日历运算；未核定保持未定；不判断中止、中断等其他期间规则。"
     externalFacts := ["知道或者应当知道撤销原因之日", "一年内是否已行使申请权"] },
   fun timeBarIncurred => timeBarIncurred⟩

theorem revocationTimeBar_identity (a : FactStatus) :
    revocationTimeBar.expected a = a := by rfl

theorem revocationTimeBar_unknown_stays :
    revocationTimeBar.expected .undetermined = .undetermined := by decide

-- ============ 第14条 信托财产范围、禁止流通与限制流通 ============

@[legal_source] def srcArt14p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 14, "1"⟩
  quotation := "受托人因承诺信托而取得的财产是信托财产。"

@[legal_source] def srcArt14p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 14, "2"⟩
  quotation := "受托人因信托财产的管理运用、处分或者其他情形而取得的财产，也归入信托财产。"

@[legal_source] def srcArt14p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 14, "3"⟩
  quotation := "法律、行政法规禁止流通的财产，不得作为信托财产。"

@[legal_source] def srcArt14p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 14, "4"⟩
  quotation := "法律、行政法规限制流通的财产，依法经有关主管部门批准后，可以作为信托财产。"

/-- 第14条第一款：因承诺信托而取得的财产为信托财产（定义／归类）。 -/
@[legal_model] def trustPropertyByAcceptance : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14p1
     methods := [.literal]
     conclusion := "受托人因承诺信托而取得的财产是信托财产；取得事实由外部核定。"
     scopeNote := "归类效果随取得事实成立；不与第7条『本法所称财产』定义、第16条固有财产术语混用；未核定保持未定。"
     externalFacts := ["受托人是否因承诺信托而取得该财产"] },
   fun acquiredByAcceptance => acquiredByAcceptance⟩

theorem trustPropertyByAcceptance_identity (a : FactStatus) :
    trustPropertyByAcceptance.expected a = a := by rfl

theorem trustPropertyByAcceptance_unknown_stays :
    trustPropertyByAcceptance.expected .undetermined = .undetermined := by decide

/-- 第14条第二款：管理运用处分或者其他情形取得的财产也归入信托财产（开放列举）。 -/
@[legal_model] def trustPropertyDerived : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt14p1, .companionNorm,
       "第一款因承诺取得与第二款因管理运用、处分或者其他情形取得并列，均为信托财产范围规则。"⟩]
     conclusion := "受托人因信托财产的管理运用、处分或者其他情形而取得的财产，也归入信托财产。"
     scopeNote := "『其他情形』为开放列举，不穷尽具体取得原因；未核定保持未定，不因未枚举而排除归入；不判断第14条第三、四款的流通限制。"
     externalFacts := ["受托人是否因管理运用、处分或者其他情形取得该财产"] },
   fun derivedAcquisition => derivedAcquisition⟩

theorem trustPropertyDerived_identity (a : FactStatus) :
    trustPropertyDerived.expected a = a := by rfl

theorem trustPropertyDerived_unknown_stays :
    trustPropertyDerived.expected .undetermined = .undetermined := by decide

/-- 第14条第三款：禁止流通财产不得作为信托财产（以禁止事实为触发的禁止）。 -/
@[legal_model] def prohibitedCirculationBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt14p3
     methods := [.literal]
     conclusion := "法律、行政法规禁止流通的财产，不得作为信托财产；禁止以『属于禁止流通的财产』为触发。"
     scopeNote := "禁止规范用恒等映射：仅当被禁止事实成立时禁止成立，不得取反（否则『无禁止事实反而禁止成立』语义倒置）；财产类别由外部核定，未定保持未定，不编码为准许。"
     externalFacts := ["该财产是否属于法律、行政法规禁止流通的财产"] },
   fun isProhibited => isProhibited⟩

theorem prohibitedCirculationBarred_identity (a : FactStatus) :
    prohibitedCirculationBarred.expected a = a := by rfl

theorem prohibitedCirculationBarred_unknown_stays :
    prohibitedCirculationBarred.expected .undetermined = .undetermined := by decide

/-- 第14条第四款：限制流通财产经批准后方可作为信托财产（许可必要条件合取）。 -/
@[legal_model] def restrictedCirculationPermitted : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt14p4
     methods := [.literal, .systematic]
     supporting := [⟨srcArt14p3, .companionNorm,
       "第三款禁止流通与第四款限制流通经批准后可以，是两类财产的两套规则，并列不混用。"⟩]
     conclusion := "法律、行政法规限制流通的财产，依法经有关主管部门批准后，可以作为信托财产；『属于限制流通』且『已批准』两项同时成立许可方成立。"
     scopeNote := "『可以』为裁量授权；negated 主导 and、fail-closed：未批准或未核定时许可不成立／未定；第一项 negated 表示本款许可不适用（非禁止作为信托财产）；批准主体与程序由外部核定。"
     externalFacts := ["该财产是否属于法律、行政法规限制流通的财产", "是否依法经有关主管部门批准"] },
   fun isRestricted approved => isRestricted.and approved⟩

theorem restrictedCirculationPermitted_established_iff (a b : FactStatus) :
    restrictedCirculationPermitted.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem restrictedCirculationPermitted_approval_required :
    restrictedCirculationPermitted.expected .established .negated = .negated := by decide

theorem restrictedCirculationPermitted_unknown_stays :
    restrictedCirculationPermitted.expected .established .undetermined = .undetermined := by decide

theorem restrictedCirculationPermitted_out_of_scope :
    restrictedCirculationPermitted.expected .negated .established = .negated := by decide

-- ============ 第15条 委托人终止事件下的财产与受益权分流 ============

@[legal_source] def srcArt15 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 15, "1"⟩
  quotation := "信托财产与委托人未设立信托的其他财产相区别。设立信托后，委托人死亡或者依法解散、被依法撤销、被宣告破产时，委托人是唯一受益人的，信托终止，信托财产作为其遗产或者清算财产；委托人不是唯一受益人的，信托存续，信托财产不作为其遗产或者清算财产；但作为共同受益人的委托人死亡或者依法解散、被依法撤销、被宣告破产时，其信托受益权作为其遗产或者清算财产。"

/-- 第15条：信托财产归入委托人遗产或清算财产，以『唯一受益人』且『终止事件』为条件。 -/
@[legal_model] def settlorEstateAttribution :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt15
     methods := [.literal, .systematic]
     conclusion := "设立信托后委托人发生死亡、依法解散、被依法撤销或被宣告破产，且委托人是唯一受益人时，信托终止、信托财产作为其遗产或者清算财产；委托人不是唯一受益人时信托存续、信托财产不作为其遗产或者清算财产。"
     scopeNote := "三参数依次为终止事件、是否唯一受益人、是否为共同受益人；唯一与共同为互斥事实，均由外部核定，未定保持未定、不越级推断终止或存续；共同受益人的委托人其『信托受益权』作为遗产或清算财产属另一客体，另列模型；本模型只计算信托财产的归属效果。"
     externalFacts := ["委托人是否发生法定终止事件", "委托人是否为唯一受益人", "委托人是否为共同受益人"] },
   fun event soleBeneficiary coBeneficiary => event.and (soleBeneficiary.and coBeneficiary.not)⟩

theorem settlorEstateAttribution_sole_beneficiary :
    settlorEstateAttribution.expected .established .established .negated = .established := by decide

theorem settlorEstateAttribution_not_sole_survives :
    settlorEstateAttribution.expected .established .negated .established = .negated := by decide

theorem settlorEstateAttribution_event_absent :
    settlorEstateAttribution.expected .negated .established .negated = .negated := by decide

theorem settlorEstateAttribution_unknown_stays :
    settlorEstateAttribution.expected .undetermined .established .negated = .undetermined := by decide

/-- 第15条但书：共同受益人的委托人发生终止事件时，其信托受益权作为遗产或清算财产。 -/
@[legal_model] def coBeneficiaryRightAsEstate : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt15
     methods := [.literal, .systematic]
     supporting := [⟨srcArt15, .companionNorm,
       "同条前段处理『信托财产』是否作为遗产或清算财产；但书处理『信托受益权』，二者为不同客体，分列建模（术语相对性）。"⟩]
     conclusion := "作为共同受益人的委托人发生法定终止事件时，其信托受益权作为其遗产或者清算财产。"
     scopeNote := "仅计算受益权归属效果；negated 主导 and、fail-closed：事件或共同受益人身份任一未成立／未核定时不臆断归属；不判断信托财产本身是否归入遗产（前段另列）。"
     externalFacts := ["委托人是否发生法定终止事件", "委托人是否为共同受益人"] },
   fun event coBeneficiary => event.and coBeneficiary⟩

theorem coBeneficiaryRightAsEstate_established_iff (a b : FactStatus) :
    coBeneficiaryRightAsEstate.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem coBeneficiaryRightAsEstate_sole_no :
    coBeneficiaryRightAsEstate.expected .established .negated = .negated := by decide

-- ============ 第16条 与受托人固有财产的区别及排除效果 ============

@[legal_source] def srcArt16p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 16, "1"⟩
  quotation := "信托财产与属于受托人所有的财产（以下简称固有财产）相区别，不得归入受托人的固有财产或者成为固有财产的一部分。"

@[legal_source] def srcArt16p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_016", "2001-10-01", 16, "2"⟩
  quotation := "受托人死亡或者依法解散、被依法撤销、被宣告破产而终止，信托财产不属于其遗产或者清算财产。"

/-- 第16条第一款：不得归入受托人固有财产（以归入事实为触发的禁止）。 -/
@[legal_model] def noComminglingBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt16p1
     methods := [.literal]
     conclusion := "信托财产与受托人固有财产相区别，不得归入受托人的固有财产或者成为固有财产的一部分；禁止以归入事实为触发。"
     scopeNote := "禁止规范用恒等映射，不取反；『固有财产』为本条简称，限定于受托人所有的财产，不与第7条『本法所称财产』、第14条『信托财产』混用；归入事实由外部核定，未定保持未定。"
     externalFacts := ["信托财产是否已归入受托人固有财产或成为其一部分"] },
   fun commingled => commingled⟩

theorem noComminglingBarred_identity (a : FactStatus) :
    noComminglingBarred.expected a = a := by rfl

theorem noComminglingBarred_unknown_stays :
    noComminglingBarred.expected .undetermined = .undetermined := by decide

/-- 第16条第二款：受托人终止时信托财产不属于其遗产或清算财产（排除效果）。 -/
@[legal_model] def trusteeEstateExcluded : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt16p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt15, .companionNorm,
       "第15条处理委托人终止事件下信托财产是否作为遗产或清算财产；本条处理受托人终止事件的排除效果，主体相对性分列。"⟩]
     conclusion := "受托人死亡或者依法解散、被依法撤销、被宣告破产而终止，信托财产不属于其遗产或者清算财产；排除效果以该终止事件为触发。"
     scopeNote := "返回的是『不属于遗产或清算财产』这一排除效果是否成立，不是『属于』的肯定义务；事件未成立时仅表示本款排除效果未被触发，不表示信托财产属于其遗产；事件由外部核定，未定保持未定。"
     externalFacts := ["受托人是否因死亡、依法解散、被依法撤销或被宣告破产而终止"] },
   fun trusteeTerminated => trusteeTerminated⟩

theorem trusteeEstateExcluded_identity (a : FactStatus) :
    trusteeEstateExcluded.expected a = a := by rfl

theorem trusteeEstateExcluded_unknown_stays :
    trusteeEstateExcluded.expected .undetermined = .undetermined := by decide

theorem trusteeEstateExcluded_event_absent :
    trusteeEstateExcluded.expected .negated = .negated := by decide

end CnLaw.Semantics.CivilCommercial.Trust.EstablishmentAndProperty
