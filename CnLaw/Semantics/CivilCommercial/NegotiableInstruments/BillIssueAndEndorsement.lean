import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国票据法 — 汇票出票、记载事项与背书转让（第19—28条）

1995-05-10 第八届全国人大常委会第十三次会议通过；2004-08-28 第十届全国人大常委会
第十一次会议《关于修改〈中华人民共和国票据法〉的决定》修正，现行版本全法 110 条，
2004-08-28 施行。

原文逐字核对仓库固定镜像的逐条规范层（CnLawNational.N.CivilCommercial.S009，
Layer-1 骨架与 Layer-2 霍菲尔德规范层，施行日 2004-08-28，锚点
lexifina/china-law@8cfb75cfc5）。中国人大网未检出第19—28条在线逐字页，
中国政府网旧公报链接跳转首页，故以该固定镜像为逐字基准并在映射披露。

版本陷阱提示：第19—28条系票据法第二章第一节「汇票」出票与背书规则，
自 1995 通过以来 2004 修正未触及本区间条文（2004 修正主要涉及第73、74条），
条号无位移。第17条票据权利时效、第40/61/63条提示承兑与追索、
第61—72条追索权、第107条期间计算已有独立专题，本专题不重证。

本专题只核第19—28条共十条：第19条汇票定义与银行/商业汇票分类；
第20条出票=签发+交付；第21条真实委托付款关系与资金来源羁束义务、
禁止无对价骗取资金；第22条七项绝对必要记载事项与缺一无效；
第23条任意记载事项清楚明确要求与三项法定推定（未记载付款日期/付款地/出票地）；
第24条可记载其他事项但不具汇票效力；第25条付款日期四种形式择一与到期日；
第26条出票人保证承兑付款责任与清偿前提；第27条持票人转让权、出票人
「不得转让」记载的禁止效力、背书并交付；第28条粘单授权与粘接处签章义务。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第20条出票须「签发」与「交付」两要件合取，negated 主导，缺一不成立（fail-closed）。
2. 第21条真实委托付款关系与可靠资金来源两项羁束义务合取，缺一违反；
   无对价骗取资金为禁止规范，对「骗取」取反，不静默当作授权。
3. 第22条七项绝对记载事项须全部具备方为有效（all 合取，negated 主导）；
   缺任一项即「汇票无效」（fail-closed）。镜像 quotation 止于引导句
   「汇票必须记载下列事项：」，七项完整列举取自同 Item 的 predicate 字段
   （镜像内逐字子串），作为 externalFacts 与 supporting，不虚构引文字句。
4. 第23条「应当清楚、明确」为羁束义务；三项「未记载……为……」是法定补充推定，
   不是对未记载的禁止，也不是授权——按「未记载事实为输入、法定替代值为输出」
   建模，未记载状态（negated 已核定未记载）方触发推定，未核定（undetermined）
   保持未定，避免把事实未定误编码为已触发推定。
5. 第24条「可以记载其他事项」为授权，「不具有汇票上的效力」为效力否定，
   两者分列；「本法规定事项以外」为开放列举，不臆断具体范围，不把范围外编码为禁止。
6. 第25条付款日期四种形式为法定明列的择一（or 主导），established 主导；
   仅列明四种，不臆断第五种；「可以……之一」为选择授权非强制。
7. 第26条保证承兑付款为羁束义务，以「签发汇票后」为必要条件（fail-closed）；
   清偿责任以「得不到承兑或者付款」为触发（or 主导，二者其一即触发）。
8. 第27条持票人转让/授权为授权；出票人记载「不得转让」为禁止规范，对转让取反
   （术语相对性：持票人转让权 vs 出票人记载禁止，主体与效力分列）；
   转让须「背书」并「交付」两要件合取（fail-closed）；背书定义独立建模。
9. 第28条加附粘单为授权；粘单第一记载人粘接处签章为羁束义务。

术语相对性：「出票」（第20条法律行为）、「背书」（第27条法律行为）、
「汇票」（第19条票据类型）均限定在票据法本专题命名空间，不与民法「交付」、
海商法「背书」等异义术语共享全局谓词。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
签发、交付、记载、承兑、付款等事实均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillIssueAndEndorsement
open CnLaw CnLaw.Organization

-- ============ 第19条 汇票定义与分类 ============

@[legal_source] def srcArt19def : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 19, "1"⟩
  quotation := "汇票是出票人签发的，委托付款人在见票时或者在指定日期无条件支付确定的金额给收款人或者持票人的票据。"

@[legal_source] def srcArt19kind : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 19, "2"⟩
  quotation := "汇票分为银行汇票和商业汇票。"

/-- 第19条：汇票类型（银行汇票/商业汇票），明列二分类。 -/
@[legal_model] inductive BillKind where
  | bank | commercial
  deriving DecidableEq

/-- 第19条汇票成立：出票人签发、委托付款、无条件支付三项合取（定义性要件）。 -/
@[legal_model] def billDefined : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt19def
     methods := [.literal]
     conclusion := "汇票是出票人签发的，委托付款人在见票时或者在指定日期无条件支付确定金额给收款人或持票人的票据。"
     scopeNote := "定义性要件三项合取，negated 主导；只判断是否满足票据法汇票定义，不判断具体票据真伪；三项事实外部核定。"
     externalFacts := ["是否出票人签发", "是否委托付款人在见票时或指定日期付款", "是否无条件支付确定金额给收款人或持票人"] },
   fun issued entrusted unconditional => (issued.and entrusted).and unconditional⟩

theorem billDefined_established_iff (a b c : FactStatus) :
    billDefined.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem billDefined_negated_dominates (a b c : FactStatus) :
    billDefined.expected .negated b c = .negated ∧
      billDefined.expected a .negated c = .negated ∧
        billDefined.expected a b .negated = .negated := by
  cases a <;> cases b <;> cases c <;> decide

-- ============ 第20条 出票=签发+交付 ============

@[legal_source] def srcArt20 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 20, "1"⟩
  quotation := "出票是指出票人签发票据并将其交付给收款人的票据行为。"

/-- 第20条：出票须签发与交付两要件合取，缺一不成立（fail-closed）。 -/
@[legal_model] def issuanceComplete : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt20
     methods := [.literal]
     conclusion := "出票是指出票人签发票据并将其交付给收款人的票据行为。"
     scopeNote := "签发与交付两项合取，negated 主导；缺一不成立（fail-closed）；是否签发、是否交付外部核定。"
     externalFacts := ["出票人是否已签发票据", "是否已将票据交付给收款人"] },
   fun signed delivered => signed.and delivered⟩

theorem issuanceComplete_established_iff (a b : FactStatus) :
    issuanceComplete.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem issuanceComplete_fail_closed (a b : FactStatus) :
    issuanceComplete.expected .negated b = .negated ∧
      issuanceComplete.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem issuanceComplete_both_undetermined :
    issuanceComplete.expected .undetermined .undetermined = .undetermined := by decide

-- ============ 第21条 资金来源义务与禁止骗取 ============

@[legal_source] def srcArt21duty : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 21, "1"⟩
  quotation := "汇票的出票人必须与付款人具有真实的委托付款关系，并且具有支付汇票金额的可靠资金来源。"

@[legal_source] def srcArt21proh : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 21, "2"⟩
  quotation := "不得签发无对价的汇票用以骗取银行或者其他票据当事人的资金。"

/-- 第21条第一款：真实委托付款关系与可靠资金来源两项羁束义务合取。 -/
@[legal_model] def fundingSourceRequired : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt21duty
     methods := [.literal]
     conclusion := "汇票出票人必须与付款人具有真实的委托付款关系，并且具有支付汇票金额的可靠资金来源。"
     scopeNote := "两项羁束义务合取，negated 主导；缺一即违反；事实是否满足外部核定，不臆断实际资金。"
     externalFacts := ["出票人与付款人是否具有真实委托付款关系", "是否具有支付汇票金额的可靠资金来源"] },
   fun trueEntrust reliableFunds => trueEntrust.and reliableFunds⟩

theorem fundingSourceRequired_established_iff (a b : FactStatus) :
    fundingSourceRequired.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem fundingSourceRequired_fail_closed (a b : FactStatus) :
    fundingSourceRequired.expected .negated b = .negated ∧
      fundingSourceRequired.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第21条第二款：签发无对价汇票骗取资金为禁止规范，对骗取取反。 -/
@[legal_model] def noValueFraudProhibited : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt21proh
     methods := [.literal]
     conclusion := "不得签发无对价的汇票用以骗取银行或者其他票据当事人的资金。"
     scopeNote := "对『无对价签发并骗取资金』取反；禁止规范不编码为授权；是否骗取外部核定。"
     externalFacts := ["是否签发无对价汇票并骗取银行或其他票据当事人资金"] },
   fun fraud => fraud.not⟩

theorem noValueFraudProhibited_established_iff (a : FactStatus) :
    noValueFraudProhibited.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem noValueFraudProhibited_fraud_negates_compliance :
    noValueFraudProhibited.expected .established = .negated := by decide

-- ============ 第22条 绝对必要记载事项 ============

@[legal_source] def srcArt22lead : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 22, "1"⟩
  quotation := "汇票必须记载下列事项："

@[legal_source] def srcArt22items : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 22, "1"⟩
  quotation := "表明“汇票”的字样；无条件支付的委托；确定的金额；付款人名称；收款人名称；出票日期；出票人签章"

@[legal_source] def srcArt22invalid : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 22, "2"⟩
  quotation := "汇票上未记载前款规定事项之一的，汇票无效。"

/-- 第22条：七项绝对必要记载事项全部具备方为有效（all 合取，negated 主导）。 -/
@[legal_model] def mandatoryItemsComplete : LegalModel (List FactStatus → FactStatus) :=
  ⟨{ source := srcArt22lead
     methods := [.literal]
     supporting := [⟨srcArt22items, .relatedProvision,
       "七项绝对记载事项完整列举取自同 Item 的 predicate 字段（镜像内逐字子串）：表明『汇票』的字样、无条件支付的委托、确定的金额、付款人名称、收款人名称、出票日期、出票人签章。"⟩]
     conclusion := "汇票必须记载表明『汇票』的字样、无条件支付的委托、确定的金额、付款人名称、收款人名称、出票日期、出票人签章七项事项。"
     scopeNote := "七项全部具备方为有效（all 合取，negated 主导）；任一项未记载即无效（fail-closed）；镜像 quotation 止于引导句，七项取自 predicate 逐字子串。"
     assumptions := ["输入列表按法定七项顺序对应；列表长度应为7；清单完整性由映射披露并外部核定。"]
     externalFacts := ["七项必要事项各自的记载状态"] },
   FactStatus.all⟩

theorem mandatoryItemsComplete_all_established :
    mandatoryItemsComplete.expected [.established, .established, .established,
      .established, .established, .established, .established] = .established := by decide

theorem mandatoryItemsComplete_one_missing_negated :
    mandatoryItemsComplete.expected [.established, .negated, .established,
      .established, .established, .established, .established] = .negated := by decide

theorem mandatoryItemsComplete_one_undetermined :
    mandatoryItemsComplete.expected [.established, .undetermined, .established,
      .established, .established, .established, .established] = .undetermined := by decide

/-- 第22条第二款：缺任一绝对记载事项即汇票无效——对「全部具备」取反。 -/
@[legal_model] def billInvalidIfItemMissing : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt22invalid
     methods := [.literal]
     supporting := [⟨srcArt22lead, .relatedProvision,
       "『前款规定事项』即第22条第一款七项绝对必要记载事项。"⟩]
     conclusion := "汇票上未记载前款规定事项之一的，汇票无效。"
     scopeNote := "输入为『七项全部具备』状态，输出为有效性；缺一（全部具备为 negated）即无效；对已全部具备取反得 negated 表示不无效。"
     externalFacts := ["七项必要事项是否全部具备"] },
   fun allPresent => allPresent.not⟩

theorem billInvalidIfItemMissing_established_iff (a : FactStatus) :
    billInvalidIfItemMissing.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem billInvalidIfItemMissing_all_present_not_invalid :
    billInvalidIfItemMissing.expected .established = .negated := by decide

-- ============ 第23条 清楚明确义务与法定推定 ============

@[legal_source] def srcArt23clear : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 23, "1"⟩
  quotation := "汇票上记载付款日期、付款地、出票地等事项的，应当清楚、明确。"

@[legal_source] def srcArt23date : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 23, "2"⟩
  quotation := "汇票上未记载付款日期的，为见票即付。"

@[legal_source] def srcArt23place : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 23, "3"⟩
  quotation := "汇票上未记载付款地的，付款人的营业场所、住所或者经常居住地为付款地。"

@[legal_source] def srcArt23issue : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 23, "4"⟩
  quotation := "汇票上未记载出票地的，出票人的营业场所、住所或者经常居住地为出票地。"

/-- 第23条第一款：付款日期、付款地、出票地记载须清楚明确（羁束义务）。 -/
@[legal_model] def optionalItemClarityRequired : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt23clear
     methods := [.literal]
     conclusion := "汇票上记载付款日期、付款地、出票地等事项的，应当清楚、明确。"
     scopeNote := "清楚明确为羁束义务，三项合取；只有实际记载该等事项时才生清楚明确要求（未记载时由后续款法定推定处理）；是否记载及是否清楚外部核定。"
     externalFacts := ["付款日期记载是否清楚明确", "付款地记载是否清楚明确", "出票地记载是否清楚明确"] },
   fun dateClr placeClr issueClr => (dateClr.and placeClr).and issueClr⟩

theorem optionalItemClarityRequired_established_iff (a b c : FactStatus) :
    optionalItemClarityRequired.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem optionalItemClarityRequired_fail_closed (a b c : FactStatus) :
    optionalItemClarityRequired.expected .negated b c = .negated ∧
      optionalItemClarityRequired.expected a .negated c = .negated ∧
        optionalItemClarityRequired.expected a b .negated = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-- 第23条第二款：未记载付款日期→见票即付（法定补充推定，非禁止非授权）。 -/
@[legal_model] def paymentDateDefault : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt23date
     methods := [.literal, .systematic]
     conclusion := "汇票上未记载付款日期的，为见票即付。"
     scopeNote := "输入为『已核定未记载付款日期』状态：negated 表示确未记载，触发见票即付推定；established 表示已记载则不触发（输出 negated）；undetermined 表示事实未核定，保持未定，不误触发推定。"
     externalFacts := ["是否已核定未记载付款日期"] },
   fun notRecorded => notRecorded⟩

theorem paymentDateDefault_trigger_on_confirmed_absence :
    paymentDateDefault.expected .negated = .established := by decide

theorem paymentDateDefault_not_trigger_on_recorded :
    paymentDateDefault.expected .established = .negated := by decide

theorem paymentDateDefault_undetermined_stays :
    paymentDateDefault.expected .undetermined = .undetermined := by decide

-- ============ 第24条 其他事项授权与效力否定 ============

@[legal_source] def srcArt24 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 24, "1"⟩
  quotation := "汇票上可以记载本法规定事项以外的其他出票事项，但是该记载事项不具有汇票上的效力。"

/-- 第24条：可记载其他出票事项（授权）但该记载不具汇票效力（效力否定），分列。 -/
@[legal_model] def otherItemNoEffect : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt24
     methods := [.literal]
     conclusion := "汇票上可以记载本法规定事项以外的其他出票事项，但是该记载事项不具有汇票上的效力。"
     scopeNote := "授权记载与效力否定分列：本模型表达『即使其他事项已记载（established），其汇票效力仍为 negated』；『本法规定事项以外』为开放列举，不臆断范围，不编码为禁止记载。"
     externalFacts := ["是否存在本法规定事项以外的其他出票事项记载"] },
   fun recorded => recorded.not⟩

theorem otherItemNoEffect_recorded_no_effect :
    otherItemNoEffect.expected .established = .negated := by decide

theorem otherItemNoEffect_not_recorded_no_effect_status :
    otherItemNoEffect.expected .negated = .established := by decide

theorem otherItemNoEffect_undetermined_stays :
    otherItemNoEffect.expected .undetermined = .undetermined := by decide

-- ============ 第25条 付款日期形式择一 ============

@[legal_source] def srcArt25lead : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 25, "1"⟩
  quotation := "付款日期可以按照下列形式之一记载："

@[legal_source] def srcArt25forms : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 25, "1"⟩
  quotation := "见票即付、定日付款、出票后定期付款、见票后定期付款"

@[legal_source] def srcArt25due : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 25, "2"⟩
  quotation := "前款规定的付款日期为汇票到期日。"

/-- 第25条付款日期四种明列形式。 -/
@[legal_model] inductive PaymentDateForm where
  | atSight | fixedDate | afterIssue | afterSight
  deriving DecidableEq

/-- 第25条：付款日期四种法定形式择一（or 主导，established 主导）。 -/
@[legal_model] def paymentDateFormValid : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt25lead
     methods := [.literal]
     supporting := [⟨srcArt25forms, .relatedProvision,
       "四种法定形式取自镜像 predicate 逐字子串：见票即付、定日付款、出票后定期付款、见票后定期付款。"⟩]
     conclusion := "付款日期可以按见票即付、定日付款、出票后定期付款、见票后定期付款四种形式之一记载。"
     scopeNote := "四种法定明列择一，or 主导（established 主导）；至少一种成立即合法定形式；不臆断第五种；『可以……之一』为选择授权非强制。"
     assumptions := ["四种形式为穷尽明列，输入为各形式是否被采用的核定状态。"]
     externalFacts := ["付款日期实际采用的形式"] },
   fun a b c d => ((a.or b).or c).or d⟩

theorem paymentDateFormValid_any_established (a b c d : FactStatus) :
    a = .established ∨ b = .established ∨ c = .established ∨ d = .established →
      paymentDateFormValid.expected a b c d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem paymentDateFormValid_all_negated :
    paymentDateFormValid.expected .negated .negated .negated .negated = .negated := by decide

theorem paymentDateFormValid_all_undetermined :
    paymentDateFormValid.expected .undetermined .undetermined .undetermined .undetermined = .undetermined := by decide

/-- 第25条第二款：付款日期即汇票到期日（定义性恒等）。 -/
@[legal_source] def srcArt25due2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 25, "2"⟩
  quotation := "前款规定的付款日期为汇票到期日。"

@[legal_model] def dueDateIsPaymentDate : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt25due2
     methods := [.literal]
     conclusion := "前款规定的付款日期为汇票到期日。"
     scopeNote := "付款日期与到期日同一（恒等映射）；不引入与付款日期不同的独立到期日计算。" },
   fun paymentDate => paymentDate⟩

theorem dueDateIsPaymentDate_identity (a : FactStatus) :
    dueDateIsPaymentDate.expected a = a := by rfl

-- ============ 第26条 出票人保证责任 ============

@[legal_source] def srcArt26 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 26, "1"⟩
  quotation := "出票人签发汇票后，即承担保证该汇票承兑和付款的责任。出票人在汇票得不到承兑或者付款时，应当向持票人清偿本法第七十条、第七十一条规定的金额和费用。"

/-- 第26条：出票人签发后承担保证承兑付款责任，以签发为必要条件（fail-closed）。 -/
@[legal_model] def drawerGuaranteeDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt26
     methods := [.literal]
     conclusion := "出票人签发汇票后，即承担保证该汇票承兑和付款的责任。"
     scopeNote := "签发为必要条件：已签发方生保证责任；未签发时不生此责任（范围外返回 negated 不是义务违反）；是否签发外部核定。"
     externalFacts := ["出票人是否已签发汇票"] },
   fun issued => issued⟩

theorem drawerGuaranteeDuty_identity (a : FactStatus) :
    drawerGuaranteeDuty.expected a = a := by rfl

theorem drawerGuaranteeDuty_not_issued_no_duty :
    drawerGuaranteeDuty.expected .negated = .negated := by decide

/-- 第26条：清偿责任以「得不到承兑或者付款」为触发（or 主导）。 -/
@[legal_model] def drawerLiquidationTrigger : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt26
     methods := [.literal]
     conclusion := "出票人在汇票得不到承兑或者付款时，应当向持票人清偿第七十条、第七十一条规定的金额和费用。"
     scopeNote := "『得不到承兑』与『得不到付款』两项触发择一（or 主导），其一成立即触发清偿；二者均未成立则不触发；承兑付款结果外部核定。不计算第70/71条具体数额（另属专题）。"
     externalFacts := ["汇票是否得不到承兑", "汇票是否得不到付款"] },
   fun noAcceptance noPayment => noAcceptance.or noPayment⟩

theorem drawerLiquidationTrigger_established_iff (a b : FactStatus) :
    drawerLiquidationTrigger.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem drawerLiquidationTrigger_both_negated :
    drawerLiquidationTrigger.expected .negated .negated = .negated := by decide

theorem drawerLiquidationTrigger_one_undetermined_one_established :
    drawerLiquidationTrigger.expected .undetermined .established = .established := by decide

-- ============ 第27条 转让权、不得转让、背书交付 ============

@[legal_source] def srcArt27transfer : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 27, "1"⟩
  quotation := "持票人可以将汇票权利转让给他人或者将一定的汇票权利授予他人行使。"

@[legal_source] def srcArt27proh : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 27, "2"⟩
  quotation := "出票人在汇票上记载“不得转让”字样的，汇票不得转让。"

@[legal_source] def srcArt27endorse : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 27, "3"⟩
  quotation := "持票人行使第一款规定的权利时，应当背书并交付汇票。"

@[legal_source] def srcArt27def : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 27, "4"⟩
  quotation := "背书是指在票据背面或者粘单上记载有关事项并签章的票据行为。"

/-- 第27条：出票人记载「不得转让」为禁止规范，对转让取反（术语相对性：出票人记载）。 -/
@[legal_model] def transferRestrictedByDrawer : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt27proh
     methods := [.literal]
     supporting := [⟨srcArt27transfer, .companionNorm,
       "持票人转让权（授权）与出票人『不得转让』记载（禁止）主体不同、效力相反，术语相对性分列，不共享单一谓词。"⟩]
     conclusion := "出票人在汇票上记载『不得转让』字样的，汇票不得转让。"
     scopeNote := "输入为『出票人已记载不得转让』状态：established（确已记载）→转让被禁止（本模型输出 negated 表示转让不得为）；未记载时保持未定，不编码为强制转让；是否记载外部核定。"
     externalFacts := ["出票人是否在汇票上记载『不得转让』字样"] },
   fun notTransferRecorded => notTransferRecorded.not⟩

theorem transferRestrictedByDrawer_recorded_bars_transfer :
    transferRestrictedByDrawer.expected .established = .negated := by decide

theorem transferRestrictedByDrawer_established_iff (a : FactStatus) :
    transferRestrictedByDrawer.expected a = .established ↔ a = .negated := by
  cases a <;> decide

/-- 第27条：转让须背书并交付两要件合取（fail-closed）。 -/
@[legal_model] def transferRequiresEndorseAndDeliver : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt27endorse
     methods := [.literal]
     supporting := [⟨srcArt27def, .relatedProvision,
       "背书定义为在票据背面或粘单上记载有关事项并签章的票据行为，是背书要件的内容来源。"⟩]
     conclusion := "持票人行使转让权时，应当背书并交付汇票。"
     scopeNote := "背书（含签章）与交付两项合取，negated 主导；缺一转让行为不成立（fail-closed）；是否背书、是否交付外部核定。"
     externalFacts := ["持票人是否已背书并签章", "是否已交付汇票"] },
   fun endorsed delivered => endorsed.and delivered⟩

theorem transferRequiresEndorseAndDeliver_established_iff (a b : FactStatus) :
    transferRequiresEndorseAndDeliver.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem transferRequiresEndorseAndDeliver_fail_closed (a b : FactStatus) :
    transferRequiresEndorseAndDeliver.expected .negated b = .negated ∧
      transferRequiresEndorseAndDeliver.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

-- ============ 第28条 粘单与签章义务 ============

@[legal_source] def srcArt28slip : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 28, "1"⟩
  quotation := "票据凭证不能满足背书人记载事项的需要，可以加附粘单，粘附于票据凭证上。"

@[legal_source] def srcArt28sign : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 28, "2"⟩
  quotation := "粘单上的第一记载人，应当在汇票和粘单的粘接处签章。"

/-- 第28条：粘单第一记载人须在汇票和粘单粘接处签章（羁束义务）。 -/
@[legal_model] def slipFirstSignerDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt28sign
     methods := [.literal]
     supporting := [⟨srcArt28slip, .relatedProvision,
       "加附粘单为授权（票据凭证不足时『可以』加附），本模型约束粘单第一记载人的签章义务。"⟩]
     conclusion := "粘单上的第一记载人，应当在汇票和粘单的粘接处签章。"
     scopeNote := "『在汇票和粘单的粘接处』与『签章』合取，negated 主导；缺一未尽义务；是否签章、是否在粘接处外部核定。"
     externalFacts := ["是否系粘单第一记载人并在粘接处签章"] },
   fun atJunction signed => atJunction.and signed⟩

theorem slipFirstSignerDuty_established_iff (a b : FactStatus) :
    slipFirstSignerDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem slipFirstSignerDuty_fail_closed (a b : FactStatus) :
    slipFirstSignerDuty.expected .negated b = .negated ∧
      slipFirstSignerDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

end CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillIssueAndEndorsement
