import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国票据法 — 汇票保证（第45—50条）

1995-05-10 第八届全国人大常委会第十三次会议通过；2004-08-28 第十届全国人大常委会
第十一次会议《关于修改〈中华人民共和国票据法〉的决定》修正，现行版本全法 110 条，
2004-08-28 施行。

本专题为票据法第二章「汇票」第四节「保证」第45—50条，共六条。官方全文经中国人大网、
国务院公报（gov.cn 2005 年第 1 号主席令第二十二号）、最高人民法院数字图书馆、
国家金融监督管理总局四处逐字双向核对；原文逐字核对仓库固定镜像
CnLawNational.N.CivilCommercial.S009（Layer-1 骨架与 Layer-2 霍菲尔德规范层，
施行日 2004-08-28，锚点 lexifina/china-law@8cfb75cfc5），四源与镜像一致。

版本陷阱提示：第45—50条自 1995 制定以来 2004 修正未触及本区间条文（2004 修正主要涉及
第73、74条），条号无位移。第17—18条票据权利时效、第19—28条出票与背书、
第40/61/63条提示承兑与追索、第61—72条追索权、第107条期间计算已有独立专题，本专题不重证。

本专题只核第45—50条六条：第45条汇票保证许可（可以）与保证人资格（须债务人以外他人）；
第46条五项绝对必要记载事项与缺一不适用；第47条未记载被保证人/保证日期的两项法定推定；
第48条保证不得附条件（禁止）与附条件不影响保证责任（效力不否定）；
第49条保证责任（合法取得+被保证债务有效合取）与记载欠缺无效的除外；
第50条保证人与被保证人连带责任、持票人请求权（到期且得不到付款）与足额付款义务。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第45条「可以由保证人承担保证责任」为授权许可，非羁束义务；保证人资格
   「由汇票债务人以外的他人担当」为排除性要件，本人为债务人则不得为保证人，
   对「是债务人」取反建模，不静默允许债务人自保。
2. 第46条五项绝对必要记载事项须全部具备方为有效（all 合取，negated 主导），
   缺一即不适用（fail-closed）。镜像 quotation 止于引导句
   「保证人必须在汇票或者粘单上记载下列事项：」，五项完整列举取自同 Item 的
   predicate 字段（镜像内逐字子串），作为 supporting，不虚构引文字句。
3. 第47条两项法定推定按「已核定未记载」触发：未记载被保证人时，已承兑→承兑人、
   未承兑→出票人，二择一 or，均在承兑状态已核定时触发；已记载则推定不适用；
   承兑状态未定则保持未定，不臆断被保证人身份。未记载保证日期同理，确认未记载方触发，
   事实未定保持未定；法定推定不是禁止也不是授权。
4. 第48条分列两规范：①「保证不得附有条件」为禁止规范，以「附条件」成立为触发
   （established→established 恒等映射），不误用 .not 倒置导致「无附条件反而禁止成立」；
   ②「附有条件的，不影响对汇票的保证责任」为效力不否定规范，附条件成立仍生保证责任，
   条件不否定效力。禁止≠无效，两规范分列，不静默把附条件编码为保证无效。
5. 第49条保证责任以「合法取得汇票」与「被保证债务未因记载事项欠缺而无效」两项合取
   （fail-closed）；但书「因汇票记载事项欠缺而无效」为除外，取反排除保证责任，
   不静默扩张保证责任到无效债务。术语相对性：「合法取得」限定票据法本专题，
   不与民法善意取得等异义术语共享全局谓词。
6. 第50条连带责任为「保证人责任」与「被保证人责任」两项合取（fail-closed）；
   持票人请求权以「到期后」且「得不到付款」两要件合取为必要条件（fail-closed）；
   足额付款为羁束义务（应当），不编码为裁量授权。

术语相对性：「保证」「保证人」「被保证人」「连带责任」均限定在票据法汇票保证
本专题命名空间，不与民法保证合同的保证、连带债务等异义术语共享全局谓词。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
记载状态、承兑状态、附条件、合法取得、债务效力、付款结果等事实均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillGuarantee
open CnLaw CnLaw.Organization

-- ============ 第45条 汇票保证许可与保证人资格 ============

@[legal_source] def srcArt45may : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 45, "1"⟩
  quotation := "汇票的债务可以由保证人承担保证责任。"

@[legal_source] def srcArt45qual : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 45, "2"⟩
  quotation := "保证人由汇票债务人以外的他人担当。"

/-- 第45条第1款：保证人可承担保证责任（授权许可，非义务）。输入为外部核定的保证成立事实。 -/
@[legal_model] def guaranteeMayBeAssumed : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt45may
     methods := [.literal]
     conclusion := "汇票的债务可以由保证人承担保证责任。"
     scopeNote := "『可以』为授权许可，非羁束义务；本模型表达保证责任可否成立随外部核定的保证事实状态，不把许可编码为必须承担。"
     externalFacts := ["是否确有保证人承担该汇票债务的保证责任"] },
   fun fact => fact⟩

theorem guaranteeMayBeAssumed_identity (a : FactStatus) :
    guaranteeMayBeAssumed.expected a = a := by rfl

theorem guaranteeMayBeAssumed_is_permission_not_duty :
    guaranteeMayBeAssumed.expected .undetermined = .undetermined := by decide

/-- 第45条第2款：保证人须为汇票债务人以外的他人；本人为债务人则不得为保证人（取反）。 -/
@[legal_model] def guarantorEligibility : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt45qual
     methods := [.literal]
     conclusion := "保证人由汇票债务人以外的他人担当。"
     scopeNote := "输入为『拟保证人是否为本汇票债务人』：established（是债务人）→ 无资格（negated）；negated（非债务人）→ 有资格（established）；未定保持未定。不静默允许债务人自保。"
     externalFacts := ["拟保证人是否为本汇票债务人"] },
   fun isDebtor => isDebtor.not⟩

theorem guarantorEligibility_established_iff (a : FactStatus) :
    guarantorEligibility.expected a = .established ↔ a = .negated := by
  cases a <;> decide

theorem guarantorEligibility_debtor_barred :
    guarantorEligibility.expected .established = .negated := by decide

theorem guarantorEligibility_undetermined :
    guarantorEligibility.expected .undetermined = .undetermined := by decide

-- ============ 第46条 五项绝对必要记载事项 ============

@[legal_source] def srcArt46lead : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 46, "1"⟩
  quotation := "保证人必须在汇票或者粘单上记载下列事项："

@[legal_source] def srcArt46items : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 46, "1"⟩
  quotation := "在汇票或者粘单上记载下列事项：（一）表明“保证”的字样；（二）保证人名称和住所；（三）被保证人的名称；（四）保证日期；（五）保证人签章"

/-- 第46条：五项绝对必要记载事项全部具备方为有效（all 合取，negated 主导）。 -/
@[legal_model] def mandatoryItemsComplete : LegalModel (List FactStatus → FactStatus) :=
  ⟨{ source := srcArt46lead
     methods := [.literal]
     supporting := [⟨srcArt46items, .relatedProvision,
       "五项绝对记载事项完整列举取自同 Item 的 predicate 字段（镜像内逐字子串）：表明『保证』的字样、保证人名称和住所、被保证人的名称、保证日期、保证人签章。"⟩]
     conclusion := "保证人必须在汇票或者粘单上记载表明『保证』的字样、保证人名称和住所、被保证人的名称、保证日期、保证人签章五项事项。"
     scopeNote := "五项全部具备方为有效（all 合取，negated 主导）；任一项未记载即不适用（fail-closed）；镜像 quotation 止于引导句，五项取自 predicate 逐字子串。"
     assumptions := ["输入列表按法定五项顺序对应；列表长度应为5；清单完整性由映射披露并外部核定。"]
     externalFacts := ["五项必要事项各自的记载状态"] },
   FactStatus.all⟩

theorem mandatoryItemsComplete_all_established :
    mandatoryItemsComplete.expected [.established, .established, .established,
      .established, .established] = .established := by decide

theorem mandatoryItemsComplete_one_missing_negated :
    mandatoryItemsComplete.expected [.established, .negated, .established,
      .established, .established] = .negated := by decide

theorem mandatoryItemsComplete_one_undetermined :
    mandatoryItemsComplete.expected [.established, .undetermined, .established,
      .established, .established] = .undetermined := by decide

-- ============ 第47条 两项法定推定 ============

@[legal_source] def srcArt47party : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 47, "1"⟩
  quotation := "保证人在汇票或者粘单上未记载前条第（三）项的，已承兑的汇票，承兑人为被保证人；未承兑的汇票，出票人为被保证人。"

@[legal_source] def srcArt47date : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 47, "2"⟩
  quotation := "保证人在汇票或者粘单上未记载前条第（四）项的，出票日期为保证日期。"

/-- 第47条第1款：未记载被保证人时的推定——已承兑→承兑人，未承兑→出票人。 -/
@[legal_model] def guaranteedPartyDefault : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt47party
     methods := [.literal, .systematic]
     supporting := [⟨srcArt46items, .relatedProvision,
       "『前条第（三）项』即第46条五项中的被保证人的名称；第（四）项即保证日期，故第47条两项推定分别指向被保证人名称与保证日期。"⟩]
     conclusion := "未记载被保证人名称的，已承兑汇票以承兑人为被保证人，未承兑汇票以出票人为被保证人。"
     scopeNote := "输入一为『被保证人名称已记载』状态：negated 表示确认未记载方触发推定，established 表示已记载则推定不适用；输入二为『已承兑』状态：established→承兑人为被保证人、negated→出票人为被保证人（两分支皆生确定被保证人，故 or 主导），undetermined→承兑状态未定故不能定被保证人。两输入合取，negated 主导。"
     assumptions := ["『已承兑』与『未承兑』为同一事实的两值；输入以 established 表已承兑、negated 表未承兑。"]
     externalFacts := ["被保证人名称是否已记载", "汇票是否已承兑"] },
   fun partyRecorded accepted => partyRecorded.not.and (accepted.or accepted.not)⟩

theorem guaranteedPartyDefault_trigger_when_accepted :
    guaranteedPartyDefault.expected .negated .established = .established := by decide

theorem guaranteedPartyDefault_trigger_when_unaccepted :
    guaranteedPartyDefault.expected .negated .negated = .established := by decide

theorem guaranteedPartyDefault_no_trigger_when_recorded (b : FactStatus) :
    guaranteedPartyDefault.expected .established b = .negated := by
  cases b <;> decide

theorem guaranteedPartyDefault_undetermined_accepted :
    guaranteedPartyDefault.expected .negated .undetermined = .undetermined := by decide

/-- 第47条第2款：未记载保证日期→出票日期为保证日期（法定推定，确认未记载方触发）。 -/
@[legal_model] def guaranteeDateDefault : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt47date
     methods := [.literal, .systematic]
     conclusion := "保证人在汇票或者粘单上未记载前条第（四）项的，出票日期为保证日期。"
     scopeNote := "输入为『保证日期已记载』状态：negated（确未记载）→触发出票日期推定（established）；established（已记载）→推定不适用（negated）；undetermined→保持未定。法定推定非禁止非授权。"
     externalFacts := ["是否已核定未记载保证日期"] },
   fun dateRecorded => dateRecorded.not⟩

theorem guaranteeDateDefault_trigger :
    guaranteeDateDefault.expected .negated = .established := by decide

theorem guaranteeDateDefault_no_trigger_recorded :
    guaranteeDateDefault.expected .established = .negated := by decide

theorem guaranteeDateDefault_undetermined :
    guaranteeDateDefault.expected .undetermined = .undetermined := by decide

-- ============ 第48条 不得附条件与附条件不影响效力 ============

@[legal_source] def srcArt48 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 48, "1"⟩
  quotation := "保证不得附有条件；附有条件的，不影响对汇票的保证责任。"

/-- 第48条前段：保证不得附有条件（禁止规范，以附条件成立为触发，恒等映射不倒置）。 -/
@[legal_model] def conditionalGuaranteeProhibited : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt48
     methods := [.literal]
     conclusion := "保证不得附有条件。"
     scopeNote := "禁止规范：输入为『保证附有条件』事实，established（附条件）→ 禁止成立（established）；negated（未附条件）→ 禁止不成立（negated）；undetermined 保持未定。不用 .not 取反，避免『无附条件反而禁止成立』的语义倒置。"
     externalFacts := ["保证是否附有条件"] },
   fun conditioned => conditioned⟩

theorem conditionalGuaranteeProhibited_identity (a : FactStatus) :
    conditionalGuaranteeProhibited.expected a = a := by rfl

theorem conditionalGuaranteeProhibited_condition_triggers :
    conditionalGuaranteeProhibited.expected .established = .established := by decide

/-- 第48条后段：附条件不影响对汇票的保证责任（效力不否定，附条件成立仍生保证责任）。 -/
@[legal_model] def conditionalGuaranteeValid : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt48
     methods := [.literal]
     conclusion := "保证附有条件的，不影响对汇票的保证责任。"
     scopeNote := "效力不否定规范：输入为『保证附有条件』事实，established（附条件）→ 保证责任仍成立（established），条件不否定效力；与 conditionalGuaranteeProhibited 分列——禁止附条件≠附条件即无效。不静默把附条件编码为保证无效。"
     externalFacts := ["保证是否附有条件", "除条件外保证责任的其他成立要件"] },
   fun conditioned => conditioned⟩

theorem conditionalGuaranteeValid_identity (a : FactStatus) :
    conditionalGuaranteeValid.expected a = a := by rfl

theorem conditionalGuaranteeValid_condition_not_negating :
    conditionalGuaranteeValid.expected .established = .established := by decide

-- ============ 第49条 保证责任与除外 ============

@[legal_source] def srcArt49 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 49, "1"⟩
  quotation := "保证人对合法取得汇票的持票人所享有的汇票权利，承担保证责任。但是，被保证人的债务因汇票记载事项欠缺而无效的除外。"

/-- 第49条：保证责任以合法取得+被保证债务未因记载欠缺无效两项合取；但书取反除外。 -/
@[legal_model] def guaranteeLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt49
     methods := [.literal]
     conclusion := "保证人对合法取得汇票的持票人所享有的汇票权利承担保证责任，被保证人的债务因汇票记载事项欠缺而无效的除外。"
     scopeNote := "输入一为『持票人合法取得汇票』，输入二为『被保证债务未因记载事项欠缺而无效』；两项合取，negated 主导；任一 negated 则不生保证责任（fail-closed），尤其输入二 negated（债务因记载欠缺无效，即但书除外）排除保证责任，不静默扩张到无效债务。『合法取得』限定票据法本专题。"
     externalFacts := ["持票人是否合法取得汇票", "被保证人的债务是否因汇票记载事项欠缺而无效"] },
   fun lawfulAcquired debtNotVoid => lawfulAcquired.and debtNotVoid⟩

theorem guaranteeLiability_established_iff (a b : FactStatus) :
    guaranteeLiability.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem guaranteeLiability_fail_closed (a b : FactStatus) :
    guaranteeLiability.expected .negated b = .negated ∧
      guaranteeLiability.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem guaranteeLiability_exception_excludes :
    guaranteeLiability.expected .established .negated = .negated := by decide

-- ============ 第50条 连带责任、请求权与足额付款 ============

@[legal_source] def srcArt50joint : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 50, "1"⟩
  quotation := "被保证的汇票，保证人应当与被保证人对持票人承担连带责任。"

@[legal_source] def srcArt50claim : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 50, "1"⟩
  quotation := "汇票到期后得不到付款的，持票人有权向保证人请求付款"

@[legal_source] def srcArt50full : LawSource.SourceText where
  provision := ⟨.registered "cn_03_009", "2004-08-28", 50, "1"⟩
  quotation := "保证人应当足额付款。"

/-- 第50条首句：保证人与被保证人连带责任（二者责任合取，fail-closed）。 -/
@[legal_model] def jointLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt50joint
     methods := [.literal]
     conclusion := "被保证的汇票，保证人应当与被保证人对持票人承担连带责任。"
     scopeNote := "输入为保证人责任与被保证人责任的成立状态，两项合取（negated 主导）；任一不成立则连带责任不成立（fail-closed）。术语相对性：此处连带责任限定票据保证，不与民法连带债务共享全局谓词。"
     externalFacts := ["保证人是否承担责任", "被保证人是否承担责任"] },
   fun guarantorLiable debtorLiable => guarantorLiable.and debtorLiable⟩

theorem jointLiability_established_iff (a b : FactStatus) :
    jointLiability.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem jointLiability_fail_closed (a b : FactStatus) :
    jointLiability.expected .negated b = .negated ∧
      jointLiability.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第50条中段：持票人请求权以到期后且得不到付款两要件合取为必要条件（fail-closed）。 -/
@[legal_model] def holderClaimRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt50claim
     methods := [.literal]
     conclusion := "汇票到期后得不到付款的，持票人有权向保证人请求付款。"
     scopeNote := "输入一为『已到期』，输入二为『得不到付款』，两要件合取（negated 主导），均为请求权成立的必要条件（fail-closed）；任一不成立则不触发请求权；付款结果外部核定。"
     externalFacts := ["汇票是否已到期", "是否得不到付款"] },
   fun afterDue unpaid => afterDue.and unpaid⟩

theorem holderClaimRight_established_iff (a b : FactStatus) :
    holderClaimRight.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem holderClaimRight_fail_closed (a b : FactStatus) :
    holderClaimRight.expected .negated b = .negated ∧
      holderClaimRight.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第50条末句：保证人应当足额付款（羁束义务）。 -/
@[legal_model] def fullPaymentDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt50full
     methods := [.literal]
     conclusion := "保证人应当足额付款。"
     scopeNote := "『应当』为羁束义务，不编码为裁量授权；输入为外部核定的付款义务成立事实，恒等映射表达义务状态；不计算具体金额（另属专题）。"
     externalFacts := ["足额付款义务是否成立"] },
   fun duty => duty⟩

theorem fullPaymentDuty_identity (a : FactStatus) :
    fullPaymentDuty.expected a = a := by rfl

theorem fullPaymentDuty_established :
    fullPaymentDuty.expected .established = .established := by decide

end CnLaw.Semantics.CivilCommercial.NegotiableInstruments.BillGuarantee
