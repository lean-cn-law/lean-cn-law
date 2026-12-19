import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国民用航空法》第118条至第126条 ·
航空货运单的出具与生效、托运人填写与代填、说明声明的双向赔偿责任、
初步证据效力、托运人处置权、收货人请求权与单据文件提供义务

1995-10-30 第八届全国人大常委会第十六次会议通过，
历经六次修正后于 2025-12-27 第十四届全国人大常委会第十九次会议修订，
2026-07-01 施行，全法共262条。
原文逐字核对中国民用航空局官网现行全文与仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S024，S024 版本标注 .inForce，
施行日 2026-07-01，锚点 lexifina/china-law@8cfb75cfc5）。

本专题属第六章公共航空运输第三节运输凭证与货物交付相关条款，
只核第118—126条共九条，均为跨境航空货物运输的高频条款：
第118条货运单出具与签名盖章生效、单证瑕疵不影响合同效力；
第119条托运人填写义务与承运人代填的举证责任；
第121条托运人/承运人各自填写错误的双向赔偿责任；
第122条货运单初步证据效力与不利证据的当面查对要件；
第123条托运人处置权、费用偿付与权利终止/恢复；
第124条收货人交付请求权与遗失或七日后的主张权；
第126条托运人单据文件提供义务与承运人无检查义务。

既有登记第50、128—135、137、138、140、142、143、148条
（承运人责任与异议期限）不重证，本专题与之条款区间不重叠。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第118条把「货运单签名盖章后生效」（单证生效要件）与
   「未出示/不符合规定/遗失不影响运输合同存在或有效」
   （单证瑕疵不否定合同效力）分列两模型，绝不把单证瑕疵编码为
   合同无效，也不把合同有效误作单证必然生效。
2. 第119条「无相反证据的情况下视为代托运人填写」作 fail-closed
   举证责任：相反证据一旦成立（negated 的反面）即不适用推定；
   「相反证据是否存在」未核定时保持未定，不臆断为已代填。
3. 第121条按术语相对性区分托运人填写与承运人填写两条独立赔偿路径，
   「说明和声明」在两主体名下外延不同，禁止归并为单一共享谓词；
   「不符合规定、不正确或者不完全」是择一关系，用 or（established 主导）。
4. 第122条「当面查对并在货运单上注明/书写外表情况」是不利证据成立的
   必要条件（fail-closed）：该要件未核定或否定时，数量/体积/情况说明
   不得作为不利于承运人的证据，不臆造「已查对」。
5. 第123条「有权」是裁量授权（法律允许而非强制），与
   「不得……遭受损失并应当偿付费用」的羁束义务分列；
   收货人权利开始时托运人权利终止、拒收或无法联系时恢复，
   三态按强克莱尼语义传播，未定不臆断为终止或恢复。
6. 第124条交付请求权要求缴付款项与履行运输条件合取并排除第123条情形；
   「承认遗失，或者七日后仍未到达」是择一触发（or 主导），
   「七日」为公历期间，具体届满日由外部事实核定，不在模型内臆算。
7. 第126条托运人赔偿责任以「非因承运人过错」为排除要件，
   与承运人「没有检查义务」（除法律、行政法规另有规定外）分列；
   检查义务例外在法律未核定时保持未定（fail-closed），不推定有义务。

事实一律按 Organization.FactStatus 强克莱尼三值语义：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外主体返回未定（undetermined），不得编码为禁止或责任否定。
金额与期间均不在此认定具体数额、汇率或日历届满日。
-/

namespace CnLaw.Semantics.Economic.CivilAviation.WaybillAndShipperRights
open CnLaw CnLaw.Organization

-- ============ 第118条 货运单出具/生效 与 单证瑕疵不影响合同 ============

/-- 第118条第1款：货运单经双方签名、盖章后生效。两项要件合取。 -/
@[legal_source] def srcArt118a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 118, "1"⟩
  quotation := "货物运输应当出具航空货运单，并经双方签名、盖章后生效。"

/-- 第118条第2款：未出示、不符合规定或遗失不影响运输合同存在或有效。 -/
@[legal_source] def srcArt118b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 118, "2"⟩
  quotation := "托运人未能出示航空货运单、航空货运单不符合规定或者遗失，不影响运输合同的存在或者有效。"

/-- 单证生效要件：双方签名与盖章合取，全部确立方生效；任一否定即不生效。 -/
@[legal_model] def waybillFormation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt118a
     methods := [.literal]
     conclusion := "航空货运单经双方签名并盖章后生效，两项要件合取。"
     scopeNote := "只判单证自身生效要件；不判断运输合同效力，亦不认定签名盖章真伪（外部事实）。" },
   fun signed stamped => signed.and stamped⟩

theorem waybillFormation_established_iff (a b : FactStatus) :
    waybillFormation.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem waybillFormation_negated_dominates (a : FactStatus) :
    waybillFormation.expected .negated a = .negated ∧
      waybillFormation.expected a .negated = .negated := by
  cases a <;> decide

/-- 单证瑕疵不否定合同效力：单证瑕疵状态与合同效力状态相互独立，
    合同效力只由合同自身成立事实决定，不因单证瑕疵而否定（反隐藏冲突）。 -/
@[legal_model] def contractValidityDespiteDefect : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt118b
     methods := [.literal, .systematic]
     supporting := [⟨waybillFormation.reading.source, .relatedProvision,
       "单证生效与合同效力是两层判断，不得互相折算。"⟩]
     conclusion := "托运人未出示、单证不符合规定或遗失，不影响运输合同的存在或有效。"
     scopeNote := "合同效力仅由合同成立事实决定，单证瑕疵不得编码为合同无效；本模型不判断合同本身的效力瑕疵（如违法无效）。"
     externalFacts := ["运输合同是否依法成立、有无其他效力瑕疵"] },
   fun contractEstablished => contractEstablished⟩

theorem contractValidity_defect_does_not_negate (c : FactStatus) :
    contractValidityDespiteDefect.expected c = c := by rfl

theorem contractValidity_independent_of_defect (d c : FactStatus) :
    contractValidityDespiteDefect.expected c = .established ↔ c = .established := by
  cases c <;> cases d <;> decide

-- ============ 第119条 托运人填写义务 与 承运人代填举证责任 ============

/-- 第119条第1款：托运人应当填写航空货运单并连同货物交承运人（羁束义务）。 -/
@[legal_source] def srcArt119a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 119, "1"⟩
  quotation := "托运人应当填写航空货运单，连同货物交给承运人。"

/-- 第119条第2款：承运人应请求填写的，无相反证据视为代托运人填写。 -/
@[legal_source] def srcArt119b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 119, "2"⟩
  quotation := "承运人根据托运人的请求填写航空货运单的，在没有相反证据的情况下，应当视为代托运人填写。"

/-- 承运人代填的举证责任（fail-closed）：由承运人应托运人请求填写、
    且无相反证据（contraryEvidence 被否定）两项合取；
    「无相反证据」未核定时保持未定，不臆断为已代填。 -/
@[legal_model] def deemedFillingByShipper : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt119b
     methods := [.literal]
     supporting := [⟨srcArt119a, .relatedProvision,
       "托运人填写义务是代填规则的基线。"⟩]
     conclusion := "承运人应托运人请求填写、且无相反证据时，视为代托运人填写。"
     scopeNote := "只判代填推定是否成立；相反证据是否存在由外部核定，未核定时保持未定（fail-closed），不推定已代填。"
     assumptions := ["以 contraryEvidence 的 not 表示『无相反证据』这一举证状态。"] },
   fun requestedByShipper contraryEvidence => requestedByShipper.and contraryEvidence.not⟩

theorem deemedFilling_established_iff (a b : FactStatus) :
    deemedFillingByShipper.expected a b = .established ↔
      a = .established ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem deemedFilling_no_request_blocked (b : FactStatus) :
    deemedFillingByShipper.expected .negated b = .negated := by rfl

theorem deemedFilling_undetermined_contrary (a : FactStatus) :
    deemedFillingByShipper.expected a .undetermined ≠ .established := by
  cases a <;> decide

-- ============ 第121条 说明声明的双向赔偿责任（术语相对性） ============

@[legal_source] def srcArt121a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 121, "1"⟩
  quotation := "托运人应当对航空货运单上关于货物的说明和声明的正确性负责。"

@[legal_source] def srcArt121b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 121, "2"⟩
  quotation := "因航空货运单上的说明和声明不符合规定、不正确或者不完全，给承运人或者承运人对之负责的其他人造成损失的，托运人应当承担赔偿责任。"

@[legal_source] def srcArt121c : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 121, "3"⟩
  quotation := "因承运人在航空货运单上填写的说明和声明不符合规定、不正确或者不完全，给托运人或者托运人对之负责的其他人造成损失的，承运人应当承担赔偿责任。"

/-- 填写不实择一：不符合规定、不正确或不完全三者择一即成立（or 主导）。
    「说明和声明」的审查对象是填写方自己填入的内容，按主体分列，不共享谓词。 -/
@[legal_model] def inaccurateStatement : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt121b
     methods := [.literal]
     supporting := [⟨srcArt121a, .relatedProvision,
       "托运人对自己填写的说明和声明的正确性负责。"⟩,
       ⟨srcArt121c, .companionNorm,
       "承运人填写不实的赔偿责任另列，与本条对称但不共用责任主体。"⟩]
     conclusion := "说明和声明不符合规定、不正确或者不完全三者择一即成立；托运人填写与承运人填写各自负责。"
     scopeNote := "择一关系用 or；两主体赔偿路径分列，禁止归并为单一共享责任谓词。具体不致损失或因果关系由外部核定。"
     assumptions := ["nonCompliant/incorrect/incomplete 为三种可选的不实形态，择一即可。"] },
   fun nonCompliant incorrect incomplete => (nonCompliant.or incorrect).or incomplete⟩

theorem inaccurateStatement_established_if_any (a b c : FactStatus) :
    inaccurateStatement.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem inaccurateStatement_negated_only_all (a b : FactStatus) :
    inaccurateStatement.expected .negated .negated .negated = .negated ∧
      inaccurateStatement.expected a b .established = .established := by
  cases a <;> cases b <;> decide

/-- 托运人赔偿责任：托运人自己填写的说明声明不实并给承运人一方造成损失时成立；
    两要件合取，negated 主导。 -/
@[legal_model] def shipperStatementLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt121b
     methods := [.literal]
     conclusion := "因托运人填写的说明声明不实给承运人或其负责的其他人造成损失的，托运人承担赔偿责任。"
     scopeNote := "只核托运人一侧赔偿责任；承运人填写不实另由 carrierStatementLiability 建模，不与本模型混同。" },
   fun shipperInaccurate lossToCarrier => shipperInaccurate.and lossToCarrier⟩

/-- 承运人赔偿责任：承运人自己填写的说明声明不实并给托运人一方造成损失时成立。 -/
@[legal_model] def carrierStatementLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt121c
     methods := [.literal]
     conclusion := "因承运人填写的说明声明不实给托运人或其负责的其他人造成损失的，承运人承担赔偿责任。"
     scopeNote := "只核承运人一侧赔偿责任；与托运人一侧对称但主体不同，禁止归并。" },
   fun carrierInaccurate lossToShipper => carrierInaccurate.and lossToShipper⟩

theorem statement_liability_bidirectional (i l : FactStatus) :
    shipperStatementLiability.expected i l = carrierStatementLiability.expected i l ∧
      (i = .negated → shipperStatementLiability.expected i l = .negated ∧
        carrierStatementLiability.expected i l = .negated) := by
  cases i <;> cases l <;> decide

theorem statement_liability_established_iff (i l : FactStatus) :
    shipperStatementLiability.expected i l = .established ↔ i = .established ∧ l = .established := by
  cases i <;> cases l <;> decide

-- ============ 第122条 初步证据效力 与 不利证据的当面查对要件 ============

@[legal_source] def srcArt122a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 122, "1"⟩
  quotation := "航空货运单是航空货物运输合同订立和运输条件以及承运人接受货物的初步证据。"

@[legal_source] def srcArt122b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 122, "2"⟩
  quotation := "除经过承运人和托运人当面查对并在航空货运单上注明经过查对或者书写关于货物的外表情况的说明外，航空货运单上关于货物的数量、体积和情况的说明不能构成不利于承运人的证据。"

/-- 数量/体积/情况说明构成不利于承运人证据的必要条件（fail-closed）：
    须经承运人与托运人当面查对并在货运单上注明或书写外表情况；
    该要件否定或未核定时，说明不能构成不利证据（返回 negated/undetermined，
    绝不臆造已查对）。 -/
@[legal_model] def adverseEvidenceAgainstCarrier : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt122b
     methods := [.literal]
     supporting := [⟨srcArt122a, .relatedProvision,
       "货运单为初步证据，但不当然构成不利于承运人的证据。"⟩]
     conclusion := "只有经双方当面查对并在货运单注明或书写外表情况，数量、体积、情况说明才构成不利于承运人的证据。"
     scopeNote := "当面查对并注明是必要条件（fail-closed）；未核定该要件时保持未定，不推定已查对；重量尺寸包装件数的初步证据效力另属外部核定。"
     assumptions := ["faceCheckedAndNoted 合并『当面查对』与『注明/书写外表情况』两项程序要件。"] },
   fun faceCheckedAndNoted => faceCheckedAndNoted⟩

theorem adverse_evidence_requires_check :
    adverseEvidenceAgainstCarrier.expected .negated = .negated ∧
      adverseEvidenceAgainstCarrier.expected .undetermined = .undetermined ∧
        adverseEvidenceAgainstCarrier.expected .established = .established := by
  decide

-- ============ 第123条 托运人处置权、费用偿付与权利终止/恢复 ============

@[legal_source] def srcArt123a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 123, "1"⟩
  quotation := "托运人在履行航空货物运输合同规定的义务的条件下，有权在出发地机场或者目的地机场将货物提回，或者在途中经停时中止运输，或者在目的地点或者途中要求将货物交给非航空货运单上指定的收货人，或者要求将货物运回出发地机场；但是，托运人不得因行使此种权利而使承运人或者其他托运人遭受损失，并应当偿付由此产生的费用。"

@[legal_source] def srcArt123d : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 123, "4"⟩
  quotation := "收货人的权利依照本法第一百二十四条规定开始时，托运人的权利即告终止；但是，收货人拒绝接受货物，或者承运人无法同收货人联系的，托运人恢复其对货物的处置权。"

/-- 托运人处置权（裁量授权）：以履行运输合同义务为前提，
    四项处置方式（提回、中止、改交、运回）为开放择一列举。
    「有权」为法律允许，不编码为强制；条件未定时保持未定。 -/
@[legal_model] def shipperDispositionRight : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt123a
     methods := [.literal]
     conclusion := "托运人在履行运输合同义务的条件下有权提回、中止、改交或运回货物。"
     scopeNote := "『有权』是裁量授权，不是羁束义务；四项处置方式为开放择一，具体方式由外部核定；不判断费用偿付是否实际履行。"
     externalFacts := ["托运人是否已履行运输合同规定的义务", "具体采取哪一种处置方式"] },
   fun obligationsPerformed => obligationsPerformed⟩

theorem disposition_right_requires_obligations (o : FactStatus) :
    shipperDispositionRight.expected o = o := by rfl

/-- 行使处置权的费用偿付义务（羁束）：托运人行使处置权并因此使承运人或其他托运人
    遭受损失时，负偿付义务；未行使或未造成损失时义务不成立。
    与处置权本身（裁量授权）分列，避免把「有权」误读为无条件。 -/
@[legal_model] def dispositionCostDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt123a
     methods := [.literal]
     conclusion := "托运人行使处置权并因此使承运人或其他托运人遭受损失的，应偿付由此产生的费用。"
     scopeNote := "羁束义务分列于裁量授权；费用数额与实际偿付由外部核定；causedLoss 表示是否已致损。" },
   fun rightExercised causedLoss => rightExercised.and causedLoss⟩

theorem cost_duty_established_iff (r l : FactStatus) :
    dispositionCostDuty.expected r l = .established ↔
      r = .established ∧ l = .established := by
  cases r <;> cases l <;> decide

theorem cost_duty_negated_when_no_loss (r : FactStatus) :
    dispositionCostDuty.expected r .negated = .negated := by
  cases r <;> decide

/-- 处置权的终止与恢复（正向建模「处置权是否可得」）：
    收货人权利开始时托运人权利终止；但收货人拒收或承运人无法联系时恢复。
    可得以「收货人权利未开始（not）或恢复情形成立（or）」表达：
    established 主导 or，negated 主导与未开始的合取，未定按强克莱尼传播。 -/
@[legal_model] def dispositionAvailable : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt123d
     methods := [.literal, .systematic]
     conclusion := "收货人权利未开始时托运人保有处置权；权利开始后原则上终止，但拒收或无法联系时恢复。"
     scopeNote := "恢复情形（拒收/无法联系）择一即可；收货人权利是否开始由外部核定；三态按强克莱尼传播，未定不臆断为终止或恢复。" },
   fun consigneeRightsBegan restoreGrounds => consigneeRightsBegan.not.or restoreGrounds⟩

theorem disposition_available_established_iff (a b : FactStatus) :
    dispositionAvailable.expected a b = .established ↔
      a = .negated ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem disposition_available_terminated :
    dispositionAvailable.expected .established .negated = .negated := by rfl

-- ============ 第124条 收货人交付请求权 与 遗失/七日主张权 ============

@[legal_source] def srcArt124a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 124, "1"⟩
  quotation := "除本法第一百二十三条所列情形外，收货人于货物到达目的地点，并在缴付应付款项和履行运输条件后，有权要求承运人交付货物。"

@[legal_source] def srcArt124c : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 124, "3"⟩
  quotation := "承运人承认货物已经遗失，或者货物在应当到达之日起七日后仍未到达的，收货人有权依据航空货物运输合同向承运人主张权利。"

/-- 收货人交付请求权：货物到达目的地点、缴付应付款项、履行运输条件三项合取，
    并排除第123条所列情形；negated 主导 and。 -/
@[legal_model] def consigneeDeliveryRight :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt124a
     methods := [.literal]
     supporting := [⟨srcArt123a, .relatedProvision,
       "第123条所列情形是交付请求权的法定除外。"⟩]
     conclusion := "货物到达、缴付款项、履行条件三项合取且不属第123条情形时，收货人有权要求交付货物。"
     scopeNote := "应付款项数额、运输条件具体内容、是否属第123条情形由外部核定；承运人的通知义务与逾期提货保管费另属配套规范，不在本模型内。"
     externalFacts := ["货物是否到达目的地点", "收货人是否缴付应付款项", "是否履行运输条件", "是否属第123条所列情形"] },
   fun arrived paid conditionsMet notArt123Case =>
     ((arrived.and paid).and conditionsMet).and notArt123Case⟩

theorem delivery_right_established_iff (a b c d : FactStatus) :
    consigneeDeliveryRight.expected a b c d = .established ↔
      a = .established ∧ b = .established ∧ c = .established ∧ d = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem delivery_right_negated_dominates (a b c : FactStatus) :
    consigneeDeliveryRight.expected .negated a b c = .negated ∧
      consigneeDeliveryRight.expected a .negated b c = .negated ∧
        consigneeDeliveryRight.expected a b .negated c = .negated ∧
          consigneeDeliveryRight.expected a b c .negated = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-- 收货人主张权：承运人承认遗失，或者货物应到达之日起七日后仍未到达，
    择一触发（or，established 主导）。「七日」为公历期间，届满日由外部核定。 -/
@[legal_model] def consigneeClaimRight : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt124c
     methods := [.literal]
     conclusion := "承运人承认货物遗失，或货物应到达之日起七日后仍未到达的，收货人有权主张权利。"
     scopeNote := "两情形择一即可；七日为公历期间，具体起算日与届满日由外部核定，不在模型内臆算；按航空货运合同主张。"
     assumptions := ["sevenDaysElapsed 表示『七日后仍未到达』已由外部按公历核定。"] },
   fun acknowledgedLost sevenDaysElapsed => acknowledgedLost.or sevenDaysElapsed⟩

theorem claim_right_established_if_either (a b : FactStatus) :
    consigneeClaimRight.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem claim_right_negated_only_both (a : FactStatus) :
    consigneeClaimRight.expected .negated .negated = .negated ∧
      consigneeClaimRight.expected a .established = .established := by
  cases a <;> decide

-- ============ 第126条 托运人单据文件义务 与 承运人无检查义务 ============

@[legal_source] def srcArt126a : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 126, "1"⟩
  quotation := "托运人应当提供必需的资料和文件，以便在货物交付收货人前完成法律、行政法规规定的有关手续；因没有此种资料、文件，或者此种资料、文件不充足或者不符合规定造成的损失，除由于承运人或者其受雇人、代理人的过错造成的外，托运人应当对承运人承担责任。"

@[legal_source] def srcArt126b : LawSource.SourceText where
  provision := ⟨.registered "cn_05_024", "2026-07-01", 126, "2"⟩
  quotation := "除法律、行政法规另有规定外，承运人没有对前款规定的资料或者文件进行检查的义务。"

/-- 托运人单据文件赔偿责任：必需资料文件缺失/不充足/不符合规定造成损失，
    且非因承运人或受雇人、代理人过错所致（例外排除）时成立；合取，negated 主导。 -/
@[legal_model] def shipperDocumentLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt126a
     methods := [.literal]
     conclusion := "因托运人资料文件缺失、不充足或不符合规定造成损失、且非因承运人一方过错所致的，托运人对承运人承担责任。"
     scopeNote := "『非因承运人过错』是排除要件，以 not 建模；资料是否必需、损失数额、承运人过错由外部核定。"
     externalFacts := ["资料文件是否缺失、不充足或不符合规定", "是否造成损失", "是否因承运人或受雇人、代理人过错造成"] },
   fun docDeficiency loss carrierFault => (docDeficiency.and loss).and carrierFault.not⟩

theorem document_liability_established_iff (a b c : FactStatus) :
    shipperDocumentLiability.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

theorem document_liability_excluded_by_carrier_fault (a b : FactStatus) :
    shipperDocumentLiability.expected a b .established = .negated := by
  cases a <;> cases b <;> decide

/-- 承运人检查义务（fail-closed）：除法律、行政法规另有规定外，承运人没有检查义务。
    例外是否有规定由外部核定；未核定时保持未定，不推定有检查义务。 -/
@[legal_model] def carrierInspectionDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt126b
     methods := [.literal]
     conclusion := "除法律、行政法规另有规定外，承运人对托运人资料文件没有检查义务。"
     scopeNote := "『法律、行政法规另有规定』是唯一例外，是否另有规定由外部核定；未核定时保持未定（fail-closed），不推定有检查义务。" },
   fun lawProvidesOtherwise => lawProvidesOtherwise.not⟩

theorem inspection_duty_default_negated :
    carrierInspectionDuty.expected .negated = .established ∧
      carrierInspectionDuty.expected .established = .negated ∧
        carrierInspectionDuty.expected .undetermined = .undetermined := by
  decide

end CnLaw.Semantics.Economic.CivilAviation.WaybillAndShipperRights
