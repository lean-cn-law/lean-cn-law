import CnLaw.Semantics.Economic.PostalLaw.DefinitionsAndSupplementary
import CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence

/-!
《中华人民共和国邮政法》（2015 年 4 月 24 日第二次修正并施行）第 45、46 条。
以第 84 条平常邮件的定义连接现有损失分流和免责模型。先查能否适用第 46 条，
再查该条能否免责。邮政汇款单列。快件、国际业务的特别规定及具体责任另查。
-/
namespace CnLaw.Semantics.Economic.PostalLaw.OrdinaryLoss

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Economic.PostalLaw.DefinitionsAndSupplementary
open CnLaw.Semantics.Economic.PostalServices.LossAndInquiry
open CnLaw.Semantics.Economic.PostalServices.LossAndInquiryEvidence

@[legal_model, legal_non_action] inductive LossTerm where
  | chapterMail | chapterRemittance | civilMail
  | lost | damaged | contentsShort
  | ordinaryExemption | intentionalCause | grosslyNegligentCause
  deriving DecidableEq

@[legal_model] def chapterScope : LegalModel (List LossTerm) :=
  LegalModel.literal
    (postalLawFamily.source .amended2015 (.ordinary 45) "1"
      "邮政普遍服务业务范围内的邮件和汇款的损失赔偿，适用本章规定。")
    "范围内邮件和汇款的损失赔偿均由第五章调整。"
    "仅指明适用章节，汇款不套用邮件的损失形态。"
    [.chapterMail, .chapterRemittance]

@[legal_model] def chapterMap : LegalModel.EnumerationMapping chapterScope :=
  chapterScope.mapSingleExplicit "邮政普遍服务业务范围内的邮件和汇款的损失赔偿，适用本章规定"
    [.chapterMail, .chapterRemittance]

@[norm_projection] def chapterProjection : LegalModel.EnumerationProjection chapterScope :=
  chapterMap.statement .procedure "邮政普遍服务业务范围内的邮件和汇款的损失赔偿"
    (decode := chapterMap.decodeWrapped "邮政普遍服务业务范围内的邮件和汇款的损失赔偿，")
    (wrongActors := ["邮政普遍服务业务范围内的邮件的损失赔偿"])

@[legal_model] def civilScope : LegalModel (List LossTerm) :=
  LegalModel.literal
    (postalLawFamily.source .amended2015 (.ordinary 45) "2"
      "邮政普遍服务业务范围以外的邮件的损失赔偿，适用有关民事法律的规定。")
    "第二款只将范围外的邮件损失赔偿转交有关民事法律。"
    "不从本款推出范围外汇款的处理规则。" [.civilMail]

@[legal_model] def civilMap : LegalModel.EnumerationMapping civilScope :=
  civilScope.mapSingleExplicit "邮政普遍服务业务范围以外的邮件的损失赔偿，适用有关民事法律的规定"
    [.civilMail]

@[norm_projection] def civilProjection : LegalModel.EnumerationProjection civilScope :=
  civilMap.statement .procedure "邮政普遍服务业务范围以外的邮件的损失赔偿"
    (decode := civilMap.decodeWrapped "邮政普遍服务业务范围以外的邮件的损失赔偿，")
    (wrongActors := ["邮政普遍服务业务范围以外的邮件和汇款的损失赔偿"])

@[legal_model] def lossForms : LegalModel (List LossTerm) :=
  LegalModel.literal
    (postalLawFamily.source .amended2015 (.ordinary 45) "3"
      "邮件的损失，是指邮件丢失、损毁或者内件短少。")
    "丢失、损毁、内件短少任一成立即构成本款邮件损失。"
    "仅延误而三种事实均否定时不在本款内。" [.lost, .damaged, .contentsShort]

@[legal_model] def formsMap : LegalModel.EnumerationMapping lossForms :=
  lossForms.mapSingleExplicit "邮件的损失，是指邮件丢失、损毁或者内件短少"
    [.lost, .damaged, .contentsShort]

@[norm_projection] def formsProjection : LegalModel.EnumerationProjection lossForms :=
  formsMap.subject .composition "是指邮件丢失、损毁或者内件短少"
    (decode := formsMap.decodeWrapped "" "，是指邮件丢失、损毁或者内件短少")
    (wrongStatements := ["是指邮件丢失", "是指邮件丢失、损毁并且内件短少", "是指邮件丢失、损毁或者延误"])
    (variants := [(fun _ => "汇款的损失", none)])

@[legal_model] def exemptionTerms : LegalModel (List LossTerm) :=
  ordinaryExemption.withExpected [.ordinaryExemption, .intentionalCause, .grosslyNegligentCause]

@[legal_model] def exemptionMap : LegalModel.EnumerationMapping exemptionTerms :=
  exemptionTerms.mapSingleExplicit
    "邮政企业对平常邮件的损失不承担赔偿责任。但是，邮政企业因故意或者重大过失造成平常邮件损失的除外"
    [.ordinaryExemption, .intentionalCause, .grosslyNegligentCause]

@[norm_projection] def exemptionProjection : LegalModel.EnumerationProjection exemptionTerms :=
  exemptionMap.subject .exemption "对平常邮件的损失不承担赔偿责任"
    (decode := exemptionMap.decodeWrapped ""
      "对平常邮件的损失不承担赔偿责任。但是，邮政企业因故意或者重大过失造成平常邮件损失的除外")
    (variants := [(fun _ => "快递企业", none)])
    (exceptions := ["邮政企业因故意或者重大过失造成平常邮件损失的除外"])
    (wrongStatements := ["对给据邮件的损失不承担赔偿责任", "对平常邮件的损失承担赔偿责任"])

@[legal_model] def remittanceInChapter : LegalModel (FactStatus → FactStatus → FactStatus) :=
  chapterScope.withExpected (fun universal loss => universal.and loss)
    (conclusion := "汇款在普遍服务业务范围内且发生损失，适用本章。")
    (scopeNote := "仅查询汇款损失的章节归属，不判断有无退款请求权。")

@[legal_model] structure MailFacts where
  universal : FactStatus
  lost : FactStatus
  damaged : FactStatus
  short : FactStatus
  receiptIssued : FactStatus
  signatureRequired : FactStatus
  intentCausedLoss : FactStatus
  grossNegligenceCausedLoss : FactStatus

/-- 签收字段是投递时是否要求收件人签收。不能用丢失后没有实际签收反推无需签收。 -/
@[legal_model] def ordinaryLoss : LegalModel (MailFacts → FactStatus) :=
  LegalModel.literal ordinaryExemption.reading.source
    "邮件须进入第五章，且收寄时不出具收据、投递时不要求签收，才构成第 46 条的平常邮件损失。"
    "只取既有分类的平常邮件一端。未进入本条不推定为给据邮件。"
    (fun f => (routes.expected f.universal f.lost f.damaged f.short).chapter.and
      (mailReceiptClassification.expected f.receiptIssued f.signatureRequired).1)
    (methods := [.literal, .systematic])
    (supporting := [⟨mailReceiptClassification.reading.source, .relatedProvision, "平常邮件的定义。"⟩,
      ⟨chapterScope.reading.source, .relatedProvision, "核实普遍服务范围。"⟩,
      ⟨lossForms.reading.source, .relatedProvision, "核实三种损失形态。"⟩])
    (externalFacts := ["业务范围、损失形态、收寄出据和投递签收要求须分别查明。"])

@[legal_model] def exemptionAvailable : LegalModel (MailFacts → FactStatus) :=
  LegalModel.literal ordinaryExemption.reading.source
    "平常邮件损失属于本章，并且企业故意致损、重大过失致损均被排除，方可援用本条免责。"
    "本条免责不能成立，仍须另查责任依据和金额。"
    (fun f => (ordinaryLoss.expected f).and
      (ordinaryExemption.expected f.intentCausedLoss f.grossNegligenceCausedLoss))
    (methods := [.literal, .systematic])
    (supporting := [⟨mailReceiptClassification.reading.source, .relatedProvision, "平常邮件的定义。"⟩,
      ⟨chapterScope.reading.source, .relatedProvision, "本章适用范围。"⟩,
      ⟨lossForms.reading.source, .relatedProvision, "邮件损失的定义。"⟩])
    (externalFacts := ["企业故意、重大过失各自与损失的因果关系。"])

theorem remittance_bounds (u l : FactStatus) :
    chapterProjection.decode "适用本章规定" = some [.chapterMail, .chapterRemittance] ∧
    civilProjection.decode "适用有关民事法律的规定" = some [.civilMail] ∧
    (remittanceInChapter.expected u l = .established ↔ u = .established ∧ l = .established) ∧
    (remittanceInChapter.expected u l = .negated ↔ u = .negated ∨ l = .negated) ∧
    (remittanceInChapter.expected u l = .undetermined ↔
      (u = .undetermined ∧ l ≠ .negated) ∨ (l = .undetermined ∧ u ≠ .negated)) := by
  refine ⟨by decide +kernel, by decide +kernel, fs_and_established u l, fs_and_negated u l, ?_⟩
  cases u <;> cases l <;> decide

theorem ordinary_bounds (f : MailFacts) :
    (ordinaryLoss.expected f = .established ↔
      (f.universal = .established ∧
        (f.lost = .established ∨ f.damaged = .established ∨ f.short = .established)) ∧
      (f.receiptIssued = .negated ∧ f.signatureRequired = .negated)) ∧
    (ordinaryLoss.expected f = .negated ↔
      (f.universal = .negated ∨ (f.lost = .negated ∧ f.damaged = .negated ∧ f.short = .negated)) ∨
      f.receiptIssued = .established ∨ f.signatureRequired = .established) := by
  simp only [true_and, ordinaryLoss, LegalModel.literal, fs_and_established, fs_and_negated,
    chapter_iff, chapter_negated_iff, (art84_mail_classification_tri_state_iff _ _).1,
    (art84_mail_classification_tri_state_iff _ _).2.1]

theorem ordinary_pending (f : MailFacts) :
    ordinaryLoss.expected f = .undetermined ↔
      ¬ ((f.universal = .established ∧
        (f.lost = .established ∨ f.damaged = .established ∨ f.short = .established)) ∧
        (f.receiptIssued = .negated ∧ f.signatureRequired = .negated)) ∧
      ¬ ((f.universal = .negated ∨
        (f.lost = .negated ∧ f.damaged = .negated ∧ f.short = .negated)) ∨
        f.receiptIssued = .established ∨ f.signatureRequired = .established) :=
  FactStatus.eq_undetermined_iff_of_established_negated (ordinary_bounds f).1 (ordinary_bounds f).2

theorem exemption_bounds (f : MailFacts) :
    (exemptionAvailable.expected f = .established ↔
      ordinaryLoss.expected f = .established ∧ f.intentCausedLoss = .negated ∧
        f.grossNegligenceCausedLoss = .negated) ∧
    (exemptionAvailable.expected f = .negated ↔
      ordinaryLoss.expected f = .negated ∨ f.intentCausedLoss = .established ∨
        f.grossNegligenceCausedLoss = .established) := by
  simp only [true_and, exemptionAvailable, LegalModel.literal, fs_and_established, fs_and_negated,
    ordinary_iff, ordinary_exemption_negated_iff]

theorem exemption_pending (f : MailFacts) :
    exemptionAvailable.expected f = .undetermined ↔
      ¬ (ordinaryLoss.expected f = .established ∧ f.intentCausedLoss = .negated ∧
        f.grossNegligenceCausedLoss = .negated) ∧
      ¬ (ordinaryLoss.expected f = .negated ∨ f.intentCausedLoss = .established ∨
        f.grossNegligenceCausedLoss = .established) :=
  FactStatus.eq_undetermined_iff_of_established_negated (exemption_bounds f).1 (exemption_bounds f).2

theorem civil_cannot_use_exemption (f : MailFacts)
    (h : (routes.expected f.universal f.lost f.damaged f.short).civil = .established) :
    exemptionAvailable.expected f = .negated := by
  apply (exemption_bounds f).2.mpr
  exact .inl ((ordinary_bounds f).2.mpr (.inl (.inl ((civil_route_bounds _ _ _ _).1.mp h).1)))

theorem terms_and_controls :
    formsProjection.decode "邮件的损失" =
      some [.lost, .damaged, .contentsShort] ∧
    formsProjection.decode "汇款的损失" = none ∧
    exemptionProjection.decode "邮政企业" =
      some [.ordinaryExemption, .intentionalCause, .grosslyNegligentCause] ∧
    exemptionProjection.decode "快递企业" = none := by
  decide +kernel

/-- 同一内件短少，对照签收要求待核、已确认须签收、重大过失待核与重大过失致损。 -/
theorem shortage_controls :
    let f : MailFacts := ⟨.established, .negated, .negated, .established,
      .negated, .negated, .negated, .negated⟩
    exemptionAvailable.expected f = .established ∧
    exemptionAvailable.expected {f with signatureRequired := .undetermined} = .undetermined ∧
    exemptionAvailable.expected {f with signatureRequired := .established} = .negated ∧
    exemptionAvailable.expected {f with grossNegligenceCausedLoss := .undetermined} = .undetermined ∧
    exemptionAvailable.expected {f with grossNegligenceCausedLoss := .established} = .negated ∧
    exemptionAvailable.expected {f with short := .negated} = .negated := by
  decide +kernel

/-- 汇款、范围外邮件与免责要件分别对应哪一款。两处免责入口须指向同一组法源。 -/
theorem ordinary_loss_sources :
    [remittanceInChapter.reading.source, civilScope.reading.source,
      lossForms.reading.source, exemptionTerms.reading.source].map (·.provision) =
        [⟨.registered "cn_05_006", "2015-04-24", .ordinary 45, "1"⟩,
         ⟨.registered "cn_05_006", "2015-04-24", .ordinary 45, "2"⟩,
         ⟨.registered "cn_05_006", "2015-04-24", .ordinary 45, "3"⟩,
         ⟨.registered "cn_05_006", "2015-04-24", .ordinary 46, "1"⟩] ∧
    (exemptionAvailable.reading.source :: exemptionAvailable.supporting).map (·.provision) =
        [⟨.registered "cn_05_006", "2015-04-24", .ordinary 46, "1"⟩,
         ⟨.registered "cn_05_006", "2015-04-24", .ordinary 84, "9"⟩,
         ⟨.registered "cn_05_006", "2015-04-24", .ordinary 45, "1"⟩,
         ⟨.registered "cn_05_006", "2015-04-24", .ordinary 45, "3"⟩] ∧
    ordinaryLoss.reading.source :: ordinaryLoss.supporting =
      exemptionAvailable.reading.source :: exemptionAvailable.supporting := by
  decide +kernel

end CnLaw.Semantics.Economic.PostalLaw.OrdinaryLoss
