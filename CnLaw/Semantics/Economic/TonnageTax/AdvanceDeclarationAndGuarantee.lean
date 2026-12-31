import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国船舶吨税法》第十三条：先行申报担保与担保财产范围

现行《中华人民共和国船舶吨税法》（`cn_05_051`，2017-12-27 通过，2018-07-01 施行）第十三条：

应税船舶到达港口前，经海关核准先行申报并办结出入境手续的，应税船舶负责人应当向海关提供与其依法履行吨税缴纳义务相适应的担保；应税船舶到达港口后，依照本法规定向海关申报纳税。

下列财产、权利可以用于担保：
（一）人民币、可自由兑换货币；
（二）汇票、本票、支票、债券、存单；
（三）银行、非银行金融机构的保函；
（四）海关依法认可的其他财产、权利。

本模块分两款核验第13条：
- 第1款：经海关核准先行申报并办结出入境手续 ∧ 负责人提供相适应担保 ∧ 到达后依法申报纳税。
- 第2款：担保财产权利属于第13条列举四类之一；四类择一成立。
-/

namespace CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_051", "2017-12-27", 13, "1"⟩
  quotation := "应税船舶到达港口前，经海关核准先行申报并办结出入境手续的，应税船舶负责人应当向海关提供与其依法履行吨税缴纳义务相适应的担保；应税船舶到达港口后，依照本法规定向海关申报纳税。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_05_051", "2017-12-27", 13, "2"⟩
  quotation := "下列财产、权利可以用于担保：\n（一）人民币、可自由兑换货币；\n（二）汇票、本票、支票、债券、存单；\n（三）银行、非银行金融机构的保函；\n（四）海关依法认可的其他财产、权利。"

@[legal_model] structure AdvanceDeclarationGuaranteeFacts where
  /-- 经海关核准先行申报并办结出入境手续。 -/
  approvedForAdvanceDeclarationAndCompletedEntryExitFormalities : FactStatus
  /-- 应税船舶负责人向海关提供与其依法履行吨税缴纳义务相适应的担保。 -/
  responsiblePersonProvidesAdequateGuarantee : FactStatus
  /-- 到达港口后依照本法规定向海关申报纳税。 -/
  declaresAndPaysAfterArrivalPerLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13AdvanceDeclarationGuarantee :
    LegalModel (AdvanceDeclarationGuaranteeFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "经海关核准先行申报并办结出入境手续 ∧ 提供相适应担保 ∧ 到达后依法申报纳税的，第13条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第13条第1款三要件：先行申报核准、担保充分性与到港申报的认定由外部事实或有权解释核定。"
     externalFacts := ["是否经海关核准先行申报并办结出入境手续，是否提供与吨税缴纳义务相适应的担保，是否到达港口后依照本法规定向海关申报纳税。"] },
   fun f =>
     (f.approvedForAdvanceDeclarationAndCompletedEntryExitFormalities.and
        f.responsiblePersonProvidesAdequateGuarantee).and
        f.declaresAndPaysAfterArrivalPerLaw⟩

theorem art13_advance_declaration_guarantee_iff (f : AdvanceDeclarationGuaranteeFacts) :
    art13AdvanceDeclarationGuarantee.expected f = .established ↔
      (f.approvedForAdvanceDeclarationAndCompletedEntryExitFormalities = .established ∧
        f.responsiblePersonProvidesAdequateGuarantee = .established ∧
        f.declaresAndPaysAfterArrivalPerLaw = .established) := by
  unfold art13AdvanceDeclarationGuarantee
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art13_advance_declaration_guarantee_negated_iff (f : AdvanceDeclarationGuaranteeFacts) :
    art13AdvanceDeclarationGuarantee.expected f = .negated ↔
      (f.approvedForAdvanceDeclarationAndCompletedEntryExitFormalities = .negated ∨
        f.responsiblePersonProvidesAdequateGuarantee = .negated ∨
        f.declaresAndPaysAfterArrivalPerLaw = .negated) := by
  unfold art13AdvanceDeclarationGuarantee
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art13_advance_declaration_guarantee_edges :
    art13AdvanceDeclarationGuarantee.expected ⟨.established, .established, .established⟩ = .established ∧
    art13AdvanceDeclarationGuarantee.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art13AdvanceDeclarationGuarantee.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art13AdvanceDeclarationGuarantee.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art13AdvanceDeclarationGuarantee.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure GuaranteeCollateralFacts where
  /-- 人民币、可自由兑换货币（第（一）项）。 -/
  rmbOrConvertibleCurrency : FactStatus
  /-- 汇票、本票、支票、债券、存单（第（二）项）。 -/
  billNoteChequeBondOrDeposit : FactStatus
  /-- 银行、非银行金融机构的保函（第（三）项）。 -/
  bankOrNBFILetterOfGuarantee : FactStatus
  /-- 海关依法认可的其他财产、权利（第（四）项）。 -/
  otherPropertyOrRightsRecognizedByCustoms : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13GuaranteeCollateral :
    LegalModel (GuaranteeCollateralFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "属于第13条列举四类财产权利之一的，可用于担保；四项均不成立的，不可用于担保。"
     scopeNote := "只核第13条第2款四类择一；各类财产权利的具体认定由外部事实或有权解释核定。"
     externalFacts := ["是否人民币或可自由兑换货币，是否汇票本票支票债券存单，是否银行或非银行金融机构保函，是否海关依法认可的其他财产权利。"] },
   fun f =>
     (((f.rmbOrConvertibleCurrency.or
        f.billNoteChequeBondOrDeposit).or
        f.bankOrNBFILetterOfGuarantee).or
        f.otherPropertyOrRightsRecognizedByCustoms)⟩

theorem art13_guarantee_collateral_iff (f : GuaranteeCollateralFacts) :
    art13GuaranteeCollateral.expected f = .established ↔
      (f.rmbOrConvertibleCurrency = .established ∨
        f.billNoteChequeBondOrDeposit = .established ∨
        f.bankOrNBFILetterOfGuarantee = .established ∨
        f.otherPropertyOrRightsRecognizedByCustoms = .established) := by
  unfold art13GuaranteeCollateral
  simp only [FactStatus.or_eq_established_iff, or_assoc]

theorem art13_guarantee_collateral_negated_iff (f : GuaranteeCollateralFacts) :
    art13GuaranteeCollateral.expected f = .negated ↔
      (f.rmbOrConvertibleCurrency = .negated ∧
        f.billNoteChequeBondOrDeposit = .negated ∧
        f.bankOrNBFILetterOfGuarantee = .negated ∧
        f.otherPropertyOrRightsRecognizedByCustoms = .negated) := by
  unfold art13GuaranteeCollateral
  simp only [FactStatus.or_eq_negated_iff, and_assoc]

theorem art13_guarantee_collateral_edges :
    art13GuaranteeCollateral.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art13GuaranteeCollateral.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art13GuaranteeCollateral.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art13GuaranteeCollateral.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art13GuaranteeCollateral.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art13GuaranteeCollateral.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art13AdvanceDeclarationGuarantee.reading.source.provision.article.base,
        art13AdvanceDeclarationGuarantee.reading.source.provision.paragraph),
     (art13GuaranteeCollateral.reading.source.provision.article.base,
        art13GuaranteeCollateral.reading.source.provision.paragraph)] =
      [(13, "1"), (13, "2")] := rfl

end CnLaw.Semantics.Economic.TonnageTax.AdvanceDeclarationAndGuarantee
