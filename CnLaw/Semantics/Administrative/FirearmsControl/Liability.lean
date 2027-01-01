import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国枪支管理法》第三十九条、第四十条、第四十一条、第四十二条、第四十五条：法律责任

现行《中华人民共和国枪支管理法》（`cn_04_030`，2015-04-24 修正并施行）本批次覆盖：
- 第三十九条：未经许可制造、买卖或者运输枪支的刑事责任；单位犯罪的罚金与直接责任人员刑事责任（两款）；
- 第四十条：指定、确定枪支制造销售企业三类违法行为的单位罚金、直接责任人员刑事责任及公安机关责令停业整顿或吊销许可证件；
- 第四十一条：非法持有、私藏枪支及非法运输、携带枪支入境出境的刑事责任；
- 第四十二条：违反运输枪支安全规定、情节严重的刑事责任；未构成犯罪的十五日以下拘留（精确 Nat 15 日）；
- 第四十五条：公安机关工作人员四类违法行为依法追究刑事责任，未构成犯罪的依法给予行政处分。

本模块不认定立法缺陷；违法行为、情节严重、犯罪构成及处罚/处分具体认定，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.FirearmsControl.Liability

open CnLaw CnLaw.Organization

@[legal_model] structure Art39Paragraph1Facts where
  manufacturesTradesOrTransportsFirearmsWithoutLicense : FactStatus
  criminalLiabilityPursuedAccordingToCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39Paragraph1 :
    LegalModel (Art39Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 39 "1"
       "违反本法规定，未经许可制造、买卖或者运输枪支的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "未经许可制造、买卖或者运输枪支的，依照刑法追究刑事责任；行为不成立视为未触发。"
     scopeNote := "只核第39条第1款未经许可制造买卖运输枪支刑事责任：行为及刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否未经许可制造、买卖或者运输枪支", "是否依照刑法有关规定追究刑事责任"] },
   fun f =>
     f.manufacturesTradesOrTransportsFirearmsWithoutLicense.not.or
       f.criminalLiabilityPursuedAccordingToCriminalLaw⟩

theorem art39_paragraph1_iff (f : Art39Paragraph1Facts) :
    art39Paragraph1.expected f = .established ↔
      (f.manufacturesTradesOrTransportsFirearmsWithoutLicense = .negated ∨
        f.criminalLiabilityPursuedAccordingToCriminalLaw = .established) := by
  unfold art39Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art39_paragraph1_negated_iff (f : Art39Paragraph1Facts) :
    art39Paragraph1.expected f = .negated ↔
      (f.manufacturesTradesOrTransportsFirearmsWithoutLicense = .established ∧
        f.criminalLiabilityPursuedAccordingToCriminalLaw = .negated) := by
  unfold art39Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art39_paragraph1_edges :
    art39Paragraph1.expected ⟨.negated, .negated⟩ = .established ∧
    art39Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art39Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art39Paragraph1.expected ⟨.undetermined, .established⟩ = .established ∧
    art39Paragraph1.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art39Paragraph2Facts where
  unitCommittedActInPrecedingParagraph : FactStatus
  unitFined : FactStatus
  directResponsiblePersonnelCriminalLiabilityPursuedAccordingToCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art39Paragraph2 :
    LegalModel (Art39Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 39 "2"
       "单位有前款行为的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "单位有前款行为的，须对单位判处罚金 ∧ 对直接负责主管人员和其他直接责任人员依法追究刑事责任；无前款行为视为未触发。"
     scopeNote := "只核第39条第2款单位犯罪责任：单位实施前款行为、罚金及直接责任人员刑事责任认定由外部事实或有权解释核定。"
     externalFacts := ["单位是否有前款行为", "是否对单位判处罚金", "是否对直接负责的主管人员和其他直接责任人员依照刑法追究刑事责任"] },
   fun f =>
     f.unitCommittedActInPrecedingParagraph.not.or
       (f.unitFined.and
         f.directResponsiblePersonnelCriminalLiabilityPursuedAccordingToCriminalLaw)⟩

theorem art39_paragraph2_iff (f : Art39Paragraph2Facts) :
    art39Paragraph2.expected f = .established ↔
      (f.unitCommittedActInPrecedingParagraph = .negated ∨
        (f.unitFined = .established ∧
          f.directResponsiblePersonnelCriminalLiabilityPursuedAccordingToCriminalLaw = .established)) := by
  unfold art39Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art39_paragraph2_negated_iff (f : Art39Paragraph2Facts) :
    art39Paragraph2.expected f = .negated ↔
      (f.unitCommittedActInPrecedingParagraph = .established ∧
        (f.unitFined = .negated ∨
          f.directResponsiblePersonnelCriminalLiabilityPursuedAccordingToCriminalLaw = .negated)) := by
  unfold art39Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art39_paragraph2_edges :
    art39Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art39Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art39Paragraph2.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art39Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art39Paragraph2.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art39Paragraph2.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art40Facts where
  designatedFirearmManufacturerOrSellerCommitsListedViolations : FactStatus
  unitFined : FactStatus
  directResponsiblePersonnelCriminalLiabilityPursuedAccordingToCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art40 :
    LegalModel (Art40Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 40 "1"
       "依法被指定、确定的枪支制造企业、销售企业，违反本法规定，有下列行为之一的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员依照刑法有关规定追究刑事责任；公安机关可以责令其停业整顿或者吊销其枪支制造许可证件、枪支配售许可证件：\n（一）超过限额或者不按照规定的品种制造、配售枪支的；\n（二）制造无号、重号、假号的枪支的；\n（三）私自销售枪支或者在境内销售为出口制造的枪支的。"
     methods := [.literal]
     conclusion := "指定制造的枪支制造销售企业实施列举三类行为之一的，须对单位判处罚金 ∧ 对直接负责主管人员和其他直接责任人员依法追究刑事责任；未实施视为未触发。"
     scopeNote := "只核第40条单位罚金与直接责任人员刑事责任：指定制造销售企业三类列举行为及刑事责任认定由外部事实或有权解释核定；公安机关可以责令停业整顿或吊销许可证件作为授权措施不另设强制后果。"
     externalFacts := ["是否实施第四十条列举三类行为之一", "是否对单位判处罚金", "是否对直接负责的主管人员和其他直接责任人员依照刑法追究刑事责任"] },
   fun f =>
     f.designatedFirearmManufacturerOrSellerCommitsListedViolations.not.or
       (f.unitFined.and
         f.directResponsiblePersonnelCriminalLiabilityPursuedAccordingToCriminalLaw)⟩

theorem art40_iff (f : Art40Facts) :
    art40.expected f = .established ↔
      (f.designatedFirearmManufacturerOrSellerCommitsListedViolations = .negated ∨
        (f.unitFined = .established ∧
          f.directResponsiblePersonnelCriminalLiabilityPursuedAccordingToCriminalLaw = .established)) := by
  unfold art40
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art40_negated_iff (f : Art40Facts) :
    art40.expected f = .negated ↔
      (f.designatedFirearmManufacturerOrSellerCommitsListedViolations = .established ∧
        (f.unitFined = .negated ∨
          f.directResponsiblePersonnelCriminalLiabilityPursuedAccordingToCriminalLaw = .negated)) := by
  unfold art40
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art40_edges :
    art40.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art40.expected ⟨.established, .established, .established⟩ = .established ∧
    art40.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art40.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art40.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art40.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art41Facts where
  illegallyHoldsOrPossessesFirearms : FactStatus
  illegallyTransportsOrCarriesFirearmsIntoOrOutOfBorder : FactStatus
  criminalLiabilityPursuedAccordingToCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41 :
    LegalModel (Art41Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 41 "1"
       "违反本法规定，非法持有、私藏枪支的，非法运输、携带枪支入境、出境的，依照刑法有关规定追究刑事责任。"
     methods := [.literal]
     conclusion := "非法持有、私藏枪支，或者非法运输、携带枪支入境出境的，依照刑法追究刑事责任；任一情形均不成立视为未触发。"
     scopeNote := "只核第41条非法持有私藏及非法运输携带出入境刑事责任：两类行为及刑事责任认定由外部事实或有权解释核定。"
     externalFacts := ["是否非法持有、私藏枪支", "是否非法运输、携带枪支入境、出境", "是否依照刑法有关规定追究刑事责任"] },
   fun f =>
     (f.illegallyHoldsOrPossessesFirearms.or
        f.illegallyTransportsOrCarriesFirearmsIntoOrOutOfBorder).not.or
        f.criminalLiabilityPursuedAccordingToCriminalLaw⟩

theorem art41_iff (f : Art41Facts) :
    art41.expected f = .established ↔
      ((f.illegallyHoldsOrPossessesFirearms = .negated ∧
          f.illegallyTransportsOrCarriesFirearmsIntoOrOutOfBorder = .negated) ∨
        f.criminalLiabilityPursuedAccordingToCriminalLaw = .established) := by
  unfold art41
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem art41_negated_iff (f : Art41Facts) :
    art41.expected f = .negated ↔
      ((f.illegallyHoldsOrPossessesFirearms = .established ∨
          f.illegallyTransportsOrCarriesFirearmsIntoOrOutOfBorder = .established) ∧
        f.criminalLiabilityPursuedAccordingToCriminalLaw = .negated) := by
  unfold art41
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff]

theorem art41_edges :
    art41.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art41.expected ⟨.established, .negated, .established⟩ = .established ∧
    art41.expected ⟨.negated, .established, .established⟩ = .established ∧
    art41.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art41.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art41.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art42CriminalFacts where
  commitsListedViolationsInFirearmTransport : FactStatus
  circumstancesAreSerious : FactStatus
  criminalLiabilityPursuedAccordingToCriminalLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42Criminal :
    LegalModel (Art42CriminalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 42 "1"
       "违反本法规定，运输枪支未使用安全可靠的运输设备、不设专人押运、枪支弹药未分开运输或者运输途中停留住宿不报告公安机关，情节严重的，依照刑法有关规定追究刑事责任；未构成犯罪的，由公安机关对直接责任人员处十五日以下拘留。"
     methods := [.literal]
     conclusion := "违反运输枪支安全规定且情节严重的，依照刑法追究刑事责任；任一前提不成立视为未触发。"
     scopeNote := "只核第42条运输违规情节严重的刑事责任：违规行为、情节严重及刑事责任认定由外部事实或有权解释核定；未构成犯罪的拘留另由独立模型核验。"
     externalFacts := ["是否违反运输枪支安全规定", "是否情节严重", "是否依照刑法有关规定追究刑事责任"] },
   fun f =>
     (f.commitsListedViolationsInFirearmTransport.and
        f.circumstancesAreSerious).not.or
        f.criminalLiabilityPursuedAccordingToCriminalLaw⟩

theorem art42_criminal_iff (f : Art42CriminalFacts) :
    art42Criminal.expected f = .established ↔
      (f.commitsListedViolationsInFirearmTransport = .negated ∨
        f.circumstancesAreSerious = .negated ∨
        f.criminalLiabilityPursuedAccordingToCriminalLaw = .established) := by
  unfold art42Criminal
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art42_criminal_negated_iff (f : Art42CriminalFacts) :
    art42Criminal.expected f = .negated ↔
      (f.commitsListedViolationsInFirearmTransport = .established ∧
        f.circumstancesAreSerious = .established ∧
        f.criminalLiabilityPursuedAccordingToCriminalLaw = .negated) := by
  unfold art42Criminal
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art42_criminal_edges :
    art42Criminal.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art42Criminal.expected ⟨.established, .established, .established⟩ = .established ∧
    art42Criminal.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art42Criminal.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art42Criminal.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art42Criminal.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art42DetentionFacts where
  commitsListedViolationsInFirearmTransport : FactStatus
  constitutesCrime : FactStatus
  detentionImposedOnDirectResponsiblePersonnel : FactStatus
  detentionDays : Nat
  deriving DecidableEq, Repr

@[legal_model] def art42Detention :
    LegalModel (Art42DetentionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 42 "1"
       "违反本法规定，运输枪支未使用安全可靠的运输设备、不设专人押运、枪支弹药未分开运输或者运输途中停留住宿不报告公安机关，情节严重的，依照刑法有关规定追究刑事责任；未构成犯罪的，由公安机关对直接责任人员处十五日以下拘留。"
     methods := [.literal]
     conclusion := "违反运输枪支安全规定且未构成犯罪的，由公安机关对直接责任人员处十五日以下拘留（精确 Nat 拘留天数≤15）；任一前提不成立视为未触发。"
     scopeNote := "只核第42条未构成犯罪时十五日以下拘留：违规行为、未构成犯罪认定由外部事实或有权解释核定；精确 Nat 拘留天数临界值 15（14/15/16 边界）。"
     externalFacts := ["是否违反运输枪支安全规定", "是否构成犯罪", "是否对直接责任人员处拘留", "拘留天数"] },
   fun f =>
     (f.commitsListedViolationsInFirearmTransport.and
        f.constitutesCrime.not).not.or
        (f.detentionImposedOnDirectResponsiblePersonnel.and
          (FactStatus.ofBool (decide (f.detentionDays ≤ 15))))⟩

theorem art42_detention_iff (f : Art42DetentionFacts) :
    art42Detention.expected f = .established ↔
      (f.commitsListedViolationsInFirearmTransport = .negated ∨ f.constitutesCrime = .established ∨
        (f.detentionImposedOnDirectResponsiblePersonnel = .established ∧ f.detentionDays ≤ 15)) := by
  unfold art42Detention
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.ofBool_eq_established_iff,
    decide_eq_true_eq]
  grind

theorem art42_detention_negated_iff (f : Art42DetentionFacts) :
    art42Detention.expected f = .negated ↔
      (f.commitsListedViolationsInFirearmTransport = .established ∧ f.constitutesCrime = .negated ∧
        (f.detentionImposedOnDirectResponsiblePersonnel = .negated ∨ f.detentionDays > 15)) := by
  unfold art42Detention
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not, Nat.not_le]
  grind

theorem art42_detention_edges :
    art42Detention.expected ⟨.negated, .negated, .negated, 15⟩ = .established ∧
    art42Detention.expected ⟨.established, .established, .negated, 16⟩ = .established ∧
    art42Detention.expected ⟨.established, .negated, .established, 14⟩ = .established ∧
    art42Detention.expected ⟨.established, .negated, .established, 15⟩ = .established ∧
    art42Detention.expected ⟨.established, .negated, .established, 16⟩ = .negated ∧
    art42Detention.expected ⟨.established, .negated, .negated, 15⟩ = .negated ∧
    art42Detention.expected ⟨.undetermined, .negated, .established, 15⟩ = .established ∧
    art42Detention.expected ⟨.undetermined, .negated, .negated, 16⟩ = .undetermined := by
  decide

@[legal_model] structure Art45CriminalFacts where
  policeOfficerCommitsListedMisconduct : FactStatus
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45Criminal :
    LegalModel (Art45CriminalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 45 "1"
       "公安机关工作人员有下列行为之一的，依法追究刑事责任；未构成犯罪的，依法给予行政处分：\n（一）向本法第五条、第六条规定以外的单位和个人配备、配置枪支的；\n（二）违法发给枪支管理证件的；\n（三）将没收的枪支据为己有的；\n（四）不履行枪支管理职责，造成后果的。"
     methods := [.literal]
     conclusion := "公安机关工作人员实施列举四类行为之一的，依法追究刑事责任；未实施视为未触发。"
     scopeNote := "只核第45条公安机关工作人员四类列举行为刑事责任：行为及刑事责任认定由外部事实或有权解释核定；未构成犯罪行政处分另由独立模型核验。"
     externalFacts := ["是否实施第四十五条列举四类行为之一", "是否依法追究刑事责任"] },
   fun f =>
     f.policeOfficerCommitsListedMisconduct.not.or
       f.criminalLiabilityPursuedAccordingToLaw⟩

theorem art45_criminal_iff (f : Art45CriminalFacts) :
    art45Criminal.expected f = .established ↔
      (f.policeOfficerCommitsListedMisconduct = .negated ∨
        f.criminalLiabilityPursuedAccordingToLaw = .established) := by
  unfold art45Criminal
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art45_criminal_negated_iff (f : Art45CriminalFacts) :
    art45Criminal.expected f = .negated ↔
      (f.policeOfficerCommitsListedMisconduct = .established ∧
        f.criminalLiabilityPursuedAccordingToLaw = .negated) := by
  unfold art45Criminal
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art45_criminal_edges :
    art45Criminal.expected ⟨.negated, .negated⟩ = .established ∧
    art45Criminal.expected ⟨.established, .established⟩ = .established ∧
    art45Criminal.expected ⟨.established, .negated⟩ = .negated ∧
    art45Criminal.expected ⟨.undetermined, .established⟩ = .established ∧
    art45Criminal.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art45AdministrativeFacts where
  policeOfficerCommitsListedMisconduct : FactStatus
  constitutesCrime : FactStatus
  administrativeSanctionGivenAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45Administrative :
    LegalModel (Art45AdministrativeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 45 "1"
       "公安机关工作人员有下列行为之一的，依法追究刑事责任；未构成犯罪的，依法给予行政处分：\n（一）向本法第五条、第六条规定以外的单位和个人配备、配置枪支的；\n（二）违法发给枪支管理证件的；\n（三）将没收的枪支据为己有的；\n（四）不履行枪支管理职责，造成后果的。"
     methods := [.literal]
     conclusion := "公安机关工作人员实施列举行为之一且未构成犯罪的，依法给予行政处分；任一前提不成立视为未触发。"
     scopeNote := "只核第45条未构成犯罪行政处分：四类列举行为及未构成犯罪认定由外部事实或有权解释核定；刑事责任另由独立模型核验。"
     externalFacts := ["是否实施第四十五条列举四类行为之一", "是否未构成犯罪", "是否依法给予行政处分"] },
   fun f =>
     (f.policeOfficerCommitsListedMisconduct.and
        f.constitutesCrime.not).not.or
        f.administrativeSanctionGivenAccordingToLaw⟩

theorem art45_administrative_iff (f : Art45AdministrativeFacts) :
    art45Administrative.expected f = .established ↔
      (f.policeOfficerCommitsListedMisconduct = .negated ∨
        f.constitutesCrime = .established ∨
        f.administrativeSanctionGivenAccordingToLaw = .established) := by
  unfold art45Administrative
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art45_administrative_negated_iff (f : Art45AdministrativeFacts) :
    art45Administrative.expected f = .negated ↔
      (f.policeOfficerCommitsListedMisconduct = .established ∧
        f.constitutesCrime = .negated ∧
        f.administrativeSanctionGivenAccordingToLaw = .negated) := by
  unfold art45Administrative
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_established_iff]
  grind

theorem art45_administrative_edges :
    art45Administrative.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art45Administrative.expected ⟨.established, .established, .negated⟩ = .established ∧
    art45Administrative.expected ⟨.established, .negated, .established⟩ = .established ∧
    art45Administrative.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art45Administrative.expected ⟨.undetermined, .negated, .established⟩ = .established ∧
    art45Administrative.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art39Paragraph1.reading.source.provision.article.base, art39Paragraph1.reading.source.provision.paragraph),
     (art39Paragraph2.reading.source.provision.article.base, art39Paragraph2.reading.source.provision.paragraph),
     (art40.reading.source.provision.article.base, art40.reading.source.provision.paragraph),
     (art41.reading.source.provision.article.base, art41.reading.source.provision.paragraph),
     (art42Criminal.reading.source.provision.article.base, art42Criminal.reading.source.provision.paragraph),
     (art42Detention.reading.source.provision.article.base, art42Detention.reading.source.provision.paragraph),
     (art45Criminal.reading.source.provision.article.base, art45Criminal.reading.source.provision.paragraph),
     (art45Administrative.reading.source.provision.article.base, art45Administrative.reading.source.provision.paragraph)] =
      [(39, "1"), (39, "2"), (40, "1"), (41, "1"), (42, "1"), (42, "1"), (45, "1"), (45, "1")] := rfl

end CnLaw.Semantics.Administrative.FirearmsControl.Liability
