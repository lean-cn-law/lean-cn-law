import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国母婴保健法》第十二条、第十三条、第十五条：婚前医学检查证明、实施办法与收费减免、医学指导

《中华人民共和国母婴保健法》（`cn_06_011`，2017-11-04 第二次修正，2017-11-05 施行）本专题覆盖：
- 第十二条：男女双方结婚登记时应持有婚前医学检查证明或者医学鉴定证明；
- 第十三条：省级政府制定婚前医学检查制度实施办法（第1款）；规定合理收费标准并对边远贫困地区或交费困难人员减免（第2款）；
- 第十五条：患严重疾病或接触致畸物质且妊娠可能危及孕妇生命安全或严重影响健康/胎儿发育的，医疗保健机构应予医学指导。

本模块不认定立法缺陷；医学检查证明、收费标准、边远贫困地区、交费困难及医学指导等事实由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.MaternalInfantHealth.PremaritalAndMedicalGuidance

open CnLaw CnLaw.Organization

@[legal_model] structure Art12Facts where
  isMarriageRegistration : FactStatus
  holdsPremaritalMedicalExaminationCertificate : FactStatus
  holdsMedicalAppraisalCertificate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12 :
    LegalModel (Art12Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 12 "1"
       "男女双方在结婚登记时，应当持有婚前医学检查证明或者医学鉴定证明。"
     methods := [.literal]
     conclusion := "结婚登记时，须持有婚前医学检查证明 ∨ 医学鉴定证明；非结婚登记视为未触发。"
     scopeNote := "只核第12条结婚登记时证明持有要求：证明类型、有效性与登记事实由外部事实或有权解释核定；两种证明任一成立即可。"
     externalFacts := ["是否在办理结婚登记", "是否持有婚前医学检查证明", "是否持有医学鉴定证明"] },
   fun f =>
     f.isMarriageRegistration.not.or
       (f.holdsPremaritalMedicalExaminationCertificate.or
         f.holdsMedicalAppraisalCertificate)⟩

theorem art12_iff (f : Art12Facts) :
    art12.expected f = .established ↔
      (f.isMarriageRegistration = .negated ∨
        f.holdsPremaritalMedicalExaminationCertificate = .established ∨
        f.holdsMedicalAppraisalCertificate = .established) := by
  unfold art12
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art12_negated_iff (f : Art12Facts) :
    art12.expected f = .negated ↔
      (f.isMarriageRegistration = .established ∧
        f.holdsPremaritalMedicalExaminationCertificate = .negated ∧
        f.holdsMedicalAppraisalCertificate = .negated) := by
  unfold art12
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art12_edges :
    art12.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art12.expected ⟨.established, .established, .negated⟩ = .established ∧
    art12.expected ⟨.established, .negated, .established⟩ = .established ∧
    art12.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art12.expected ⟨.undetermined, .established, .negated⟩ = .established ∧
    art12.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art13Paragraph1Facts where
  isProvincialLevelGovernment : FactStatus
  formulatesImplementationMeasuresForPremaritalMedicalExaminationSystem : FactStatus
  basesOnLocalActualConditions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13Paragraph1 :
    LegalModel (Art13Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 13 "1"
       "省、自治区、直辖市人民政府根据本地区的实际情况，制定婚前医学检查制度实施办法。"
     methods := [.literal]
     conclusion := "省、自治区、直辖市人民政府，须根据本地区实际情况 ∧ 制定婚前医学检查制度实施办法；非省级政府视为未触发。"
     scopeNote := "只核第13条第1款省级政府制定实施办法：省级政府身份、本地实际情况及实施办法内容由外部事实或有权解释核定。"
     externalFacts := ["是否为省、自治区、直辖市人民政府", "是否根据本地区的实际情况", "是否制定婚前医学检查制度实施办法"] },
   fun f =>
     f.isProvincialLevelGovernment.not.or
       (f.basesOnLocalActualConditions.and
         f.formulatesImplementationMeasuresForPremaritalMedicalExaminationSystem)⟩

theorem art13_paragraph1_iff (f : Art13Paragraph1Facts) :
    art13Paragraph1.expected f = .established ↔
      (f.isProvincialLevelGovernment = .negated ∨
        (f.basesOnLocalActualConditions = .established ∧
          f.formulatesImplementationMeasuresForPremaritalMedicalExaminationSystem = .established)) := by
  unfold art13Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art13_paragraph1_negated_iff (f : Art13Paragraph1Facts) :
    art13Paragraph1.expected f = .negated ↔
      (f.isProvincialLevelGovernment = .established ∧
        (f.basesOnLocalActualConditions = .negated ∨
          f.formulatesImplementationMeasuresForPremaritalMedicalExaminationSystem = .negated)) := by
  unfold art13Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art13_paragraph1_edges :
    art13Paragraph1.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art13Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art13Paragraph1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art13Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art13Paragraph1.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art13Paragraph1.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art13Paragraph2Facts where
  isProvincialLevelGovernment : FactStatus
  setsReasonableFeeStandard : FactStatus
  waivesOrReducesFeesForRemotePovertyAreasOrPersonsWithPaymentDifficulty : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art13Paragraph2 :
    LegalModel (Art13Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 13 "2"
       "省、自治区、直辖市人民政府对婚前医学检查应当规定合理的收费标准，对边远贫困地区或者交费确有困难的人员应当给予减免。"
     methods := [.literal]
     conclusion := "省、自治区、直辖市人民政府，须规定合理收费标准 ∧ 对边远贫困地区或交费确有困难人员给予减免；非省级政府视为未触发。"
     scopeNote := "只核第13条第2款收费标准和减免：合理收费标准、边远贫困地区、交费确有困难及减免幅度由外部事实或有权解释核定。"
     externalFacts := ["是否为省、自治区、直辖市人民政府", "是否规定合理的收费标准", "是否对边远贫困地区或者交费确有困难的人员给予减免"] },
   fun f =>
     f.isProvincialLevelGovernment.not.or
       (f.setsReasonableFeeStandard.and
         f.waivesOrReducesFeesForRemotePovertyAreasOrPersonsWithPaymentDifficulty)⟩

theorem art13_paragraph2_iff (f : Art13Paragraph2Facts) :
    art13Paragraph2.expected f = .established ↔
      (f.isProvincialLevelGovernment = .negated ∨
        (f.setsReasonableFeeStandard = .established ∧
          f.waivesOrReducesFeesForRemotePovertyAreasOrPersonsWithPaymentDifficulty = .established)) := by
  unfold art13Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art13_paragraph2_negated_iff (f : Art13Paragraph2Facts) :
    art13Paragraph2.expected f = .negated ↔
      (f.isProvincialLevelGovernment = .established ∧
        (f.setsReasonableFeeStandard = .negated ∨
          f.waivesOrReducesFeesForRemotePovertyAreasOrPersonsWithPaymentDifficulty = .negated)) := by
  unfold art13Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art13_paragraph2_edges :
    art13Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art13Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art13Paragraph2.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art13Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art13Paragraph2.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art13Paragraph2.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art15Facts where
  isMedicalAndHealthCareInstitution : FactStatus
  hasSeriousDiseaseOrExposureToTeratogenicSubstances : FactStatus
  pregnancyMayEndangerMaternalLifeOrSeriouslyAffectMaternalHealthOrFetalDevelopment : FactStatus
  givesMedicalGuidance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art15 :
    LegalModel (Art15Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_011", "2017-11-05"⟩ 15 "1"
       "对患严重疾病或者接触致畸物质，妊娠可能危及孕妇生命安全或者可能严重影响孕妇健康和胎儿正常发育的，医疗保健机构应当予以医学指导。"
     methods := [.literal]
     conclusion := "医疗保健机构对患严重疾病或接触致畸物质且妊娠可能危及孕妇生命安全或严重影响孕妇健康/胎儿发育的，须予以医学指导；任一前提不成立视为未触发。"
     scopeNote := "只核第15条医学指导：医疗保健机构身份、严重疾病/致畸物质接触、妊娠风险及医学指导事实由外部事实或有权解释核定。"
     externalFacts := ["是否为医疗保健机构", "是否患严重疾病或者接触致畸物质", "妊娠是否可能危及孕妇生命安全或者可能严重影响孕妇健康和胎儿正常发育", "是否予以医学指导"] },
   fun f =>
     ((f.isMedicalAndHealthCareInstitution.and
        f.hasSeriousDiseaseOrExposureToTeratogenicSubstances).and
        f.pregnancyMayEndangerMaternalLifeOrSeriouslyAffectMaternalHealthOrFetalDevelopment).not.or
        f.givesMedicalGuidance⟩

theorem art15_iff (f : Art15Facts) :
    art15.expected f = .established ↔
      (f.isMedicalAndHealthCareInstitution = .negated ∨
        f.hasSeriousDiseaseOrExposureToTeratogenicSubstances = .negated ∨
        f.pregnancyMayEndangerMaternalLifeOrSeriouslyAffectMaternalHealthOrFetalDevelopment = .negated ∨
        f.givesMedicalGuidance = .established) := by
  unfold art15
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art15_negated_iff (f : Art15Facts) :
    art15.expected f = .negated ↔
      (f.isMedicalAndHealthCareInstitution = .established ∧
        f.hasSeriousDiseaseOrExposureToTeratogenicSubstances = .established ∧
        f.pregnancyMayEndangerMaternalLifeOrSeriouslyAffectMaternalHealthOrFetalDevelopment = .established ∧
        f.givesMedicalGuidance = .negated) := by
  unfold art15
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art15_edges :
    art15.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art15.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art15.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art15.expected ⟨.negated, .established, .established, .negated⟩ = .established ∧
    art15.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art15.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art15.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12.reading.source.provision.article.base, art12.reading.source.provision.paragraph),
     (art13Paragraph1.reading.source.provision.article.base, art13Paragraph1.reading.source.provision.paragraph),
     (art13Paragraph2.reading.source.provision.article.base, art13Paragraph2.reading.source.provision.paragraph),
     (art15.reading.source.provision.article.base, art15.reading.source.provision.paragraph)] =
      [(12, "1"), (13, "1"), (13, "2"), (15, "1")] := rfl

end CnLaw.Semantics.Social.MaternalInfantHealth.PremaritalAndMedicalGuidance
