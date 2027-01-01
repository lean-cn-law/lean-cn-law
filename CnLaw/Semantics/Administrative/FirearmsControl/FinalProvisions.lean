import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

import CnLaw.Kernel.TimePeriod
/-!
# 《中华人民共和国枪支管理法》第四十六条至第五十条：定义、特别管理与附则

现行《中华人民共和国枪支管理法》（`cn_04_030`，2015-04-24 修正并施行）本批次覆盖：
- 第四十六条：枪支定义三要件；
- 第四十七条：游艺活动配置口径不超过 4.5 毫米气步枪（按十分之一毫米精确 Nat 临界值 45）及具体管理办法、影视剧道具枪支管理办法、博物馆纪念馆展览馆保存展览枪支管理办法；
- 第四十八条：制造、配售、运输枪支主要零部件和用于枪支的弹药适用本法有关规定；
- 第四十九条：枪支管理证件由国务院公安部门制定；
- 第五十条：本法自1996年10月1日起施行（精确公历日期 Ymd 边界）。

本模块不认定立法缺陷；“等”开放式要件、具体管理办法及历史版本溯及力由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.FirearmsControl.FinalProvisions

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure Art46Facts where
  poweredByGunpowderOrCompressedGasOrOther : FactStatus
  usesTubularDeviceToFireMetalProjectilesOrOtherSubstances : FactStatus
  sufficientToCauseInjuryDeathOrLossOfConsciousness : FactStatus
  isFirearmWithinMeaningOfThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art46 :
    LegalModel (Art46Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 46 "1"
       "本法所称枪支，是指以火药或者压缩气体等为动力，利用管状器具发射金属弹丸或者其他物质，足以致人伤亡或者丧失知觉的各种枪支。"
     methods := [.literal]
     conclusion := "以火药或压缩气体等为动力 ∧ 利用管状器具发射金属弹丸或其他物质 ∧ 足以致人伤亡或丧失知觉 的，属于本法所称枪支；要件不全视为未触发。"
     scopeNote := "只核第46条枪支定义三要件：动力、管状器具发射物及致伤/丧失知觉认定由外部事实或有权解释核定；“等”开放要件不扩张为封闭定义。"
     externalFacts := ["是否以火药或者压缩气体等为动力", "是否利用管状器具发射金属弹丸或者其他物质", "是否足以致人伤亡或者丧失知觉", "是否属于本法所称枪支"] },
   fun f =>
     ((f.poweredByGunpowderOrCompressedGasOrOther.and
        f.usesTubularDeviceToFireMetalProjectilesOrOtherSubstances).and
        f.sufficientToCauseInjuryDeathOrLossOfConsciousness).not.or
        f.isFirearmWithinMeaningOfThisLaw⟩

theorem art46_iff (f : Art46Facts) :
    art46.expected f = .established ↔
      ((f.poweredByGunpowderOrCompressedGasOrOther = .negated ∨
          f.usesTubularDeviceToFireMetalProjectilesOrOtherSubstances = .negated ∨
          f.sufficientToCauseInjuryDeathOrLossOfConsciousness = .negated) ∨
        f.isFirearmWithinMeaningOfThisLaw = .established) := by
  unfold art46
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art46_negated_iff (f : Art46Facts) :
    art46.expected f = .negated ↔
      (f.poweredByGunpowderOrCompressedGasOrOther = .established ∧
        f.usesTubularDeviceToFireMetalProjectilesOrOtherSubstances = .established ∧
        f.sufficientToCauseInjuryDeathOrLossOfConsciousness = .established ∧
        f.isFirearmWithinMeaningOfThisLaw = .negated) := by
  unfold art46
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art46_edges :
    art46.expected ⟨.negated, .established, .established, .negated⟩ = .established ∧
    art46.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art46.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art46.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art46.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art46.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art47Paragraph1Facts where
  entitiesOrIndividualsCarryOutRecreationalActivities : FactStatus
  caliberTenthsMillimeters : Nat
  mayEquipAirRifle : FactStatus
  specificMeasuresFormulatedByStateCouncilPublicSecurityDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47Paragraph1 :
    LegalModel (Art47Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 47 "1"
       "单位和个人为开展游艺活动，可以配置口径不超过4.5毫米的气步枪。具体管理办法由国务院公安部门制定。"
     methods := [.literal]
     conclusion := "为开展游艺活动的单位和个人，配置口径不超过 4.5 毫米（精确 Nat 十分之一毫米值≤45）气步枪获授权，且具体管理办法须由国务院公安部门制定；两项均满足方成立。"
     scopeNote := "只核第47条第1款授权配置与管理办法制定：4.5 毫米按十分之一毫米整数 45 精确建模，边界 44/45/46；游艺活动认定与具体管理办法内容由外部事实或有权解释核定。"
     externalFacts := ["是否为单位或者个人为开展游艺活动", "气步枪口径（十分之一毫米整数）", "是否可以配置气步枪", "是否由国务院公安部门制定具体管理办法"] },
   fun f =>
     ((f.entitiesOrIndividualsCarryOutRecreationalActivities.and
        (FactStatus.ofBool (decide (f.caliberTenthsMillimeters ≤ 45)))).not.or
        f.mayEquipAirRifle).and
      f.specificMeasuresFormulatedByStateCouncilPublicSecurityDepartment⟩

theorem art47_paragraph1_iff (f : Art47Paragraph1Facts) :
    art47Paragraph1.expected f = .established ↔
      ((f.entitiesOrIndividualsCarryOutRecreationalActivities = .negated ∨
          f.caliberTenthsMillimeters > 45 ∨ f.mayEquipAirRifle = .established) ∧
        f.specificMeasuresFormulatedByStateCouncilPublicSecurityDepartment = .established) := by
  unfold art47Paragraph1
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not, Nat.not_le]
  grind

theorem art47_paragraph1_negated_iff (f : Art47Paragraph1Facts) :
    art47Paragraph1.expected f = .negated ↔
      ((((f.entitiesOrIndividualsCarryOutRecreationalActivities = .established ∧
          f.caliberTenthsMillimeters ≤ 45) ∧
          f.mayEquipAirRifle = .negated)) ∨
        f.specificMeasuresFormulatedByStateCouncilPublicSecurityDepartment = .negated) := by
  unfold art47Paragraph1
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff, FactStatus.and_eq_established_iff,
    FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art47_paragraph1_edges :
    art47Paragraph1.expected ⟨.established, 44, .established, .established⟩ = .established ∧
    art47Paragraph1.expected ⟨.established, 45, .established, .established⟩ = .established ∧
    art47Paragraph1.expected ⟨.established, 45, .negated, .established⟩ = .negated ∧
    art47Paragraph1.expected ⟨.established, 46, .negated, .established⟩ = .established ∧
    art47Paragraph1.expected ⟨.negated, 45, .negated, .established⟩ = .established ∧
    art47Paragraph1.expected ⟨.established, 45, .established, .negated⟩ = .negated ∧
    art47Paragraph1.expected ⟨.undetermined, 45, .negated, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art47Paragraph2Facts where
  propFirearmsManagementMeasuresFormulatedByStateCouncilPublicSecurityDepartment : FactStatus
  jointlyWithStateCouncilRadioFilmTelevisionAdministrativeDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47Paragraph2 :
    LegalModel (Art47Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 47 "2"
       "制作影视剧使用的道具枪支的管理办法，由国务院公安部门会同国务院广播电影电视行政主管部门制定。"
     methods := [.literal]
     conclusion := "制作影视剧使用的道具枪支管理办法由国务院公安部门制定 ∧ 会同国务院广播电影电视行政主管部门；两项均满足方成立。"
     scopeNote := "只核第47条第2款影视剧道具枪支管理办法制定主体：道具枪支范围及办法内容由外部事实或有权解释核定。"
     externalFacts := ["是否由国务院公安部门制定制作影视剧使用的道具枪支管理办法", "是否会同国务院广播电影电视行政主管部门制定"] },
   fun f =>
     (f.propFirearmsManagementMeasuresFormulatedByStateCouncilPublicSecurityDepartment.and
        f.jointlyWithStateCouncilRadioFilmTelevisionAdministrativeDepartment)⟩

theorem art47_paragraph2_iff (f : Art47Paragraph2Facts) :
    art47Paragraph2.expected f = .established ↔
      (f.propFirearmsManagementMeasuresFormulatedByStateCouncilPublicSecurityDepartment = .established ∧
        f.jointlyWithStateCouncilRadioFilmTelevisionAdministrativeDepartment = .established) := by
  unfold art47Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art47_paragraph2_negated_iff (f : Art47Paragraph2Facts) :
    art47Paragraph2.expected f = .negated ↔
      (f.propFirearmsManagementMeasuresFormulatedByStateCouncilPublicSecurityDepartment = .negated ∨
        f.jointlyWithStateCouncilRadioFilmTelevisionAdministrativeDepartment = .negated) := by
  unfold art47Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art47_paragraph2_edges :
    art47Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art47Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art47Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art47Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art47Paragraph3Facts where
  measuresForFirearmsPreservedOrExhibitedByMuseumsMemorialsExhibitionHallsFormulatedByStateCouncilPublicSecurityDepartment : FactStatus
  jointlyWithRelevantStateCouncilAdministrativeDepartments : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art47Paragraph3 :
    LegalModel (Art47Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 47 "3"
       "博物馆、纪念馆、展览馆保存或者展览枪支的管理办法，由国务院公安部门会同国务院有关行政主管部门制定。"
     methods := [.literal]
     conclusion := "博物馆、纪念馆、展览馆保存或者展览枪支管理办法由国务院公安部门制定 ∧ 会同国务院有关行政主管部门；两项均满足方成立。"
     scopeNote := "只核第47条第3款博物馆纪念馆展览馆保存展览枪支管理办法制定主体：场所类型及办法内容由外部事实或有权解释核定。"
     externalFacts := ["是否由国务院公安部门制定博物馆、纪念馆、展览馆保存或者展览枪支管理办法", "是否会同国务院有关行政主管部门制定"] },
   fun f =>
     (f.measuresForFirearmsPreservedOrExhibitedByMuseumsMemorialsExhibitionHallsFormulatedByStateCouncilPublicSecurityDepartment.and
        f.jointlyWithRelevantStateCouncilAdministrativeDepartments)⟩

theorem art47_paragraph3_iff (f : Art47Paragraph3Facts) :
    art47Paragraph3.expected f = .established ↔
      (f.measuresForFirearmsPreservedOrExhibitedByMuseumsMemorialsExhibitionHallsFormulatedByStateCouncilPublicSecurityDepartment = .established ∧
        f.jointlyWithRelevantStateCouncilAdministrativeDepartments = .established) := by
  unfold art47Paragraph3
  simp only [FactStatus.and_eq_established_iff]

theorem art47_paragraph3_negated_iff (f : Art47Paragraph3Facts) :
    art47Paragraph3.expected f = .negated ↔
      (f.measuresForFirearmsPreservedOrExhibitedByMuseumsMemorialsExhibitionHallsFormulatedByStateCouncilPublicSecurityDepartment = .negated ∨
        f.jointlyWithRelevantStateCouncilAdministrativeDepartments = .negated) := by
  unfold art47Paragraph3
  simp only [FactStatus.and_eq_negated_iff]

theorem art47_paragraph3_edges :
    art47Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art47Paragraph3.expected ⟨.negated, .established⟩ = .negated ∧
    art47Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art47Paragraph3.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art48Facts where
  majorComponentsOfFirearms : FactStatus
  ammunitionUsedForFirearms : FactStatus
  relevantProvisionsOfThisLawApply : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art48 :
    LegalModel (Art48Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 48 "1"
       "制造、配售、运输枪支的主要零部件和用于枪支的弹药，适用本法的有关规定。"
     methods := [.literal]
     conclusion := "枪支主要零部件 ∨ 用于枪支的弹药，适用本法有关规定；两类对象均不成立视为未触发。"
     scopeNote := "只核第48条主要零部件与弹药适用范围：主要零部件、用于枪支的弹药及具体适用条款由外部事实或有权解释核定。"
     externalFacts := ["是否属于制造、配售、运输枪支的主要零部件", "是否属于用于枪支的弹药", "是否适用本法有关规定"] },
   fun f =>
     (f.majorComponentsOfFirearms.or f.ammunitionUsedForFirearms).not.or
       f.relevantProvisionsOfThisLawApply⟩

theorem art48_iff (f : Art48Facts) :
    art48.expected f = .established ↔
      ((f.majorComponentsOfFirearms = .negated ∧ f.ammunitionUsedForFirearms = .negated) ∨
        f.relevantProvisionsOfThisLawApply = .established) := by
  unfold art48
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.or_eq_negated_iff]

theorem art48_negated_iff (f : Art48Facts) :
    art48.expected f = .negated ↔
      ((f.majorComponentsOfFirearms = .established ∨
          f.ammunitionUsedForFirearms = .established) ∧
        f.relevantProvisionsOfThisLawApply = .negated) := by
  unfold art48
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.or_eq_established_iff]

theorem art48_edges :
    art48.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art48.expected ⟨.established, .negated, .established⟩ = .established ∧
    art48.expected ⟨.negated, .established, .established⟩ = .established ∧
    art48.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art48.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art48.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art49Facts where
  firearmManagementCertificatesAreFormulated : FactStatus
  formulatingAuthorityIsStateCouncilPublicSecurityDepartment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art49 :
    LegalModel (Art49Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 49 "1"
       "枪支管理证件由国务院公安部门制定。"
     methods := [.literal]
     conclusion := "枪支管理证件须经制定 ∧ 制定主体为国务院公安部门；两项均满足方成立。"
     scopeNote := "只核第49条枪支管理证件制定主体：证件种类、格式及具体制定程序由外部事实或有权解释核定。"
     externalFacts := ["枪支管理证件是否已经制定", "制定主体是否为国务院公安部门"] },
   fun f =>
     (f.firearmManagementCertificatesAreFormulated.and
        f.formulatingAuthorityIsStateCouncilPublicSecurityDepartment)⟩

theorem art49_iff (f : Art49Facts) :
    art49.expected f = .established ↔
      (f.firearmManagementCertificatesAreFormulated = .established ∧
        f.formulatingAuthorityIsStateCouncilPublicSecurityDepartment = .established) := by
  unfold art49
  simp only [FactStatus.and_eq_established_iff]

theorem art49_negated_iff (f : Art49Facts) :
    art49.expected f = .negated ↔
      (f.firearmManagementCertificatesAreFormulated = .negated ∨
        f.formulatingAuthorityIsStateCouncilPublicSecurityDepartment = .negated) := by
  unfold art49
  simp only [FactStatus.and_eq_negated_iff]

theorem art49_edges :
    art49.expected ⟨.established, .established⟩ = .established ∧
    art49.expected ⟨.negated, .established⟩ = .negated ∧
    art49.expected ⟨.established, .negated⟩ = .negated ∧
    art49.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] def art50EffectiveOnDate : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_030", "2015-04-24"⟩ 50 "1"
       "本法自1996年10月1日起施行。"
     methods := [.literal]
     conclusion := "《中华人民共和国枪支管理法》自1996年10月1日起施行；有效公历日期不早于1996年10月1日即落入施行日起范围。"
     scopeNote := "无效日期保持未决；2009-08-27、2015-04-24 修正后的历史过渡适用另核。"
     externalFacts := ["待核验的公历日期。"] },
   fun queryDay =>
     if !queryDay.valid then .undetermined
     else FactStatus.ofBool ((Ymd.mk 1996 10 1).le queryDay)⟩

theorem art50_effective_date_boundary :
    art50EffectiveOnDate.expected ⟨1996, 9, 30⟩ = .negated ∧
    art50EffectiveOnDate.expected ⟨1996, 10, 1⟩ = .established ∧
    art50EffectiveOnDate.expected ⟨2015, 4, 24⟩ = .established ∧
    art50EffectiveOnDate.expected ⟨1996, 2, 30⟩ = .undetermined := by
  decide

theorem art50_effective_iff (d : Ymd) :
    (d.valid = false → art50EffectiveOnDate.expected d = .undetermined) ∧
    (d.valid = true →
      (art50EffectiveOnDate.expected d = .established ↔ (Ymd.mk 1996 10 1).le d = true) ∧
      (art50EffectiveOnDate.expected d = .negated ↔ (Ymd.mk 1996 10 1).le d = false)) := by
  refine ⟨fun hv => by simp [art50EffectiveOnDate, hv], fun hv => ?_⟩
  cases hle : (Ymd.mk 1996 10 1).le d <;>
    simp [art50EffectiveOnDate, hv, hle, FactStatus.ofBool]

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art46.reading.source.provision.article.base, art46.reading.source.provision.paragraph),
     (art47Paragraph1.reading.source.provision.article.base, art47Paragraph1.reading.source.provision.paragraph),
     (art47Paragraph2.reading.source.provision.article.base, art47Paragraph2.reading.source.provision.paragraph),
     (art47Paragraph3.reading.source.provision.article.base, art47Paragraph3.reading.source.provision.paragraph),
     (art48.reading.source.provision.article.base, art48.reading.source.provision.paragraph),
     (art49.reading.source.provision.article.base, art49.reading.source.provision.paragraph),
     (art50EffectiveOnDate.reading.source.provision.article.base, art50EffectiveOnDate.reading.source.provision.paragraph)] =
      [(46, "1"), (47, "1"), (47, "2"), (47, "3"), (48, "1"), (49, "1"), (50, "1")] := rfl

end CnLaw.Semantics.Administrative.FirearmsControl.FinalProvisions
