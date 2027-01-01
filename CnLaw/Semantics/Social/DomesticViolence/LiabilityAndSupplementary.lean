import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国反家庭暴力法》第三十五条至第三十八条：法律责任与附则

《中华人民共和国反家庭暴力法》（`cn_06_023`，2015-12-27 通过，2016-03-01 施行）本批次覆盖：
- 第三十五条：列举机构及其工作人员未依第14条向公安机关报案、造成严重后果的，由上级主管部门或者本单位对直接负责主管人员和其他直接责任人员依法给予处分；
- 第三十六条：负有反家庭暴力职责的国家工作人员玩忽职守、滥用职权、徇私舞弊的，依法给予处分；构成犯罪的，依法追究刑事责任（两款独立模型）；
- 第三十七条：家庭成员以外共同生活的人之间实施的暴力行为，参照本法规定执行；
- 第三十八条：本法自2016年3月1日起施行（精确公历日期 Ymd 边界）。

本模块不认定立法缺陷；第14条报案义务、机构及人员身份、严重后果、处分与犯罪构成等由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.DomesticViolence.LiabilityAndSupplementary

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] structure Art35Facts where
  isListedInstitutionOrStaff : FactStatus
  failedToReportToPublicSecurityOrganAsRequiredByArticle14 : FactStatus
  causedSeriousConsequences : FactStatus
  superiorDepartmentOrUnitGivesDisciplinarySanctionToDirectlyResponsibleManagersAndPersonnel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art35 :
    LegalModel (Art35Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 35 "1"
       "学校、幼儿园、医疗机构、居民委员会、村民委员会、社会工作服务机构、救助管理机构、福利机构及其工作人员未依照本法第十四条规定向公安机关报案，造成严重后果的，由上级主管部门或者本单位对直接负责的主管人员和其他直接责任人员依法给予处分。"
     methods := [.literal]
     conclusion := "列举机构及其工作人员，未依第14条向公安机关报案 ∧ 造成严重后果 → 由上级主管部门或者本单位对直接负责主管人员和其他直接责任人员依法给予处分；主体或要件不成立视为未触发。"
     scopeNote := "只核第35条未报案造成严重后果的处分责任：列举机构工作人员范围、第14条报案义务违反、严重后果、处分主体与直接责任人员认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于学校、幼儿园、医疗机构、居民委员会、村民委员会、社会工作服务机构、救助管理机构、福利机构及其工作人员", "是否未依照本法第十四条规定向公安机关报案", "是否造成严重后果", "是否由上级主管部门或者本单位对直接负责的主管人员和其他直接责任人员依法给予处分"] },
   fun f =>
     ((f.isListedInstitutionOrStaff.and
        f.failedToReportToPublicSecurityOrganAsRequiredByArticle14).and
        f.causedSeriousConsequences).not.or
        f.superiorDepartmentOrUnitGivesDisciplinarySanctionToDirectlyResponsibleManagersAndPersonnel⟩

theorem art35_iff (f : Art35Facts) :
    art35.expected f = .established ↔
      (f.isListedInstitutionOrStaff = .negated ∨
        f.failedToReportToPublicSecurityOrganAsRequiredByArticle14 = .negated ∨
        f.causedSeriousConsequences = .negated ∨
        f.superiorDepartmentOrUnitGivesDisciplinarySanctionToDirectlyResponsibleManagersAndPersonnel = .established) := by
  unfold art35
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art35_negated_iff (f : Art35Facts) :
    art35.expected f = .negated ↔
      (f.isListedInstitutionOrStaff = .established ∧
        f.failedToReportToPublicSecurityOrganAsRequiredByArticle14 = .established ∧
        f.causedSeriousConsequences = .established ∧
        f.superiorDepartmentOrUnitGivesDisciplinarySanctionToDirectlyResponsibleManagersAndPersonnel = .negated) := by
  unfold art35
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art35_edges :
    art35.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art35.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art35.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art35.expected ⟨.negated, .established, .established, .negated⟩ = .established ∧
    art35.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art35.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art35.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art36DisciplineFacts where
  isStateStaffResponsibleForAntiDomesticViolenceWork : FactStatus
  commitsDerelictionAbuseOfPowerOrFavoritismForIllicitGain : FactStatus
  disciplinarySanctionGivenAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36Discipline :
    LegalModel (Art36DisciplineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 36 "1"
       "负有反家庭暴力职责的国家工作人员玩忽职守、滥用职权、徇私舞弊的，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "负有反家暴职责的国家工作人员，玩忽职守、滥用职权、徇私舞弊 → 依法给予处分；主体或行为不成立视为未触发。"
     scopeNote := "只核第36条处分责任：国家工作人员身份、反家暴职责及玩忽职守滥用职权徇私舞弊认定由外部事实或有权解释核定；刑事责任另由独立模型核验。"
     externalFacts := ["是否为负有反家庭暴力职责的国家工作人员", "是否玩忽职守、滥用职权、徇私舞弊", "是否依法给予处分"] },
   fun f =>
     (f.isStateStaffResponsibleForAntiDomesticViolenceWork.and
        f.commitsDerelictionAbuseOfPowerOrFavoritismForIllicitGain).not.or
        f.disciplinarySanctionGivenAccordingToLaw⟩

theorem art36_discipline_iff (f : Art36DisciplineFacts) :
    art36Discipline.expected f = .established ↔
      (f.isStateStaffResponsibleForAntiDomesticViolenceWork = .negated ∨
        f.commitsDerelictionAbuseOfPowerOrFavoritismForIllicitGain = .negated ∨
        f.disciplinarySanctionGivenAccordingToLaw = .established) := by
  unfold art36Discipline
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art36_discipline_negated_iff (f : Art36DisciplineFacts) :
    art36Discipline.expected f = .negated ↔
      (f.isStateStaffResponsibleForAntiDomesticViolenceWork = .established ∧
        f.commitsDerelictionAbuseOfPowerOrFavoritismForIllicitGain = .established ∧
        f.disciplinarySanctionGivenAccordingToLaw = .negated) := by
  unfold art36Discipline
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art36_discipline_edges :
    art36Discipline.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art36Discipline.expected ⟨.established, .established, .established⟩ = .established ∧
    art36Discipline.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art36Discipline.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art36Discipline.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art36Discipline.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art36CriminalFacts where
  isStateStaffResponsibleForAntiDomesticViolenceWork : FactStatus
  commitsDerelictionAbuseOfPowerOrFavoritismForIllicitGain : FactStatus
  constitutesCrime : FactStatus
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art36Criminal :
    LegalModel (Art36CriminalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 36 "1"
       "负有反家庭暴力职责的国家工作人员玩忽职守、滥用职权、徇私舞弊的，依法给予处分；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "负有反家暴职责的国家工作人员，玩忽职守、滥用职权、徇私舞弊 ∧ 构成犯罪 → 依法追究刑事责任；任一前提不成立视为未触发。"
     scopeNote := "只核第36条刑事责任：国家工作人员身份、行为及犯罪构成认定由外部事实或有权解释核定；处分责任另由独立模型核验。"
     externalFacts := ["是否为负有反家庭暴力职责的国家工作人员", "是否玩忽职守、滥用职权、徇私舞弊", "是否构成犯罪", "是否依法追究刑事责任"] },
   fun f =>
     ((f.isStateStaffResponsibleForAntiDomesticViolenceWork.and
        f.commitsDerelictionAbuseOfPowerOrFavoritismForIllicitGain).and
        f.constitutesCrime).not.or
        f.criminalLiabilityPursuedAccordingToLaw⟩

theorem art36_criminal_iff (f : Art36CriminalFacts) :
    art36Criminal.expected f = .established ↔
      (f.isStateStaffResponsibleForAntiDomesticViolenceWork = .negated ∨
        f.commitsDerelictionAbuseOfPowerOrFavoritismForIllicitGain = .negated ∨
        f.constitutesCrime = .negated ∨
        f.criminalLiabilityPursuedAccordingToLaw = .established) := by
  unfold art36Criminal
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art36_criminal_negated_iff (f : Art36CriminalFacts) :
    art36Criminal.expected f = .negated ↔
      (f.isStateStaffResponsibleForAntiDomesticViolenceWork = .established ∧
        f.commitsDerelictionAbuseOfPowerOrFavoritismForIllicitGain = .established ∧
        f.constitutesCrime = .established ∧
        f.criminalLiabilityPursuedAccordingToLaw = .negated) := by
  unfold art36Criminal
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art36_criminal_edges :
    art36Criminal.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art36Criminal.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art36Criminal.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art36Criminal.expected ⟨.negated, .established, .established, .negated⟩ = .established ∧
    art36Criminal.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art36Criminal.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art36Criminal.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art37Facts where
  betweenPersonsLivingTogetherOtherThanFamilyMembers : FactStatus
  violenceOccurs : FactStatus
  thisLawAppliesByReference : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art37 :
    LegalModel (Art37Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 37 "1"
       "家庭成员以外共同生活的人之间实施的暴力行为，参照本法规定执行。"
     methods := [.literal]
     conclusion := "家庭成员以外共同生活的人之间实施暴力行为 → 参照本法规定执行；主体关系或暴力行为不成立视为未触发。"
     scopeNote := "只核第37条参照适用：家庭成员以外共同生活的关系、暴力行为及参照执行范围由外部事实或有权解释核定。"
     externalFacts := ["是否属于家庭成员以外共同生活的人", "是否实施暴力行为", "是否参照本法规定执行"] },
   fun f =>
     (f.betweenPersonsLivingTogetherOtherThanFamilyMembers.and
        f.violenceOccurs).not.or
        f.thisLawAppliesByReference⟩

theorem art37_iff (f : Art37Facts) :
    art37.expected f = .established ↔
      (f.betweenPersonsLivingTogetherOtherThanFamilyMembers = .negated ∨
        f.violenceOccurs = .negated ∨
        f.thisLawAppliesByReference = .established) := by
  unfold art37
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art37_negated_iff (f : Art37Facts) :
    art37.expected f = .negated ↔
      (f.betweenPersonsLivingTogetherOtherThanFamilyMembers = .established ∧
        f.violenceOccurs = .established ∧
        f.thisLawAppliesByReference = .negated) := by
  unfold art37
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art37_edges :
    art37.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art37.expected ⟨.established, .established, .established⟩ = .established ∧
    art37.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art37.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art37.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art37.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] def art38EffectiveOnDate : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 38 "1"
       "本法自2016年3月1日起施行。"
     methods := [.literal]
     conclusion := "《中华人民共和国反家庭暴力法》自2016年3月1日起施行；有效公历日期不早于2016年3月1日即落入施行日起范围。"
     scopeNote := "无效日期保持未决；历史过渡适用另核。"
     externalFacts := ["待核验的公历日期。"] },
   fun queryDay =>
     if !queryDay.valid then .undetermined
     else FactStatus.ofBool ((Ymd.mk 2016 3 1).le queryDay)⟩

theorem art38_effective_date_boundary :
    art38EffectiveOnDate.expected ⟨2016, 2, 29⟩ = .negated ∧
    art38EffectiveOnDate.expected ⟨2016, 3, 1⟩ = .established ∧
    art38EffectiveOnDate.expected ⟨2016, 3, 2⟩ = .established ∧
    art38EffectiveOnDate.expected ⟨2015, 12, 27⟩ = .negated ∧
    art38EffectiveOnDate.expected ⟨2016, 2, 30⟩ = .undetermined := by
  decide

theorem art38_effective_iff (d : Ymd) :
    (d.valid = false → art38EffectiveOnDate.expected d = .undetermined) ∧
    (d.valid = true →
      (art38EffectiveOnDate.expected d = .established ↔ (Ymd.mk 2016 3 1).le d = true) ∧
      (art38EffectiveOnDate.expected d = .negated ↔ (Ymd.mk 2016 3 1).le d = false)) := by
  refine ⟨fun hv => by simp [art38EffectiveOnDate, hv], fun hv => ?_⟩
  cases hle : (Ymd.mk 2016 3 1).le d <;>
    simp [art38EffectiveOnDate, hv, hle, FactStatus.ofBool]

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art35.reading.source.provision.article.base, art35.reading.source.provision.paragraph),
     (art36Discipline.reading.source.provision.article.base, art36Discipline.reading.source.provision.paragraph),
     (art36Criminal.reading.source.provision.article.base, art36Criminal.reading.source.provision.paragraph),
     (art37.reading.source.provision.article.base, art37.reading.source.provision.paragraph),
     (art38EffectiveOnDate.reading.source.provision.article.base, art38EffectiveOnDate.reading.source.provision.paragraph)] =
      [(35, "1"), (36, "1"), (36, "1"), (37, "1"), (38, "1")] := rfl

end CnLaw.Semantics.Social.DomesticViolence.LiabilityAndSupplementary
