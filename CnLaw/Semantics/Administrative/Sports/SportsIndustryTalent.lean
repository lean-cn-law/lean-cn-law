import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第七十五条：体育产业专业人才培养

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第七十五条：

国家鼓励有条件的高等学校设置体育产业相关专业，开展校企合作，加强职业教育和培训，培养体育产业专业人才，形成有效支撑体育产业发展的人才队伍。

本模块核验第75条：国家鼓励有条件的高等学校设置体育产业相关专业 ∧ 开展校企合作 ∧ 加强职业教育和培训 ∧ 培养体育产业专业人才 ∧ 形成有效支撑体育产业发展的人才队伍 → 第75条要求成立。
各项设置与培养的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent

open CnLaw CnLaw.Organization

@[legal_model] structure SportsIndustryTalentFacts where
  /-- 国家鼓励有条件的高等学校设置体育产业相关专业。 -/
  encouragesQualifiedUniversitiesToOfferSportsIndustryMajors : FactStatus
  /-- 开展校企合作。 -/
  carriesOutUniversityEnterpriseCooperation : FactStatus
  /-- 加强职业教育和培训。 -/
  strengthensVocationalEducationAndTraining : FactStatus
  /-- 培养体育产业专业人才。 -/
  cultivatesSportsIndustryProfessionals : FactStatus
  /-- 形成有效支撑体育产业发展的人才队伍。 -/
  formsTalentTeamSupportingSportsIndustryDevelopment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art75SportsIndustryTalent :
    LegalModel (SportsIndustryTalentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 75 "1"
       "国家鼓励有条件的高等学校设置体育产业相关专业，开展校企合作，加强职业教育和培训，培养体育产业专业人才，形成有效支撑体育产业发展的人才队伍。"
     methods := [.literal]
     conclusion := "鼓励高等学校设置体育产业相关专业 ∧ 开展校企合作 ∧ 加强职业教育和培训 ∧ 培养专业人才 ∧ 形成支撑产业发展人才队伍的，第75条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第75条五要件：专业设置、校企合作、职业培训、人才培养与人才队伍的认定由外部事实或有权解释核定。"
     externalFacts := ["是否鼓励有条件的高等学校设置体育产业相关专业，是否开展校企合作，是否加强职业教育和培训，是否培养体育产业专业人才，是否形成支撑体育产业发展的人才队伍。"] },
   fun f =>
     (((f.encouragesQualifiedUniversitiesToOfferSportsIndustryMajors.and
        f.carriesOutUniversityEnterpriseCooperation).and
        f.strengthensVocationalEducationAndTraining).and
        f.cultivatesSportsIndustryProfessionals).and
        f.formsTalentTeamSupportingSportsIndustryDevelopment⟩

theorem art75_sports_industry_talent_iff (f : SportsIndustryTalentFacts) :
    art75SportsIndustryTalent.expected f = .established ↔
      (f.encouragesQualifiedUniversitiesToOfferSportsIndustryMajors = .established ∧
        f.carriesOutUniversityEnterpriseCooperation = .established ∧
        f.strengthensVocationalEducationAndTraining = .established ∧
        f.cultivatesSportsIndustryProfessionals = .established ∧
        f.formsTalentTeamSupportingSportsIndustryDevelopment = .established) := by
  unfold art75SportsIndustryTalent
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art75_sports_industry_talent_negated_iff (f : SportsIndustryTalentFacts) :
    art75SportsIndustryTalent.expected f = .negated ↔
      (f.encouragesQualifiedUniversitiesToOfferSportsIndustryMajors = .negated ∨
        f.carriesOutUniversityEnterpriseCooperation = .negated ∨
        f.strengthensVocationalEducationAndTraining = .negated ∨
        f.cultivatesSportsIndustryProfessionals = .negated ∨
        f.formsTalentTeamSupportingSportsIndustryDevelopment = .negated) := by
  unfold art75SportsIndustryTalent
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art75_sports_industry_talent_edges :
    art75SportsIndustryTalent.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art75SportsIndustryTalent.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art75SportsIndustryTalent.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art75SportsIndustryTalent.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art75SportsIndustryTalent.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art75SportsIndustryTalent.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art75SportsIndustryTalent.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art75SportsIndustryTalent.reading.source.provision.article.base,
        art75SportsIndustryTalent.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(75, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsIndustryTalent
