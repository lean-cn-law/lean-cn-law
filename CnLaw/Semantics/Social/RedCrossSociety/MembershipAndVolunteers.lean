import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第三条：会员、团体会员、志愿服务与青少年工作

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第三条：

中华人民共和国公民，不分民族、种族、性别、职业、宗教信仰、教育程度，承认中国红十字会章程并缴纳会费的，可以自愿参加中国红十字会。

企业、事业单位及有关团体通过申请可以成为红十字会的团体会员。

国家鼓励自然人、法人以及其他组织参与红十字志愿服务。

国家支持在学校开展红十字青少年工作。

本模块分款核验第3条：
- 第1款：中国公民 ∧ 承认章程并缴纳会费 ∧ 自愿参加 → 第1款要求成立。
- 第2款：企业、事业单位及有关团体 ∧ 通过申请 ∧ 成为团体会员 → 第2款要求成立。
- 第3款：国家鼓励自然人、法人以及其他组织参与红十字志愿服务 → 第3款要求成立。
- 第4款：国家支持在学校开展红十字青少年工作 → 第4款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 3, "1"⟩
  quotation := "中华人民共和国公民，不分民族、种族、性别、职业、宗教信仰、教育程度，承认中国红十字会章程并缴纳会费的，可以自愿参加中国红十字会。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 3, "2"⟩
  quotation := "企业、事业单位及有关团体通过申请可以成为红十字会的团体会员。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 3, "3"⟩
  quotation := "国家鼓励自然人、法人以及其他组织参与红十字志愿服务。"

@[legal_source] def paragraph4Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 3, "4"⟩
  quotation := "国家支持在学校开展红十字青少年工作。"

@[legal_model] structure IndividualMembershipFacts where
  /-- 中华人民共和国公民。 -/
  prcCitizen : FactStatus
  /-- 承认中国红十字会章程并缴纳会费。 -/
  recognizesCharterAndPaysDues : FactStatus
  /-- 自愿参加中国红十字会。 -/
  voluntarilyJoinsRedCross : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3IndividualMembership :
    LegalModel (IndividualMembershipFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "中国公民 ∧ 承认章程并缴纳会费 ∧ 自愿参加的，第3条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第3条第1款三要件：公民身份、承认章程并缴费与自愿参加的认定由外部事实或有权解释核定；“可以自愿参加”为裁量性规范，由输入事实标明是否参加。"
     externalFacts := ["是否为中华人民共和国公民，是否承认中国红十字会章程并缴纳会费，是否自愿参加中国红十字会。"] },
   fun f =>
     (f.prcCitizen.and f.recognizesCharterAndPaysDues).and
        f.voluntarilyJoinsRedCross⟩

theorem art3_individual_membership_iff (f : IndividualMembershipFacts) :
    art3IndividualMembership.expected f = .established ↔
      (f.prcCitizen = .established ∧
        f.recognizesCharterAndPaysDues = .established ∧
        f.voluntarilyJoinsRedCross = .established) := by
  unfold art3IndividualMembership
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_individual_membership_negated_iff (f : IndividualMembershipFacts) :
    art3IndividualMembership.expected f = .negated ↔
      (f.prcCitizen = .negated ∨
        f.recognizesCharterAndPaysDues = .negated ∨
        f.voluntarilyJoinsRedCross = .negated) := by
  unfold art3IndividualMembership
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_individual_membership_edges :
    art3IndividualMembership.expected ⟨.established, .established, .established⟩ = .established ∧
    art3IndividualMembership.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3IndividualMembership.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art3IndividualMembership.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art3IndividualMembership.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure GroupMembershipFacts where
  /-- 企业、事业单位及有关团体。 -/
  enterpriseInstitutionOrRelevantGroup : FactStatus
  /-- 通过申请。 -/
  appliesForMembership : FactStatus
  /-- 成为红十字会的团体会员。 -/
  becomesGroupMember : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3GroupMembership :
    LegalModel (GroupMembershipFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "企业、事业单位及有关团体 ∧ 通过申请 ∧ 成为团体会员的，第3条第2款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第3条第2款三要件：申请主体资格、申请行为与团体会员身份的认定由外部事实或有权解释核定；“可以成为”为裁量性规范，由输入事实标明是否成为。"
     externalFacts := ["是否为企业、事业单位及有关团体，是否通过申请，是否成为红十字会的团体会员。"] },
   fun f =>
     f.enterpriseInstitutionOrRelevantGroup.and
       (f.appliesForMembership.and f.becomesGroupMember)⟩

theorem art3_group_membership_iff (f : GroupMembershipFacts) :
    art3GroupMembership.expected f = .established ↔
      (f.enterpriseInstitutionOrRelevantGroup = .established ∧
        f.appliesForMembership = .established ∧
        f.becomesGroupMember = .established) := by
  unfold art3GroupMembership
  simp only [FactStatus.and_eq_established_iff]

theorem art3_group_membership_negated_iff (f : GroupMembershipFacts) :
    art3GroupMembership.expected f = .negated ↔
      (f.enterpriseInstitutionOrRelevantGroup = .negated ∨
        f.appliesForMembership = .negated ∨
        f.becomesGroupMember = .negated) := by
  unfold art3GroupMembership
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_group_membership_edges :
    art3GroupMembership.expected ⟨.established, .established, .established⟩ = .established ∧
    art3GroupMembership.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3GroupMembership.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art3GroupMembership.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art3GroupMembership.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure VolunteerEncouragementFacts where
  /-- 国家鼓励自然人、法人以及其他组织参与红十字志愿服务。 -/
  stateEncouragesVolunteerServiceParticipation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3VolunteerEncouragement :
    LegalModel (VolunteerEncouragementFacts → FactStatus) :=
  ⟨{ source := paragraph3Text, methods := [.literal]
     conclusion := "国家鼓励自然人、法人以及其他组织参与红十字志愿服务的，第3条第3款要求成立；否则不成立。"
     scopeNote := "只核第3条第3款：国家鼓励举措及志愿服务参与的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励自然人、法人以及其他组织参与红十字志愿服务。"] },
   fun f => f.stateEncouragesVolunteerServiceParticipation⟩

theorem art3_volunteer_encouragement_iff (f : VolunteerEncouragementFacts) :
    art3VolunteerEncouragement.expected f = .established ↔
      f.stateEncouragesVolunteerServiceParticipation = .established := by
  unfold art3VolunteerEncouragement
  rfl

theorem art3_volunteer_encouragement_negated_iff (f : VolunteerEncouragementFacts) :
    art3VolunteerEncouragement.expected f = .negated ↔
      f.stateEncouragesVolunteerServiceParticipation = .negated := by
  unfold art3VolunteerEncouragement
  rfl

theorem art3_volunteer_encouragement_edges :
    art3VolunteerEncouragement.expected ⟨.established⟩ = .established ∧
    art3VolunteerEncouragement.expected ⟨.negated⟩ = .negated ∧
    art3VolunteerEncouragement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure YouthWorkSupportFacts where
  /-- 国家支持在学校开展红十字青少年工作。 -/
  stateSupportsRedCrossYouthWorkInSchools : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3YouthWorkSupport :
    LegalModel (YouthWorkSupportFacts → FactStatus) :=
  ⟨{ source := paragraph4Text, methods := [.literal]
     conclusion := "国家支持在学校开展红十字青少年工作的，第3条第4款要求成立；否则不成立。"
     scopeNote := "只核第3条第4款：国家支持举措与学校红十字青少年工作的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否支持在学校开展红十字青少年工作。"] },
   fun f => f.stateSupportsRedCrossYouthWorkInSchools⟩

theorem art3_youth_work_support_iff (f : YouthWorkSupportFacts) :
    art3YouthWorkSupport.expected f = .established ↔
      f.stateSupportsRedCrossYouthWorkInSchools = .established := by
  unfold art3YouthWorkSupport
  rfl

theorem art3_youth_work_support_negated_iff (f : YouthWorkSupportFacts) :
    art3YouthWorkSupport.expected f = .negated ↔
      f.stateSupportsRedCrossYouthWorkInSchools = .negated := by
  unfold art3YouthWorkSupport
  rfl

theorem art3_youth_work_support_edges :
    art3YouthWorkSupport.expected ⟨.established⟩ = .established ∧
    art3YouthWorkSupport.expected ⟨.negated⟩ = .negated ∧
    art3YouthWorkSupport.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3IndividualMembership.reading.source.provision.article.base,
        art3IndividualMembership.reading.source.provision.paragraph),
     (art3GroupMembership.reading.source.provision.article.base,
        art3GroupMembership.reading.source.provision.paragraph),
     (art3VolunteerEncouragement.reading.source.provision.article.base,
        art3VolunteerEncouragement.reading.source.provision.paragraph),
     (art3YouthWorkSupport.reading.source.provision.article.base,
        art3YouthWorkSupport.reading.source.provision.paragraph)] =
      [(3, "1"), (3, "2"), (3, "3"), (3, "4")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.MembershipAndVolunteers
