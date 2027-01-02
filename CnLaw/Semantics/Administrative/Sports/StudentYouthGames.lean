import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第二十八条：学生（青年）运动会与学校体育运动会

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第二十八条：

国家定期举办全国学生（青年）运动会。地方各级人民政府应当结合实际，定期组织本地区学生（青年）运动会。

学校应当每学年至少举办一次全校性的体育运动会。

鼓励公共体育场地设施免费向学校开放使用，为学校举办体育运动会提供服务保障。

鼓励学校开展多种形式的学生体育交流活动。

本模块核验第28条：国家定期举办全国学生（青年）运动会 ∧ 地方各级人民政府结合实际定期组织本地区学生（青年）运动会 ∧ 学校每学年至少举办一次全校性体育运动会 ∧ 鼓励公共体育场地设施免费向学校开放使用并提供服务保障 ∧ 鼓励学校开展多种形式的学生体育交流活动 → 第28条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.StudentYouthGames

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 28, "1"⟩
  quotation := "国家定期举办全国学生（青年）运动会。地方各级人民政府应当结合实际，定期组织本地区学生（青年）运动会。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 28, "2"⟩
  quotation := "学校应当每学年至少举办一次全校性的体育运动会。"

@[legal_source] def paragraph3Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 28, "3"⟩
  quotation := "鼓励公共体育场地设施免费向学校开放使用，为学校举办体育运动会提供服务保障。"

@[legal_source] def paragraph4Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 28, "4"⟩
  quotation := "鼓励学校开展多种形式的学生体育交流活动。"

@[legal_model] structure StudentYouthGamesFacts where
  /-- 国家定期举办全国学生（青年）运动会。 -/
  stateRegularlyHoldsNationalStudentYouthGames : FactStatus
  /-- 地方各级人民政府结合实际，定期组织本地区学生（青年）运动会。 -/
  localGovernmentsRegularlyOrganizeRegionalStudentYouthGames : FactStatus
  /-- 学校每学年至少举办一次全校性的体育运动会。 -/
  schoolsHoldSchoolWideSportsMeetAnnually : FactStatus
  /-- 公共体育场地设施免费向学校开放使用并提供服务保障。 -/
  publicVenuesOpenFreeAndProvideServiceSupport : FactStatus
  /-- 学校开展多种形式的学生体育交流活动。 -/
  schoolsCarryOutStudentSportsExchangeActivities : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28StudentYouthGames :
    LegalModel (StudentYouthGamesFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定学校每学年至少举办一次全校性体育运动会。"⟩,
       ⟨paragraph3Text, .relatedProvision, "第三款规定鼓励公共体育场地设施免费向学校开放使用并提供服务保障。"⟩,
       ⟨paragraph4Text, .relatedProvision, "第四款规定鼓励学校开展多种形式的学生体育交流活动。"⟩]
     conclusion := "国家定期举办全国学生（青年）运动会 ∧ 地方各级政府结合实际定期组织本地区学生（青年）运动会 ∧ 学校每学年至少举办一次全校性体育运动会 ∧ 公共体育场地设施免费开放并保障服务 ∧ 学校开展多种形式学生体育交流活动的，第28条要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第28条五项要求：“定期”“每学年至少一次”“结合实际”等具体认定由外部事实或有权解释核定；第三、四款为鼓励性规范。"
     externalFacts := ["是否国家定期举办全国学生（青年）运动会，是否地方各级政府结合实际定期组织本地区学生（青年）运动会，是否学校每学年至少举办一次全校性体育运动会，是否公共体育场地设施免费向学校开放并提供服务保障，是否学校开展多种形式的学生体育交流活动。"] },
   fun f =>
     (((f.stateRegularlyHoldsNationalStudentYouthGames.and
        f.localGovernmentsRegularlyOrganizeRegionalStudentYouthGames).and
        f.schoolsHoldSchoolWideSportsMeetAnnually).and
        f.publicVenuesOpenFreeAndProvideServiceSupport).and
        f.schoolsCarryOutStudentSportsExchangeActivities⟩

theorem art28_student_youth_games_iff (f : StudentYouthGamesFacts) :
    art28StudentYouthGames.expected f = .established ↔
      (f.stateRegularlyHoldsNationalStudentYouthGames = .established ∧
        f.localGovernmentsRegularlyOrganizeRegionalStudentYouthGames = .established ∧
        f.schoolsHoldSchoolWideSportsMeetAnnually = .established ∧
        f.publicVenuesOpenFreeAndProvideServiceSupport = .established ∧
        f.schoolsCarryOutStudentSportsExchangeActivities = .established) := by
  unfold art28StudentYouthGames
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art28_student_youth_games_negated_iff (f : StudentYouthGamesFacts) :
    art28StudentYouthGames.expected f = .negated ↔
      (f.stateRegularlyHoldsNationalStudentYouthGames = .negated ∨
        f.localGovernmentsRegularlyOrganizeRegionalStudentYouthGames = .negated ∨
        f.schoolsHoldSchoolWideSportsMeetAnnually = .negated ∨
        f.publicVenuesOpenFreeAndProvideServiceSupport = .negated ∨
        f.schoolsCarryOutStudentSportsExchangeActivities = .negated) := by
  unfold art28StudentYouthGames
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art28_student_youth_games_edges :
    art28StudentYouthGames.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art28StudentYouthGames.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art28StudentYouthGames.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art28StudentYouthGames.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art28StudentYouthGames.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art28StudentYouthGames.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art28StudentYouthGames.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision articles and paragraphs"]
theorem art28_supporting_provisions :
    (paragraph2Text.provision.article.base = 28 ∧ paragraph2Text.provision.paragraph = "2") ∧
    (paragraph3Text.provision.article.base = 28 ∧ paragraph3Text.provision.paragraph = "3") ∧
    (paragraph4Text.provision.article.base = 28 ∧ paragraph4Text.provision.paragraph = "4") := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28StudentYouthGames.reading.source.provision.article.base,
        art28StudentYouthGames.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(28, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.StudentYouthGames
