import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十六条：社区矫正工作队伍建设

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十六条：

国家推进高素质的社区矫正工作队伍建设。社区矫正机构应当加强对社区矫正工作人员的管理、监督、培训和职业保障，不断提高社区矫正工作的规范化、专业化水平。

本模块核验第16条的两组要求：
国家推进高素质队伍建设：国家推进 ∧ 高素质 ∧ 社区矫正工作队伍建设 → 第16条第一句要求成立；
社区矫正机构加强管理与提升水平：加强对社区矫正工作人员的管理 ∧ 监督 ∧ 培训 ∧ 职业保障 ∧ 不断提高社区矫正工作的规范化、专业化水平 → 第16条第二句要求成立。
“高素质”“社区矫正工作队伍建设”“管理、监督、培训、职业保障”“规范化、专业化水平”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.TeamBuilding

open CnLaw CnLaw.Organization

/-! ## 一、第16条第一句：国家推进高素质队伍建设 -/

@[legal_model] structure TeamBuildingFacts where
  /-- 国家推进。 -/
  statePromotes : FactStatus
  /-- 高素质。 -/
  highQuality : FactStatus
  /-- 社区矫正工作队伍建设。 -/
  teamBuilding : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16TeamBuilding :
    LegalModel (TeamBuildingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 16 "1"
       "国家推进高素质的社区矫正工作队伍建设。"
     methods := [.literal]
     conclusion := "国家推进 ∧ 高素质 ∧ 社区矫正工作队伍建设的，第16条第一句要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第16条第一句“国家推进高素质的社区矫正工作队伍建设”的三要件：“高素质”“社区矫正工作队伍建设”的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否推进，是否高素质，是否社区矫正工作队伍建设。"] },
   fun f => (f.statePromotes.and f.highQuality).and f.teamBuilding⟩

theorem art16_team_building_iff (f : TeamBuildingFacts) :
    art16TeamBuilding.expected f = .established ↔
      (f.statePromotes = .established ∧
        f.highQuality = .established ∧
        f.teamBuilding = .established) := by
  unfold art16TeamBuilding
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art16_team_building_negated_iff (f : TeamBuildingFacts) :
    art16TeamBuilding.expected f = .negated ↔
      (f.statePromotes = .negated ∨
        f.highQuality = .negated ∨
        f.teamBuilding = .negated) := by
  unfold art16TeamBuilding
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art16_team_building_edges :
    art16TeamBuilding.expected ⟨.established, .established, .established⟩ = .established ∧
    art16TeamBuilding.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art16TeamBuilding.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art16TeamBuilding.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art16TeamBuilding.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第16条第二句：管理、监督、培训、职业保障与水平提升 -/

@[legal_model] structure StaffDevelopmentFacts where
  /-- 加强对社区矫正工作人员的管理。 -/
  strengthensManagement : FactStatus
  /-- 监督。 -/
  strengthensSupervision : FactStatus
  /-- 培训。 -/
  strengthensTraining : FactStatus
  /-- 职业保障。 -/
  strengthensOccupationalProtection : FactStatus
  /-- 不断提高社区矫正工作的规范化、专业化水平。 -/
  improvesStandardizationAndProfessionalism : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16StaffDevelopment :
    LegalModel (StaffDevelopmentFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 16 "1"
       "社区矫正机构应当加强对社区矫正工作人员的管理、监督、培训和职业保障，不断提高社区矫正工作的规范化、专业化水平。"
     methods := [.literal]
     conclusion := "加强对社区矫正工作人员的管理 ∧ 监督 ∧ 培训 ∧ 职业保障 ∧ 不断提高社区矫正工作的规范化、专业化水平的，第16条第二句要求成立；五要件之一不成立的不成立。"
     scopeNote := "只核第16条第二句管理、监督、培训、职业保障与水平提升的组合：“管理、监督、培训、职业保障”“规范化、专业化水平”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强对社区矫正工作人员的管理，是否监督，是否培训，是否职业保障，是否不断提高社区矫正工作的规范化、专业化水平。"] },
   fun f =>
     ((((f.strengthensManagement.and f.strengthensSupervision).and
        f.strengthensTraining).and f.strengthensOccupationalProtection).and
       f.improvesStandardizationAndProfessionalism)⟩

theorem art16_staff_development_iff (f : StaffDevelopmentFacts) :
    art16StaffDevelopment.expected f = .established ↔
      (f.strengthensManagement = .established ∧
        f.strengthensSupervision = .established ∧
        f.strengthensTraining = .established ∧
        f.strengthensOccupationalProtection = .established ∧
        f.improvesStandardizationAndProfessionalism = .established) := by
  unfold art16StaffDevelopment
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art16_staff_development_negated_iff (f : StaffDevelopmentFacts) :
    art16StaffDevelopment.expected f = .negated ↔
      (f.strengthensManagement = .negated ∨
        f.strengthensSupervision = .negated ∨
        f.strengthensTraining = .negated ∨
        f.strengthensOccupationalProtection = .negated ∨
        f.improvesStandardizationAndProfessionalism = .negated) := by
  unfold art16StaffDevelopment
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art16_staff_development_edges :
    art16StaffDevelopment.expected
      ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art16StaffDevelopment.expected
      ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art16StaffDevelopment.expected
      ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art16StaffDevelopment.expected
      ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art16StaffDevelopment.expected
      ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art16StaffDevelopment.expected
      ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art16StaffDevelopment.expected
      ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16TeamBuilding.reading.source.provision.article.base,
        art16TeamBuilding.reading.source.provision.paragraph),
      (art16StaffDevelopment.reading.source.provision.article.base,
        art16StaffDevelopment.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(16, "1"), (16, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.TeamBuilding
