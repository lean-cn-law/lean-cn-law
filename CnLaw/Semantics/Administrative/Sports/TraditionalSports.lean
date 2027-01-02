import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第八条：传统体育项目与少数民族传统体育运动会

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第八条：

国家鼓励、支持优秀民族、民间、民俗传统体育项目的发掘、整理、保护、推广和创新，定期举办少数民族传统体育运动会。

本模块核验第8条：国家鼓励、支持优秀民族、民间、民俗传统体育项目的发掘、整理、保护、推广和创新 ∧ 定期举办少数民族传统体育运动会 → 第8条要求成立。
“优秀民族、民间、民俗传统体育项目”及“发掘、整理、保护、推广和创新”的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.TraditionalSports

open CnLaw CnLaw.Organization

@[legal_model] structure TraditionalSportsFacts where
  /-- 国家鼓励、支持优秀民族、民间、民俗传统体育项目的发掘、整理、保护、推广和创新。 -/
  encouragesAndSupportsTraditionalSportsWork : FactStatus
  /-- 定期举办少数民族传统体育运动会。 -/
  holdsMinorityTraditionalSportsGamesRegularly : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art8TraditionalSports :
    LegalModel (TraditionalSportsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 8 "1"
       "国家鼓励、支持优秀民族、民间、民俗传统体育项目的发掘、整理、保护、推广和创新，定期举办少数民族传统体育运动会。"
     methods := [.literal]
     conclusion := "国家鼓励、支持优秀民族、民间、民俗传统体育项目的发掘、整理、保护、推广和创新 ∧ 定期举办少数民族传统体育运动会的，第8条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第8条两要件：“优秀民族、民间、民俗传统体育项目”及“发掘、整理、保护、推广和创新”的认定由外部事实或有权解释核定；“定期举办”的频率不在本模型。"
     externalFacts := ["是否鼓励、支持优秀民族、民间、民俗传统体育项目的发掘、整理、保护、推广和创新，是否定期举办少数民族传统体育运动会。"] },
   fun f =>
     f.encouragesAndSupportsTraditionalSportsWork.and
       f.holdsMinorityTraditionalSportsGamesRegularly⟩

theorem art8_traditional_sports_iff (f : TraditionalSportsFacts) :
    art8TraditionalSports.expected f = .established ↔
      (f.encouragesAndSupportsTraditionalSportsWork = .established ∧
        f.holdsMinorityTraditionalSportsGamesRegularly = .established) := by
  unfold art8TraditionalSports
  simp only [FactStatus.and_eq_established_iff]

theorem art8_traditional_sports_negated_iff (f : TraditionalSportsFacts) :
    art8TraditionalSports.expected f = .negated ↔
      (f.encouragesAndSupportsTraditionalSportsWork = .negated ∨
        f.holdsMinorityTraditionalSportsGamesRegularly = .negated) := by
  unfold art8TraditionalSports
  simp only [FactStatus.and_eq_negated_iff]

theorem art8_traditional_sports_edges :
    art8TraditionalSports.expected ⟨.established, .established⟩ = .established ∧
    art8TraditionalSports.expected ⟨.negated, .established⟩ = .negated ∧
    art8TraditionalSports.expected ⟨.established, .negated⟩ = .negated ∧
    art8TraditionalSports.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art8TraditionalSports.reading.source.provision.article.base,
        art8TraditionalSports.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(8, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.TraditionalSports
