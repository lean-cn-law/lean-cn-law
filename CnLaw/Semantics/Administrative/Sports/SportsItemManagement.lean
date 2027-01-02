import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第一百零四条：体育项目管理制度

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第一百零四条：

国家建立体育项目管理制度，新设体育项目由国务院体育行政部门认定。

体育项目目录每四年公布一次。

本模块核验第104条：国家建立体育项目管理制度 ∧ 新设体育项目由国务院体育行政部门认定 ∧ 体育项目目录每四年公布一次 → 第104条要求成立。
项目认定与目录公布周期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.SportsItemManagement

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 104, "1"⟩
  quotation := "国家建立体育项目管理制度，新设体育项目由国务院体育行政部门认定。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 104, "2"⟩
  quotation := "体育项目目录每四年公布一次。"

@[legal_model] structure SportsItemManagementFacts where
  /-- 国家建立体育项目管理制度。 -/
  stateEstablishesSportsItemManagementSystem : FactStatus
  /-- 新设体育项目由国务院体育行政部门认定。 -/
  newSportsItemsRecognizedByStateCouncilSportsDept : FactStatus
  /-- 体育项目目录每四年公布一次。 -/
  catalogPublishedEveryFourYears : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art104SportsItemManagement :
    LegalModel (SportsItemManagementFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定体育项目目录每四年公布一次。"⟩]
     conclusion := "国家建立体育项目管理制度 ∧ 新设体育项目由国务院体育行政部门认定 ∧ 体育项目目录每四年公布一次的，第104条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第104条三要件：项目管理制度、认定主体与目录公布周期的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国家建立体育项目管理制度，是否新设体育项目由国务院体育行政部门认定，是否体育项目目录每四年公布一次。"] },
   fun f =>
     (f.stateEstablishesSportsItemManagementSystem.and
        f.newSportsItemsRecognizedByStateCouncilSportsDept).and
        f.catalogPublishedEveryFourYears⟩

theorem art104_sports_item_management_iff (f : SportsItemManagementFacts) :
    art104SportsItemManagement.expected f = .established ↔
      (f.stateEstablishesSportsItemManagementSystem = .established ∧
        f.newSportsItemsRecognizedByStateCouncilSportsDept = .established ∧
        f.catalogPublishedEveryFourYears = .established) := by
  unfold art104SportsItemManagement
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art104_sports_item_management_negated_iff (f : SportsItemManagementFacts) :
    art104SportsItemManagement.expected f = .negated ↔
      (f.stateEstablishesSportsItemManagementSystem = .negated ∨
        f.newSportsItemsRecognizedByStateCouncilSportsDept = .negated ∨
        f.catalogPublishedEveryFourYears = .negated) := by
  unfold art104SportsItemManagement
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art104_sports_item_management_edges :
    art104SportsItemManagement.expected ⟨.established, .established, .established⟩ = .established ∧
    art104SportsItemManagement.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art104SportsItemManagement.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art104SportsItemManagement.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art104SportsItemManagement.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art104_supporting_provision :
    paragraph2Text.provision.article.base = 104 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art104SportsItemManagement.reading.source.provision.article.base,
        art104SportsItemManagement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(104, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.SportsItemManagement
