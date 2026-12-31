import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十一条：体育学校建设与竞技体育后备人才培养

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十一条：

国家加强体育运动学校和体育传统特色学校建设，鼓励、支持开展业余体育训练，培养优秀的竞技体育后备人才。

本模块核验第41条：加强体育运动学校和体育传统特色学校建设 ∧ 鼓励、支持开展业余体育训练 ∧ 培养优秀的竞技体育后备人才 → 第41条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ReserveTalentTraining

open CnLaw CnLaw.Organization

@[legal_model] structure ReserveTalentTrainingFacts where
  /-- 加强体育运动学校和体育传统特色学校建设。 -/
  strengthensSportsSchoolsAndTraditionalSportsSchools : FactStatus
  /-- 鼓励、支持开展业余体育训练。 -/
  encouragesAndSupportsAmateurSportsTraining : FactStatus
  /-- 培养优秀的竞技体育后备人才。 -/
  cultivatesOutstandingCompetitiveSportsReserveTalents : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art41ReserveTalentTraining :
    LegalModel (ReserveTalentTrainingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 41 "1"
       "国家加强体育运动学校和体育传统特色学校建设，鼓励、支持开展业余体育训练，培养优秀的竞技体育后备人才。"
     methods := [.literal]
     conclusion := "加强体育运动学校和体育传统特色学校建设 ∧ 鼓励、支持开展业余体育训练 ∧ 培养优秀的竞技体育后备人才的，第41条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第41条三要件：学校建设、业余体育训练与后备人才培养的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强体育运动学校和体育传统特色学校建设，是否鼓励、支持开展业余体育训练，是否培养优秀的竞技体育后备人才。"] },
   fun f =>
     (f.strengthensSportsSchoolsAndTraditionalSportsSchools.and
        f.encouragesAndSupportsAmateurSportsTraining).and
        f.cultivatesOutstandingCompetitiveSportsReserveTalents⟩

theorem art41_reserve_talent_training_iff (f : ReserveTalentTrainingFacts) :
    art41ReserveTalentTraining.expected f = .established ↔
      (f.strengthensSportsSchoolsAndTraditionalSportsSchools = .established ∧
        f.encouragesAndSupportsAmateurSportsTraining = .established ∧
        f.cultivatesOutstandingCompetitiveSportsReserveTalents = .established) := by
  unfold art41ReserveTalentTraining
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art41_reserve_talent_training_negated_iff (f : ReserveTalentTrainingFacts) :
    art41ReserveTalentTraining.expected f = .negated ↔
      (f.strengthensSportsSchoolsAndTraditionalSportsSchools = .negated ∨
        f.encouragesAndSupportsAmateurSportsTraining = .negated ∨
        f.cultivatesOutstandingCompetitiveSportsReserveTalents = .negated) := by
  unfold art41ReserveTalentTraining
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art41_reserve_talent_training_edges :
    art41ReserveTalentTraining.expected ⟨.established, .established, .established⟩ = .established ∧
    art41ReserveTalentTraining.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art41ReserveTalentTraining.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art41ReserveTalentTraining.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art41ReserveTalentTraining.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art41ReserveTalentTraining.reading.source.provision.article.base,
        art41ReserveTalentTraining.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(41, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ReserveTalentTraining
