import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十二条：运动员培养、教育与义务

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十二条：

国家加强对运动员的培养和管理，对运动员进行爱国主义、集体主义和社会主义教育，以及道德、纪律和法治教育。

运动员应当积极参加训练和竞赛，团结协作，勇于奉献，顽强拼搏，不断提高竞技水平。

本模块核验第42条：国家加强对运动员的培养和管理 ∧ 对运动员进行爱国主义、集体主义、社会主义及道德、纪律和法治教育 ∧ 运动员积极参加训练和竞赛 ∧ 团结协作 ∧ 勇于奉献 ∧ 顽强拼搏 ∧ 不断提高竞技水平 → 第42条要求成立。
各项要求的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 42, "1"⟩
  quotation := "国家加强对运动员的培养和管理，对运动员进行爱国主义、集体主义和社会主义教育，以及道德、纪律和法治教育。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 42, "2"⟩
  quotation := "运动员应当积极参加训练和竞赛，团结协作，勇于奉献，顽强拼搏，不断提高竞技水平。"

@[legal_model] structure AthleteTrainingAndEducationFacts where
  /-- 国家加强对运动员的培养和管理。 -/
  stateStrengthensAthleteTrainingAndManagement : FactStatus
  /-- 对运动员进行爱国主义、集体主义和社会主义教育，以及道德、纪律和法治教育。 -/
  conductsIdeologicalMoralDisciplineAndRuleOfLawEducation : FactStatus
  /-- 运动员积极参加训练和竞赛。 -/
  athletesActivelyParticipateInTrainingAndCompetition : FactStatus
  /-- 团结协作。 -/
  uniteAndCooperate : FactStatus
  /-- 勇于奉献。 -/
  dareToMakeContributions : FactStatus
  /-- 顽强拼搏。 -/
  striveTenaciously : FactStatus
  /-- 不断提高竞技水平。 -/
  continuouslyImproveCompetitiveLevel : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art42AthleteTrainingAndEducation :
    LegalModel (AthleteTrainingAndEducationFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定运动员参加训练竞赛、团结协作、勇于奉献、顽强拼搏并提高竞技水平的义务。"⟩]
     conclusion := "加强运动员培养和管理 ∧ 开展思想、道德、纪律和法治教育 ∧ 运动员积极参加训练竞赛 ∧ 团结协作 ∧ 勇于奉献 ∧ 顽强拼搏 ∧ 不断提高竞技水平的，第42条要求成立；七要件之一不成立的不成立。"
     scopeNote := "只核第42条七要件：教育培训内容与运动员义务各项的认定由外部事实或有权解释核定。"
     externalFacts := ["是否加强运动员培养和管理，是否进行爱国主义、集体主义、社会主义及道德、纪律和法治教育，是否运动员积极参加训练和竞赛，是否团结协作，是否勇于奉献，是否顽强拼搏，是否不断提高竞技水平。"] },
   fun f =>
     ((((((f.stateStrengthensAthleteTrainingAndManagement.and
        f.conductsIdeologicalMoralDisciplineAndRuleOfLawEducation).and
        f.athletesActivelyParticipateInTrainingAndCompetition).and
        f.uniteAndCooperate).and
        f.dareToMakeContributions).and
        f.striveTenaciously).and
        f.continuouslyImproveCompetitiveLevel)⟩

theorem art42_athlete_training_education_iff (f : AthleteTrainingAndEducationFacts) :
    art42AthleteTrainingAndEducation.expected f = .established ↔
      (f.stateStrengthensAthleteTrainingAndManagement = .established ∧
        f.conductsIdeologicalMoralDisciplineAndRuleOfLawEducation = .established ∧
        f.athletesActivelyParticipateInTrainingAndCompetition = .established ∧
        f.uniteAndCooperate = .established ∧
        f.dareToMakeContributions = .established ∧
        f.striveTenaciously = .established ∧
        f.continuouslyImproveCompetitiveLevel = .established) := by
  unfold art42AthleteTrainingAndEducation
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art42_athlete_training_education_negated_iff (f : AthleteTrainingAndEducationFacts) :
    art42AthleteTrainingAndEducation.expected f = .negated ↔
      (f.stateStrengthensAthleteTrainingAndManagement = .negated ∨
        f.conductsIdeologicalMoralDisciplineAndRuleOfLawEducation = .negated ∨
        f.athletesActivelyParticipateInTrainingAndCompetition = .negated ∨
        f.uniteAndCooperate = .negated ∨
        f.dareToMakeContributions = .negated ∨
        f.striveTenaciously = .negated ∨
        f.continuouslyImproveCompetitiveLevel = .negated) := by
  unfold art42AthleteTrainingAndEducation
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art42_athlete_training_education_edges :
    art42AthleteTrainingAndEducation.expected ⟨.established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art42AthleteTrainingAndEducation.expected ⟨.negated, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art42AthleteTrainingAndEducation.expected ⟨.established, .negated, .established, .established, .established, .established, .established⟩ = .negated ∧
    art42AthleteTrainingAndEducation.expected ⟨.established, .established, .negated, .established, .established, .established, .established⟩ = .negated ∧
    art42AthleteTrainingAndEducation.expected ⟨.established, .established, .established, .negated, .established, .established, .established⟩ = .negated ∧
    art42AthleteTrainingAndEducation.expected ⟨.established, .established, .established, .established, .negated, .established, .established⟩ = .negated ∧
    art42AthleteTrainingAndEducation.expected ⟨.established, .established, .established, .established, .established, .negated, .established⟩ = .negated ∧
    art42AthleteTrainingAndEducation.expected ⟨.established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art42AthleteTrainingAndEducation.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art42_supporting_provision :
    paragraph2Text.provision.article.base = 42 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art42AthleteTrainingAndEducation.reading.source.provision.article.base,
        art42AthleteTrainingAndEducation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(42, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AthleteTrainingAndEducation
