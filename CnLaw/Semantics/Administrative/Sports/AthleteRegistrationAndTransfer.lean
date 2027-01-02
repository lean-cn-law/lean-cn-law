import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第四十五条：运动员注册与交流

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第四十五条：

国家依法保障运动员选择注册与交流的权利。

运动员可以参加单项体育协会的注册，并按照有关规定进行交流。

本模块核验第45条：国家依法保障运动员选择注册与交流的权利 ∧ 运动员可以参加单项体育协会的注册并按照有关规定进行交流 → 第45条要求成立。
注册与交流规则的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 45, "1"⟩
  quotation := "国家依法保障运动员选择注册与交流的权利。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_025", "2022-06-24", 45, "2"⟩
  quotation := "运动员可以参加单项体育协会的注册，并按照有关规定进行交流。"

@[legal_model] structure AthleteRegistrationAndTransferFacts where
  /-- 国家依法保障运动员选择注册与交流的权利。 -/
  stateGuaranteesAthletesRightToChooseRegistrationAndTransfer : FactStatus
  /-- 运动员可以参加单项体育协会的注册，并按照有关规定进行交流。 -/
  athletesMayRegisterWithAssociationAndTransferPerRules : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art45AthleteRegistrationAndTransfer :
    LegalModel (AthleteRegistrationAndTransferFacts → FactStatus) :=
  ⟨{ source := paragraph1Text
     methods := [.literal]
     supporting := [⟨paragraph2Text, .relatedProvision, "第二款规定运动员可以参加单项体育协会的注册并按照有关规定进行交流。"⟩]
     conclusion := "国家依法保障运动员选择注册与交流的权利 ∧ 运动员可以参加单项体育协会的注册并按照有关规定进行交流的，第45条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第45条两要件：选择注册与交流权及注册交流规则的认定由外部事实或有权解释核定；第二款为授权性规范。"
     externalFacts := ["是否国家依法保障运动员选择注册与交流的权利，是否运动员可以参加单项体育协会注册并按照有关规定进行交流。"] },
   fun f =>
     f.stateGuaranteesAthletesRightToChooseRegistrationAndTransfer.and
       f.athletesMayRegisterWithAssociationAndTransferPerRules⟩

theorem art45_athlete_registration_transfer_iff (f : AthleteRegistrationAndTransferFacts) :
    art45AthleteRegistrationAndTransfer.expected f = .established ↔
      (f.stateGuaranteesAthletesRightToChooseRegistrationAndTransfer = .established ∧
        f.athletesMayRegisterWithAssociationAndTransferPerRules = .established) := by
  unfold art45AthleteRegistrationAndTransfer
  simp only [FactStatus.and_eq_established_iff]

theorem art45_athlete_registration_transfer_negated_iff (f : AthleteRegistrationAndTransferFacts) :
    art45AthleteRegistrationAndTransfer.expected f = .negated ↔
      (f.stateGuaranteesAthletesRightToChooseRegistrationAndTransfer = .negated ∨
        f.athletesMayRegisterWithAssociationAndTransferPerRules = .negated) := by
  unfold art45AthleteRegistrationAndTransfer
  simp only [FactStatus.and_eq_negated_iff]

theorem art45_athlete_registration_transfer_edges :
    art45AthleteRegistrationAndTransfer.expected ⟨.established, .established⟩ = .established ∧
    art45AthleteRegistrationAndTransfer.expected ⟨.negated, .established⟩ = .negated ∧
    art45AthleteRegistrationAndTransfer.expected ⟨.established, .negated⟩ = .negated ∧
    art45AthleteRegistrationAndTransfer.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_auxiliary "pins supporting provision article and paragraph"]
theorem art45_supporting_provision :
    paragraph2Text.provision.article.base = 45 ∧
      paragraph2Text.provision.paragraph = "2" := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art45AthleteRegistrationAndTransfer.reading.source.provision.article.base,
        art45AthleteRegistrationAndTransfer.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(45, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.AthleteRegistrationAndTransfer
