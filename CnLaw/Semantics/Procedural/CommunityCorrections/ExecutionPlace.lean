import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第十七条：社区矫正执行地的确定

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第十七条：

社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行时应当确定社区矫正执行地。

社区矫正执行地为社区矫正对象的居住地。社区矫正对象在多个地方居住的，可以确定经常居住地为执行地。

社区矫正对象的居住地、经常居住地无法确定或者不适宜执行社区矫正的，社区矫正决定机关应当根据有利于社区矫正对象接受矫正、更好地融入社会的原则，确定执行地。

本法所称社区矫正决定机关，是指依法判处管制、宣告缓刑、裁定假释、决定暂予监外执行的人民法院和依法批准暂予监外执行的监狱管理机关、公安机关。

本模块核验第17条的四款：
第一款：判处管制 ∨ 宣告缓刑 ∨ 裁定假释 ∨ 决定或者批准暂予监外执行 ∧ 确定社区矫正执行地 → 第17条第一款义务成立；
第二款：有居住地 ∨ （在多个地方居住 ∧ 有经常居住地）→ 执行地可确定为居住地或经常居住地；
第三款：居住地、经常居住地无法确定或者不适宜 ∥ 根据有利于社区矫正对象接受矫正、更好地融入社会的原则 ∧ 确定执行地 → 第17条第三款要求成立（表述为：前件成立时按原则确定执行地义务成立）；
第四款：人民法院 ∨ 监狱管理机关 ∨ 公安机关 → 属于本法所称社区矫正决定机关。
“居住地”“经常居住地”“多个地方居住”“不适宜执行社区矫正”“有利于社区矫正对象接受矫正、更好地融入社会的原则”“人民法院”“监狱管理机关”“公安机关”的认定，不在本模型。

本模块不认定立法缺陷。“居住地”“经常居住地”“不适宜执行社区矫正”“有利于社区矫正对象接受矫正、更好地融入社会的原则”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.ExecutionPlace

open CnLaw CnLaw.Organization

/-! ## 一、第17条第一款：决定时确定执行地义务 -/

@[legal_model] structure ExecutionPlaceDutyFacts where
  /-- 判处管制。 -/
  sentencesPublicSurveillance : FactStatus
  /-- 宣告缓刑。 -/
  pronouncesSuspendedSentence : FactStatus
  /-- 裁定假释。 -/
  ordersParole : FactStatus
  /-- 决定或者批准暂予监外执行。 -/
  decidesOrApprovesTemporaryExecutionOutsidePrison : FactStatus
  /-- 确定社区矫正执行地。 -/
  determinesExecutionPlace : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ExecutionPlaceDuty :
    LegalModel (ExecutionPlaceDutyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 17 "1"
       "社区矫正决定机关判处管制、宣告缓刑、裁定假释、决定或者批准暂予监外执行时应当确定社区矫正执行地。"
     methods := [.literal]
     conclusion := "（判处管制 ∨ 宣告缓刑 ∨ 裁定假释 ∨ 决定或者批准暂予监外执行）∧ 确定社区矫正执行地的，第17条第一款义务成立；否则不成立。"
     scopeNote := "只核第17条第一款四类决定与确定执行地的组合：“社区矫正执行地”的确定规则另见本条第二、三款。"
     externalFacts := ["是否判处管制，是否宣告缓刑，是否裁定假释，是否决定或者批准暂予监外执行，是否确定社区矫正执行地。"] },
   fun f =>
     ((((f.sentencesPublicSurveillance.or f.pronouncesSuspendedSentence).or
        f.ordersParole).or f.decidesOrApprovesTemporaryExecutionOutsidePrison)).and
       f.determinesExecutionPlace⟩

theorem art17_execution_place_duty_iff (f : ExecutionPlaceDutyFacts) :
    art17ExecutionPlaceDuty.expected f = .established ↔
      ((f.sentencesPublicSurveillance = .established ∨
          f.pronouncesSuspendedSentence = .established ∨
          f.ordersParole = .established ∨
          f.decidesOrApprovesTemporaryExecutionOutsidePrison = .established) ∧
        f.determinesExecutionPlace = .established) := by
  unfold art17ExecutionPlaceDuty
  simp only [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]
  grind

theorem art17_execution_place_duty_negated_iff (f : ExecutionPlaceDutyFacts) :
    art17ExecutionPlaceDuty.expected f = .negated ↔
      (((f.sentencesPublicSurveillance = .negated ∧
          f.pronouncesSuspendedSentence = .negated ∧
          f.ordersParole = .negated ∧
          f.decidesOrApprovesTemporaryExecutionOutsidePrison = .negated) ∨
        f.determinesExecutionPlace = .negated)) := by
  unfold art17ExecutionPlaceDuty
  simp only [FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]
  grind

theorem art17_execution_place_duty_edges :
    art17ExecutionPlaceDuty.expected ⟨.established, .negated, .negated, .negated, .established⟩ = .established ∧
    art17ExecutionPlaceDuty.expected ⟨.negated, .negated, .negated, .negated, .established⟩ = .negated ∧
    art17ExecutionPlaceDuty.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art17ExecutionPlaceDuty.expected ⟨.undetermined, .negated, .negated, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 二、第17条第二款：居住地与经常居住地 -/

@[legal_model] structure ExecutionPlaceResidenceFacts where
  /-- 有居住地。 -/
  hasResidence : FactStatus
  /-- 在多个地方居住。 -/
  livesInMultiplePlaces : FactStatus
  /-- 有经常居住地。 -/
  hasHabitualResidence : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ResidenceRules :
    LegalModel (ExecutionPlaceResidenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 17 "2"
       "社区矫正执行地为社区矫正对象的居住地。社区矫正对象在多个地方居住的，可以确定经常居住地为执行地。"
     methods := [.literal]
     conclusion := "有居住地 ∨ （在多个地方居住 ∧ 有经常居住地）的，第17条第二款执行地可确定为居住地或经常居住地；否则不成立。"
     scopeNote := "只核第17条第二款“居住地”与“多个地方居住时的经常居住地”的择一资格：“居住地”“经常居住地”“多个地方居住”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有居住地，是否在多个地方居住，是否有经常居住地。"] },
   fun f =>
     f.hasResidence.or (f.livesInMultiplePlaces.and f.hasHabitualResidence)⟩

theorem art17_residence_rules_iff (f : ExecutionPlaceResidenceFacts) :
    art17ResidenceRules.expected f = .established ↔
      (f.hasResidence = .established ∨
        (f.livesInMultiplePlaces = .established ∧ f.hasHabitualResidence = .established)) := by
  unfold art17ResidenceRules
  simp only [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]

theorem art17_residence_rules_negated_iff (f : ExecutionPlaceResidenceFacts) :
    art17ResidenceRules.expected f = .negated ↔
      (f.hasResidence = .negated ∧
        (f.livesInMultiplePlaces = .negated ∨ f.hasHabitualResidence = .negated)) := by
  unfold art17ResidenceRules
  simp only [FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem art17_residence_rules_edges :
    art17ResidenceRules.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art17ResidenceRules.expected ⟨.negated, .established, .established⟩ = .established ∧
    art17ResidenceRules.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art17ResidenceRules.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art17ResidenceRules.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art17ResidenceRules.expected ⟨.negated, .undetermined, .undetermined⟩ = .undetermined := by
  decide

/-! ## 三、第17条第三款：无法确定或者不适宜时按原则确定执行地 -/

@[legal_model] structure ExecutionPlaceResidualFacts where
  /-- 居住地、经常居住地无法确定或者不适宜执行社区矫正。 -/
  residenceUncertainOrUnsuitable : FactStatus
  /-- 根据有利于社区矫正对象接受矫正、更好地融入社会的原则。 -/
  followsBeneficialPrinciple : FactStatus
  /-- 确定执行地。 -/
  determinesExecutionPlace : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17ResidualDetermination :
    LegalModel (ExecutionPlaceResidualFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 17 "3"
       "社区矫正对象的居住地、经常居住地无法确定或者不适宜执行社区矫正的，社区矫正决定机关应当根据有利于社区矫正对象接受矫正、更好地融入社会的原则，确定执行地。"
     methods := [.literal]
     conclusion := "居住地、经常居住地无法确定或者不适宜 ∧ 根据有利于社区矫正对象接受矫正、更好地融入社会的原则 ∧ 确定执行地的，第17条第三款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第17条第三款“无法确定或者不适宜”条件下依原则确定执行地的要求：“不适宜执行社区矫正”“有利于社区矫正对象接受矫正、更好地融入社会的原则”的认定由外部事实或有权解释核定。"
     externalFacts := ["居住地、经常居住地是否无法确定或者不适宜执行社区矫正，是否根据有利于社区矫正对象接受矫正、更好地融入社会的原则，是否确定执行地。"] },
   fun f =>
     (f.residenceUncertainOrUnsuitable.and f.followsBeneficialPrinciple).and
       f.determinesExecutionPlace⟩

theorem art17_residual_determination_iff (f : ExecutionPlaceResidualFacts) :
    art17ResidualDetermination.expected f = .established ↔
      (f.residenceUncertainOrUnsuitable = .established ∧
        f.followsBeneficialPrinciple = .established ∧
        f.determinesExecutionPlace = .established) := by
  unfold art17ResidualDetermination
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art17_residual_determination_negated_iff (f : ExecutionPlaceResidualFacts) :
    art17ResidualDetermination.expected f = .negated ↔
      (f.residenceUncertainOrUnsuitable = .negated ∨
        f.followsBeneficialPrinciple = .negated ∨
        f.determinesExecutionPlace = .negated) := by
  unfold art17ResidualDetermination
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art17_residual_determination_edges :
    art17ResidualDetermination.expected ⟨.established, .established, .established⟩ = .established ∧
    art17ResidualDetermination.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art17ResidualDetermination.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art17ResidualDetermination.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art17ResidualDetermination.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 四、第17条第四款：社区矫正决定机关的范围 -/

@[legal_model] structure DecisionAuthorityScopeFacts where
  /-- 依法判处管制、宣告缓刑、裁定假释、决定暂予监外执行的人民法院。 -/
  isPeopleCourt : FactStatus
  /-- 依法批准暂予监外执行的监狱管理机关。 -/
  isPrisonAdministrationAuthority : FactStatus
  /-- 依法批准暂予监外执行的公安机关。 -/
  isPublicSecurityAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17DecisionAuthorityScope :
    LegalModel (DecisionAuthorityScopeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 17 "4"
       "本法所称社区矫正决定机关，是指依法判处管制、宣告缓刑、裁定假释、决定暂予监外执行的人民法院和依法批准暂予监外执行的监狱管理机关、公安机关。"
     methods := [.literal]
     conclusion := "人民法院 ∨ 监狱管理机关 ∨ 公安机关的，属于本法所称社区矫正决定机关；三类均不成立的不属于。"
     scopeNote := "只核第17条第四款社区矫正决定机关的三类范围：“人民法院”“监狱管理机关”“公安机关”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于依法判处管制、宣告缓刑、裁定假释、决定暂予监外执行的人民法院，是否属于依法批准暂予监外执行的监狱管理机关，是否属于依法批准暂予监外执行的公安机关。"] },
   fun f =>
     (f.isPeopleCourt.or f.isPrisonAdministrationAuthority).or
       f.isPublicSecurityAuthority⟩

theorem art17_decision_authority_scope_iff (f : DecisionAuthorityScopeFacts) :
    art17DecisionAuthorityScope.expected f = .established ↔
      (f.isPeopleCourt = .established ∨
        f.isPrisonAdministrationAuthority = .established ∨
        f.isPublicSecurityAuthority = .established) := by
  unfold art17DecisionAuthorityScope
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art17_decision_authority_scope_negated_iff (f : DecisionAuthorityScopeFacts) :
    art17DecisionAuthorityScope.expected f = .negated ↔
      (f.isPeopleCourt = .negated ∧
        f.isPrisonAdministrationAuthority = .negated ∧
        f.isPublicSecurityAuthority = .negated) := by
  unfold art17DecisionAuthorityScope
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art17_decision_authority_scope_edges :
    art17DecisionAuthorityScope.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art17DecisionAuthorityScope.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art17DecisionAuthorityScope.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art17DecisionAuthorityScope.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art17DecisionAuthorityScope.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17ExecutionPlaceDuty.reading.source.provision.article.base,
        art17ExecutionPlaceDuty.reading.source.provision.paragraph),
      (art17ResidenceRules.reading.source.provision.article.base,
        art17ResidenceRules.reading.source.provision.paragraph),
      (art17ResidualDetermination.reading.source.provision.article.base,
        art17ResidualDetermination.reading.source.provision.paragraph),
      (art17DecisionAuthorityScope.reading.source.provision.article.base,
        art17DecisionAuthorityScope.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(17, "1"), (17, "2"), (17, "3"), (17, "4")] := rfl

end CnLaw.Semantics.CommunityCorrections.ExecutionPlace
