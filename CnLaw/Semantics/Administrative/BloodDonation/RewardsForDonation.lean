import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第十七条：对献血成绩显著单位与个人的奖励

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第十七条：

各级人民政府和红十字会对积极参加献血和在献血工作中做出显著成绩的单位和个人，给予奖励。

本模块核验第17条：属于积极参加献血或者在献血工作中做出显著成绩的单位和个人 ∧ 各级人民政府和红十字会给予奖励 → 第17条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation

open CnLaw CnLaw.Organization

@[legal_model] structure RewardsForDonationFacts where
  /-- 积极参加献血或者在献血工作中做出显著成绩的单位和个人。 -/
  eligibleUnitsAndIndividuals : FactStatus
  /-- 各级人民政府和红十字会给予奖励。 -/
  governmentsAndRedCrossGiveRewards : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17RewardsForDonation :
    LegalModel (RewardsForDonationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 17 "1"
       "各级人民政府和红十字会对积极参加献血和在献血工作中做出显著成绩的单位和个人，给予奖励。"
     methods := [.literal]
     conclusion := "积极参加献血或者在献血工作中做出显著成绩的单位和个人 ∧ 各级人民政府和红十字会给予奖励的，第17条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第17条两要件：奖励对象资格与奖励主体的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于积极参加献血或者在献血工作中做出显著成绩的单位和个人，各级人民政府和红十字会是否给予奖励。"] },
   fun f =>
     f.eligibleUnitsAndIndividuals.and f.governmentsAndRedCrossGiveRewards⟩

theorem art17_rewards_for_donation_iff (f : RewardsForDonationFacts) :
    art17RewardsForDonation.expected f = .established ↔
      (f.eligibleUnitsAndIndividuals = .established ∧
        f.governmentsAndRedCrossGiveRewards = .established) := by
  unfold art17RewardsForDonation
  simp only [FactStatus.and_eq_established_iff]

theorem art17_rewards_for_donation_negated_iff (f : RewardsForDonationFacts) :
    art17RewardsForDonation.expected f = .negated ↔
      (f.eligibleUnitsAndIndividuals = .negated ∨
        f.governmentsAndRedCrossGiveRewards = .negated) := by
  unfold art17RewardsForDonation
  simp only [FactStatus.and_eq_negated_iff]

theorem art17_rewards_for_donation_edges :
    art17RewardsForDonation.expected ⟨.established, .established⟩ = .established ∧
    art17RewardsForDonation.expected ⟨.negated, .established⟩ = .negated ∧
    art17RewardsForDonation.expected ⟨.established, .negated⟩ = .negated ∧
    art17RewardsForDonation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17RewardsForDonation.reading.source.provision.article.base,
        art17RewardsForDonation.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(17, "1")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.RewardsForDonation
