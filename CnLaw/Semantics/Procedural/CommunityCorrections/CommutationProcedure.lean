import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十三条：减刑建议、法院裁定期限与送达抄送

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十三条：

社区矫正对象符合刑法规定的减刑条件的，社区矫正机构应当向社区矫正执行地的中级以上人民法院提出减刑建议，并将减刑建议书抄送同级人民检察院。

人民法院应当在收到社区矫正机构的减刑建议书后三十日内作出裁定，并将裁定书送达社区矫正机构，同时抄送人民检察院、公安机关。

本模块核验第33条的三组要件：
减刑建议：符合刑法规定的减刑条件 ∧ 向社区矫正执行地的中级以上人民法院提出减刑建议 ∧ 将减刑建议书抄送同级人民检察院 → 第33条第一款要求成立；
裁定期限：收到社区矫正机构的减刑建议书后三十日内（含本数，见第99条）作出裁定 → 第33条第二款期限要求；
送达抄送：作出裁定 ∧ 将裁定书送达社区矫正机构 ∧ 同时抄送人民检察院、公安机关 → 第33条第二款送达抄送要求成立。
“符合刑法规定的减刑条件”“社区矫正执行地的中级以上人民法院”“同级人民检察院”“收到……后”“三十日内”的认定，不在本模型。

本模块不认定立法缺陷。“符合刑法规定的减刑条件”“社区矫正执行地的中级以上人民法院”“同级人民检察院”“收到……后”的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.CommutationProcedure

open CnLaw CnLaw.Organization

/-! ## 一、第33条第一款：提出减刑建议并抄送检察院 -/

@[legal_model] structure CommutationProposalFacts where
  /-- 符合刑法规定的减刑条件。 -/
  meetsCommutationConditionsInCriminalLaw : FactStatus
  /-- 向社区矫正执行地的中级以上人民法院提出减刑建议。 -/
  proposesToIntermediateOrHigherCourtAtExecutionPlace : FactStatus
  /-- 将减刑建议书抄送同级人民检察院。 -/
  copiesProposalToSameLevelProcuratorate : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33CommutationProposal :
    LegalModel (CommutationProposalFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 33 "1"
       "社区矫正对象符合刑法规定的减刑条件的，社区矫正机构应当向社区矫正执行地的中级以上人民法院提出减刑建议，并将减刑建议书抄送同级人民检察院。"
     methods := [.literal]
     conclusion := "符合刑法规定的减刑条件 ∧ 向社区矫正执行地的中级以上人民法院提出减刑建议 ∧ 将减刑建议书抄送同级人民检察院的，第33条第一款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第33条第一款减刑建议的三要件：“符合刑法规定的减刑条件”“社区矫正执行地的中级以上人民法院”“同级人民检察院”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否符合刑法规定的减刑条件，是否向社区矫正执行地的中级以上人民法院提出减刑建议，是否将减刑建议书抄送同级人民检察院。"] },
   fun f =>
     (f.meetsCommutationConditionsInCriminalLaw.and
        f.proposesToIntermediateOrHigherCourtAtExecutionPlace).and
       f.copiesProposalToSameLevelProcuratorate⟩

theorem art33_commutation_proposal_iff (f : CommutationProposalFacts) :
    art33CommutationProposal.expected f = .established ↔
      (f.meetsCommutationConditionsInCriminalLaw = .established ∧
        f.proposesToIntermediateOrHigherCourtAtExecutionPlace = .established ∧
        f.copiesProposalToSameLevelProcuratorate = .established) := by
  unfold art33CommutationProposal
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art33_commutation_proposal_negated_iff (f : CommutationProposalFacts) :
    art33CommutationProposal.expected f = .negated ↔
      (f.meetsCommutationConditionsInCriminalLaw = .negated ∨
        f.proposesToIntermediateOrHigherCourtAtExecutionPlace = .negated ∨
        f.copiesProposalToSameLevelProcuratorate = .negated) := by
  unfold art33CommutationProposal
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art33_commutation_proposal_edges :
    art33CommutationProposal.expected ⟨.established, .established, .established⟩ = .established ∧
    art33CommutationProposal.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art33CommutationProposal.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art33CommutationProposal.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art33CommutationProposal.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

/-! ## 二、第33条第二款：收到减刑建议书后三十日内作出裁定 -/

@[legal_model] structure RuleDeadlineFacts where
  /-- 收到减刑建议书后经过的日数。 -/
  daysSinceReceipt : Nat
  deriving DecidableEq, Repr

@[legal_model] def art33RuleDeadline :
    LegalModel (RuleDeadlineFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 33 "2"
       "人民法院应当在收到社区矫正机构的减刑建议书后三十日内作出裁定"
     supporting := [
       ⟨.inEdition ⟨"cn_04_072", "2020-07-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以内”包括本数，故三十日内以30日为界且包括30日。"⟩]
     methods := [.literal, .systematic]
     conclusion := "人民法院收到减刑建议书后经过日数不超过 30 日（含 30 日）的，第33条第二款期限要求成立；超过 30 日的不成立。"
     scopeNote := "只核第33条第二款“收到……后三十日内作出裁定”的期限（第99条以内包括本数）；“收到”的起点与不可抗力等外部事项由外部事实或有权解释核定。"
     assumptions := ["日数按外部核定的经过日计算。"]
     externalFacts := ["人民法院收到减刑建议书后经过的日数。"] },
   fun f => FactStatus.ofBool (decide (f.daysSinceReceipt ≤ 30))⟩

theorem art33_rule_deadline_iff (f : RuleDeadlineFacts) :
    art33RuleDeadline.expected f = .established ↔
      f.daysSinceReceipt ≤ 30 := by
  unfold art33RuleDeadline
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art33_rule_deadline_negated_iff (f : RuleDeadlineFacts) :
    art33RuleDeadline.expected f = .negated ↔
      30 < f.daysSinceReceipt := by
  unfold art33RuleDeadline
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art33_rule_deadline_edges :
    art33RuleDeadline.expected ⟨29⟩ = .established ∧
    art33RuleDeadline.expected ⟨30⟩ = .established ∧
    art33RuleDeadline.expected ⟨31⟩ = .negated := by
  decide

/-! ## 三、第33条第二款：裁定书送达社区矫正机构并抄送检察院、公安机关 -/

@[legal_model] structure RulingServiceFacts where
  /-- 作出裁定。 -/
  makesRuling : FactStatus
  /-- 将裁定书送达社区矫正机构。 -/
  servesRulingToInstitution : FactStatus
  /-- 同时抄送人民检察院、公安机关。 -/
  copiesRulingToProcuratorateAndPublicSecurity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33RulingService :
    LegalModel (RulingServiceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 33 "2"
       "并将裁定书送达社区矫正机构，同时抄送人民检察院、公安机关。"
     methods := [.literal]
     conclusion := "作出裁定 ∧ 将裁定书送达社区矫正机构 ∧ 同时抄送人民检察院、公安机关的，第33条第二款送达抄送要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第33条第二款“将裁定书送达社区矫正机构，同时抄送人民检察院、公安机关”的三要件：“送达”“同时抄送”的形式与期限由外部事实或有权解释核定。"
     externalFacts := ["是否作出裁定，是否将裁定书送达社区矫正机构，是否同时抄送人民检察院、公安机关。"] },
   fun f =>
     (f.makesRuling.and f.servesRulingToInstitution).and
       f.copiesRulingToProcuratorateAndPublicSecurity⟩

theorem art33_ruling_service_iff (f : RulingServiceFacts) :
    art33RulingService.expected f = .established ↔
      (f.makesRuling = .established ∧
        f.servesRulingToInstitution = .established ∧
        f.copiesRulingToProcuratorateAndPublicSecurity = .established) := by
  unfold art33RulingService
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art33_ruling_service_negated_iff (f : RulingServiceFacts) :
    art33RulingService.expected f = .negated ↔
      (f.makesRuling = .negated ∨
        f.servesRulingToInstitution = .negated ∨
        f.copiesRulingToProcuratorateAndPublicSecurity = .negated) := by
  unfold art33RulingService
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art33_ruling_service_edges :
    art33RulingService.expected ⟨.established, .established, .established⟩ = .established ∧
    art33RulingService.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art33RulingService.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art33RulingService.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art33RulingService.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art33CommutationProposal.reading.source.provision.article.base,
        art33CommutationProposal.reading.source.provision.paragraph),
      (art33RuleDeadline.reading.source.provision.article.base,
        art33RuleDeadline.reading.source.provision.paragraph),
      (art33RulingService.reading.source.provision.article.base,
        art33RulingService.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(33, "1"), (33, "2"), (33, "2")] := rfl

example : art33RuleDeadline.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CommunityCorrections.CommutationProcedure
