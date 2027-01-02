import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第三条：使馆馆舍和馆长交通工具上使用派遣国国旗或国徽

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第三条：

使馆及其馆长有权在使馆馆舍和使馆馆长交通工具上，使用派遣国的国旗或者国徽。

本模块核验第3条：使馆及其馆长在使馆馆舍和馆长交通工具上使用派遣国国旗或者国徽 → 第3条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse

open CnLaw CnLaw.Organization

@[legal_model] structure FlagAndEmblemUseFacts where
  /-- 使用派遣国的国旗或者国徽。 -/
  usesSendingStateFlagOrNationalEmblem : FactStatus
  /-- 在使馆馆舍和使馆馆长交通工具上。 -/
  onEmbassyPremisesOrHeadOfMissionVehicles : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3FlagAndEmblemUse :
    LegalModel (FlagAndEmblemUseFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 3 "1"
       "使馆及其馆长有权在使馆馆舍和使馆馆长交通工具上，使用派遣国的国旗或者国徽。"
     methods := [.literal]
     conclusion := "使馆及其馆长在使馆馆舍和馆长交通工具上使用派遣国国旗或者国徽的，第3条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第3条两要件：使用国旗国徽与场所车辆的认定由外部事实或有权解释核定。"
     externalFacts := ["使馆及其馆长是否使用派遣国国旗或者国徽，是否在使馆馆舍和使馆馆长交通工具上使用。"] },
   fun f =>
     f.usesSendingStateFlagOrNationalEmblem.and
       f.onEmbassyPremisesOrHeadOfMissionVehicles⟩

theorem art3_flag_and_emblem_use_iff (f : FlagAndEmblemUseFacts) :
    art3FlagAndEmblemUse.expected f = .established ↔
      (f.usesSendingStateFlagOrNationalEmblem = .established ∧
        f.onEmbassyPremisesOrHeadOfMissionVehicles = .established) := by
  unfold art3FlagAndEmblemUse
  simp only [FactStatus.and_eq_established_iff]

theorem art3_flag_and_emblem_use_negated_iff (f : FlagAndEmblemUseFacts) :
    art3FlagAndEmblemUse.expected f = .negated ↔
      (f.usesSendingStateFlagOrNationalEmblem = .negated ∨
        f.onEmbassyPremisesOrHeadOfMissionVehicles = .negated) := by
  unfold art3FlagAndEmblemUse
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_flag_and_emblem_use_edges :
    art3FlagAndEmblemUse.expected ⟨.established, .established⟩ = .established ∧
    art3FlagAndEmblemUse.expected ⟨.negated, .established⟩ = .negated ∧
    art3FlagAndEmblemUse.expected ⟨.established, .negated⟩ = .negated ∧
    art3FlagAndEmblemUse.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3FlagAndEmblemUse.reading.source.provision.article.base,
        art3FlagAndEmblemUse.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(3, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.FlagAndEmblemUse
