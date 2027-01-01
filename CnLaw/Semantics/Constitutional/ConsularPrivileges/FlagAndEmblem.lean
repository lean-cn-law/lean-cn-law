import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第三条：领馆及馆长使用派遣国国旗或者国徽

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第三条：

领馆及其馆长有权在领馆馆舍、馆长寓所和馆长执行职务所乘用的交通工具上，使用派遣国国旗或者国徽。

本模块核验第3条：领馆及其馆长在领馆馆舍、馆长寓所和馆长执行职务所乘用的交通工具上有权使用派遣国国旗或者国徽 → 第3条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.FlagAndEmblem

open CnLaw CnLaw.Organization

@[legal_model] structure FlagAndEmblemFacts where
  /-- 领馆及其馆长有权在领馆馆舍、馆长寓所和馆长执行职务所乘用的交通工具上使用派遣国国旗或者国徽。 -/
  entitledToUseSendingStateFlagOrEmblemOnPremisesResidenceAndVehicle : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3FlagAndEmblem :
    LegalModel (FlagAndEmblemFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 3 "1"
       "领馆及其馆长有权在领馆馆舍、馆长寓所和馆长执行职务所乘用的交通工具上，使用派遣国国旗或者国徽。"
     methods := [.literal]
     conclusion := "领馆及其馆长在领馆馆舍、馆长寓所和馆长执行职务所乘用的交通工具上有权使用派遣国国旗或者国徽的，第3条要求成立；否则不成立。"
     scopeNote := "只核第3条：领馆馆舍、馆长寓所、执行职务交通工具及使用国旗国徽权能的认定由外部事实或有权解释核定。"
     externalFacts := ["领馆及其馆长是否有权在领馆馆舍、馆长寓所和馆长执行职务所乘用的交通工具上使用派遣国国旗或者国徽。"] },
   fun f => f.entitledToUseSendingStateFlagOrEmblemOnPremisesResidenceAndVehicle⟩

theorem art3_flag_and_emblem_iff (f : FlagAndEmblemFacts) :
    art3FlagAndEmblem.expected f = .established ↔
      f.entitledToUseSendingStateFlagOrEmblemOnPremisesResidenceAndVehicle = .established := by
  unfold art3FlagAndEmblem
  rfl

theorem art3_flag_and_emblem_negated_iff (f : FlagAndEmblemFacts) :
    art3FlagAndEmblem.expected f = .negated ↔
      f.entitledToUseSendingStateFlagOrEmblemOnPremisesResidenceAndVehicle = .negated := by
  unfold art3FlagAndEmblem
  rfl

theorem art3_flag_and_emblem_edges :
    art3FlagAndEmblem.expected ⟨.established⟩ = .established ∧
    art3FlagAndEmblem.expected ⟨.negated⟩ = .negated ∧
    art3FlagAndEmblem.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3FlagAndEmblem.reading.source.provision.article.base,
        art3FlagAndEmblem.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(3, "1")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.FlagAndEmblem
