import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第二十五条：领事官员不得为私人利益从事职务范围以外职业或商业活动

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第二十五条：

领事官员不得在中国境内为私人利益从事任何职务范围以外的职业或者商业活动。

本模块核验第25条：领事官员不得在中国境内为私人利益从事任何职务范围以外的职业或者商业活动 → 第25条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition

open CnLaw CnLaw.Organization

@[legal_model] structure PrivateOccupationProhibitionFacts where
  /-- 领事官员不得在中国境内为私人利益从事任何职务范围以外的职业或者商业活动。 -/
  consularOfficerNotEngageInPrivateOccupationOrBusinessOutsideFunctions : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art25PrivateOccupationProhibition :
    LegalModel (PrivateOccupationProhibitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 25 "1"
       "领事官员不得在中国境内为私人利益从事任何职务范围以外的职业或者商业活动。"
     methods := [.literal]
     conclusion := "领事官员不得在中国境内为私人利益从事任何职务范围以外职业或商业活动的，第25条要求成立；否则不成立。"
     scopeNote := "只核第25条：领事官员身份、职务范围及私人利益职业商业活动的认定由外部事实或有权解释核定。"
     externalFacts := ["领事官员是否在中国境内为私人利益从事任何职务范围以外的职业或者商业活动。"] },
   fun f => f.consularOfficerNotEngageInPrivateOccupationOrBusinessOutsideFunctions⟩

theorem art25_private_occupation_prohibition_iff (f : PrivateOccupationProhibitionFacts) :
    art25PrivateOccupationProhibition.expected f = .established ↔
      f.consularOfficerNotEngageInPrivateOccupationOrBusinessOutsideFunctions = .established := by
  unfold art25PrivateOccupationProhibition
  rfl

theorem art25_private_occupation_prohibition_negated_iff (f : PrivateOccupationProhibitionFacts) :
    art25PrivateOccupationProhibition.expected f = .negated ↔
      f.consularOfficerNotEngageInPrivateOccupationOrBusinessOutsideFunctions = .negated := by
  unfold art25PrivateOccupationProhibition
  rfl

theorem art25_private_occupation_prohibition_edges :
    art25PrivateOccupationProhibition.expected ⟨.established⟩ = .established ∧
    art25PrivateOccupationProhibition.expected ⟨.negated⟩ = .negated ∧
    art25PrivateOccupationProhibition.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art25PrivateOccupationProhibition.reading.source.provision.article.base,
        art25PrivateOccupationProhibition.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(25, "1")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.PrivateOccupationProhibition
