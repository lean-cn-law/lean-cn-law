import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第二十八条：鼓励和支持代表性项目的传承、传播

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第二十八条：

国家鼓励和支持开展非物质文化遗产代表性项目的传承、传播。

本模块核验第28条：国家鼓励和支持开展非物质文化遗产代表性项目的传承、传播 → 第28条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.RepresentativeItemsEncouragement

open CnLaw CnLaw.Organization

@[legal_model] structure RepresentativeItemsEncouragementFacts where
  /-- 国家鼓励和支持开展非物质文化遗产代表性项目的传承、传播。 -/
  encouragesAndSupportsInheritanceAndDisseminationOfRepresentativeItems : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28RepresentativeItemsEncouragement :
    LegalModel (RepresentativeItemsEncouragementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 28 "1"
       "国家鼓励和支持开展非物质文化遗产代表性项目的传承、传播。"
     methods := [.literal]
     conclusion := "国家鼓励和支持开展非物质文化遗产代表性项目传承、传播的，第28条要求成立；否则不成立。"
     scopeNote := "只核第28条：国家鼓励支持举措与代表性项目传承传播的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励和支持开展非物质文化遗产代表性项目的传承、传播。"] },
   fun f => f.encouragesAndSupportsInheritanceAndDisseminationOfRepresentativeItems⟩

theorem art28_representative_items_encouragement_iff (f : RepresentativeItemsEncouragementFacts) :
    art28RepresentativeItemsEncouragement.expected f = .established ↔
      f.encouragesAndSupportsInheritanceAndDisseminationOfRepresentativeItems = .established := by
  unfold art28RepresentativeItemsEncouragement
  rfl

theorem art28_representative_items_encouragement_negated_iff (f : RepresentativeItemsEncouragementFacts) :
    art28RepresentativeItemsEncouragement.expected f = .negated ↔
      f.encouragesAndSupportsInheritanceAndDisseminationOfRepresentativeItems = .negated := by
  unfold art28RepresentativeItemsEncouragement
  rfl

theorem art28_representative_items_encouragement_edges :
    art28RepresentativeItemsEncouragement.expected ⟨.established⟩ = .established ∧
    art28RepresentativeItemsEncouragement.expected ⟨.negated⟩ = .negated ∧
    art28RepresentativeItemsEncouragement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28RepresentativeItemsEncouragement.reading.source.provision.article.base,
        art28RepresentativeItemsEncouragement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(28, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.RepresentativeItemsEncouragement
