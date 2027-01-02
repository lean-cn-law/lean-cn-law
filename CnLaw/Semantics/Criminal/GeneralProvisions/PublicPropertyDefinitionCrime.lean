import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第九十一条：公共财产的范围

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第九十一条：

第一款：本法所称公共财产，是指下列财产：

（一）国有财产；

（二）劳动群众集体所有的财产；

（三）用于扶贫和其他公益事业的社会捐助或者专项基金的财产。

第二款：在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中的私人财产，以公共财产论。

本模块按「公共财产范围 → 以公共财产论」核验第91条：
第一款公共财产为“国有财产 ∨ 劳动群众集体所有的财产 ∨ 用于扶贫和其他公益事业的社会捐助或者专项基金的财产”；
第二款“以公共财产论”为“私人财产 ∧ 在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中”。
具体财产归属的认定、涉案财产是否属于公共财产的事实判断，以及第92条私人财产范围不在本模型。

本模块不认定立法缺陷。“国有财产”“劳动群众集体所有的财产”“用于扶贫和其他公益事业的社会捐助或者专项基金”“管理、使用或者运输中”
的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPublicPropertyDefinition

open CnLaw CnLaw.Organization

/-! ## 一、第91条第一款：公共财产的范围 -/

@[legal_model] structure PublicPropertyFacts where
  /-- 国有财产。 -/
  stateOwnedProperty : FactStatus
  /-- 劳动群众集体所有的财产。 -/
  collectiveOwnedProperty : FactStatus
  /-- 用于扶贫和其他公益事业的社会捐助或者专项基金的财产。 -/
  publicWelfareDonationOrFund : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art91PublicProperty :
    LegalModel (PublicPropertyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 91 "1"
       "本法所称公共财产，是指下列财产：（一）国有财产；（二）劳动群众集体所有的财产；（三）用于扶贫和其他公益事业的社会捐助或者专项基金的财产。"
     methods := [.literal]
     conclusion := "国有财产 ∨ 劳动群众集体所有的财产 ∨ 用于扶贫和其他公益事业的社会捐助或者专项基金的财产的，属于第91条第一款公共财产；三者均不成立的，不属于。"
     scopeNote := "只核第91条第一款公共财产的三类范围：“国有财产”“劳动群众集体所有的财产”“用于扶贫和其他公益事业的社会捐助或者专项基金”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于国有财产、劳动群众集体所有的财产或者用于扶贫和其他公益事业的社会捐助或者专项基金的财产。"] },
   fun f =>
     (f.stateOwnedProperty.or f.collectiveOwnedProperty).or
       f.publicWelfareDonationOrFund⟩

theorem art91_public_property_iff (f : PublicPropertyFacts) :
    art91PublicProperty.expected f = .established ↔
      (f.stateOwnedProperty = .established ∨
        f.collectiveOwnedProperty = .established ∨
        f.publicWelfareDonationOrFund = .established) := by
  unfold art91PublicProperty
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art91_public_property_negated_iff (f : PublicPropertyFacts) :
    art91PublicProperty.expected f = .negated ↔
      (f.stateOwnedProperty = .negated ∧
        f.collectiveOwnedProperty = .negated ∧
        f.publicWelfareDonationOrFund = .negated) := by
  unfold art91PublicProperty
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art91_public_property_edges :
    art91PublicProperty.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art91PublicProperty.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art91PublicProperty.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art91PublicProperty.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art91PublicProperty.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined ∧
    art91PublicProperty.expected ⟨.undetermined, .negated, .established⟩ = .established := by
  decide

/-! ## 二、第91条第二款：以公共财产论的私人财产 -/

@[legal_model] structure DeemedPublicPropertyFacts where
  /-- 属于私人财产。 -/
  privateProperty : FactStatus
  /-- 在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中。 -/
  managedByPublicEntity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art91DeemedPublicProperty :
    LegalModel (DeemedPublicPropertyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 91 "2"
       "在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中的私人财产，以公共财产论。"
     methods := [.literal]
     conclusion := "私人财产 ∧ 在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中的，第91条第二款以公共财产论；二要件之一不成立的不成立。"
     scopeNote := "只核第91条第二款以公共财产论的构成要件：“私人财产”“管理、使用或者运输中”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于私人财产，是否在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中。"] },
   fun f => f.privateProperty.and f.managedByPublicEntity⟩

theorem art91_deemed_public_property_iff (f : DeemedPublicPropertyFacts) :
    art91DeemedPublicProperty.expected f = .established ↔
      f.privateProperty = .established ∧ f.managedByPublicEntity = .established := by
  unfold art91DeemedPublicProperty
  simp only [FactStatus.and_eq_established_iff]

theorem art91_deemed_public_property_negated_iff (f : DeemedPublicPropertyFacts) :
    art91DeemedPublicProperty.expected f = .negated ↔
      f.privateProperty = .negated ∨ f.managedByPublicEntity = .negated := by
  unfold art91DeemedPublicProperty
  simp only [FactStatus.and_eq_negated_iff]

theorem art91_deemed_public_property_edges :
    art91DeemedPublicProperty.expected ⟨.established, .established⟩ = .established ∧
    art91DeemedPublicProperty.expected ⟨.negated, .established⟩ = .negated ∧
    art91DeemedPublicProperty.expected ⟨.established, .negated⟩ = .negated ∧
    art91DeemedPublicProperty.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art91PublicProperty.reading.source.provision.article.base,
        art91PublicProperty.reading.source.provision.paragraph),
      (art91DeemedPublicProperty.reading.source.provision.article.base,
        art91DeemedPublicProperty.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(91, "1"), (91, "2")] := rfl

end CnLaw.Semantics.CriminalPublicPropertyDefinition
