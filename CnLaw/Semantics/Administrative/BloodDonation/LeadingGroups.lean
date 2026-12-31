import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国献血法》第七条：鼓励国家工作人员、现役军人和高等学校在校学生率先献血

现行《中华人民共和国献血法》（`cn_04_032`，1997-12-29 通过，1998-10-01 施行）第七条：

国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血，为树立社会新风尚作表率。

本模块核验第7条：国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血 ∧ 为树立社会新风尚作表率 → 第7条要求成立。
上述鼓励与表率的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups

open CnLaw CnLaw.Organization

@[legal_model] structure LeadingGroupsFacts where
  /-- 国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血。 -/
  encouragesLeadingGroupsToDonateFirst : FactStatus
  /-- 为树立社会新风尚作表率。 -/
  setsExampleForNewSocialCustom : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art7LeadingGroups :
    LegalModel (LeadingGroupsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_032", "1997-12-29"⟩ 7 "1"
       "国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血，为树立社会新风尚作表率。"
     methods := [.literal]
     conclusion := "国家鼓励国家工作人员、现役军人和高等学校在校学生率先献血 ∧ 为树立社会新风尚作表率的，第7条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第7条两要件：鼓励举措、三类主体及表率作用的认定由外部事实或有权解释核定。"
     externalFacts := ["国家是否鼓励国家工作人员、现役军人和高等学校在校学生率先献血，是否为树立社会新风尚作表率。"] },
   fun f =>
     f.encouragesLeadingGroupsToDonateFirst.and f.setsExampleForNewSocialCustom⟩

theorem art7_leading_groups_iff (f : LeadingGroupsFacts) :
    art7LeadingGroups.expected f = .established ↔
      (f.encouragesLeadingGroupsToDonateFirst = .established ∧
        f.setsExampleForNewSocialCustom = .established) := by
  unfold art7LeadingGroups
  simp only [FactStatus.and_eq_established_iff]

theorem art7_leading_groups_negated_iff (f : LeadingGroupsFacts) :
    art7LeadingGroups.expected f = .negated ↔
      (f.encouragesLeadingGroupsToDonateFirst = .negated ∨
        f.setsExampleForNewSocialCustom = .negated) := by
  unfold art7LeadingGroups
  simp only [FactStatus.and_eq_negated_iff]

theorem art7_leading_groups_edges :
    art7LeadingGroups.expected ⟨.established, .established⟩ = .established ∧
    art7LeadingGroups.expected ⟨.negated, .established⟩ = .negated ∧
    art7LeadingGroups.expected ⟨.established, .negated⟩ = .negated ∧
    art7LeadingGroups.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art7LeadingGroups.reading.source.provision.article.base,
        art7LeadingGroups.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(7, "1")] := rfl

end CnLaw.Semantics.Administrative.BloodDonation.LeadingGroups
