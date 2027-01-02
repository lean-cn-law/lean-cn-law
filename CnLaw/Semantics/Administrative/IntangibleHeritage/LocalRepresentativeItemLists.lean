import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第四十三条：地方代表性项目名录建立办法

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第四十三条：

建立地方非物质文化遗产代表性项目名录的办法，由省、自治区、直辖市参照本法有关规定制定。

本模块核验第43条：省、自治区、直辖市制定建立地方代表性项目名录的办法 ∧ 参照本法有关规定 → 第43条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.LocalRepresentativeItemLists

open CnLaw CnLaw.Organization

@[legal_model] structure LocalRepresentativeItemListsFacts where
  /-- 省、自治区、直辖市制定建立地方代表性项目名录的办法。 -/
  provincialLevelFormulatesMeasuresForLocalRepresentativeItemLists : FactStatus
  /-- 参照本法有关规定。 -/
  formulatedWithReferenceToRelevantProvisionsOfThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art43LocalRepresentativeItemLists :
    LegalModel (LocalRepresentativeItemListsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_056", "2011-02-25"⟩ 43 "1"
       "建立地方非物质文化遗产代表性项目名录的办法，由省、自治区、直辖市参照本法有关规定制定。"
     methods := [.literal]
     conclusion := "省、自治区、直辖市制定建立地方代表性项目名录的办法 ∧ 参照本法有关规定的，第43条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第43条两要件：制定主体及参照本法有关规定的认定由外部事实或有权解释核定。"
     externalFacts := ["是否由省、自治区、直辖市制定建立地方非物质文化遗产代表性项目名录的办法，是否参照本法有关规定制定。"] },
   fun f =>
     f.provincialLevelFormulatesMeasuresForLocalRepresentativeItemLists.and
       f.formulatedWithReferenceToRelevantProvisionsOfThisLaw⟩

theorem art43_local_representative_item_lists_iff (f : LocalRepresentativeItemListsFacts) :
    art43LocalRepresentativeItemLists.expected f = .established ↔
      (f.provincialLevelFormulatesMeasuresForLocalRepresentativeItemLists = .established ∧
        f.formulatedWithReferenceToRelevantProvisionsOfThisLaw = .established) := by
  unfold art43LocalRepresentativeItemLists
  simp only [FactStatus.and_eq_established_iff]

theorem art43_local_representative_item_lists_negated_iff (f : LocalRepresentativeItemListsFacts) :
    art43LocalRepresentativeItemLists.expected f = .negated ↔
      (f.provincialLevelFormulatesMeasuresForLocalRepresentativeItemLists = .negated ∨
        f.formulatedWithReferenceToRelevantProvisionsOfThisLaw = .negated) := by
  unfold art43LocalRepresentativeItemLists
  simp only [FactStatus.and_eq_negated_iff]

theorem art43_local_representative_item_lists_edges :
    art43LocalRepresentativeItemLists.expected ⟨.established, .established⟩ = .established ∧
    art43LocalRepresentativeItemLists.expected ⟨.negated, .established⟩ = .negated ∧
    art43LocalRepresentativeItemLists.expected ⟨.established, .negated⟩ = .negated ∧
    art43LocalRepresentativeItemLists.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art43LocalRepresentativeItemLists.reading.source.provision.article.base,
        art43LocalRepresentativeItemLists.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(43, "1")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.LocalRepresentativeItemLists
