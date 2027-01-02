import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第三条：各级人民政府对行使权利的保障

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第三条：

公民行使集会、游行、示威的权利，各级人民政府应当依照本法规定，予以保障。

本模块核验第3条：公民行使集会、游行、示威权利 ∧ 各级人民政府依照本法规定予以保障 → 第3条要求成立。
上述保障的具体履行，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards

open CnLaw CnLaw.Organization

@[legal_model] structure RightsSafeguardsFacts where
  /-- 公民行使集会、游行、示威的权利。 -/
  citizensExerciseAssemblyRights : FactStatus
  /-- 各级人民政府依照本法规定予以保障。 -/
  governmentsSafeguardPerThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3RightsSafeguards :
    LegalModel (RightsSafeguardsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 3 "1"
       "公民行使集会、游行、示威的权利，各级人民政府应当依照本法规定，予以保障。"
     methods := [.literal]
     conclusion := "公民行使集会、游行、示威权利 ∧ 各级人民政府依照本法规定予以保障的，第3条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第3条两要件：公民行使权利与政府依法保障的认定由外部事实或有权解释核定。"
     externalFacts := ["公民是否行使集会、游行、示威的权利，各级人民政府是否依照本法规定予以保障。"] },
   fun f =>
     f.citizensExerciseAssemblyRights.and f.governmentsSafeguardPerThisLaw⟩

theorem art3_rights_safeguards_iff (f : RightsSafeguardsFacts) :
    art3RightsSafeguards.expected f = .established ↔
      (f.citizensExerciseAssemblyRights = .established ∧
        f.governmentsSafeguardPerThisLaw = .established) := by
  unfold art3RightsSafeguards
  simp only [FactStatus.and_eq_established_iff]

theorem art3_rights_safeguards_negated_iff (f : RightsSafeguardsFacts) :
    art3RightsSafeguards.expected f = .negated ↔
      (f.citizensExerciseAssemblyRights = .negated ∨
        f.governmentsSafeguardPerThisLaw = .negated) := by
  unfold art3RightsSafeguards
  simp only [FactStatus.and_eq_negated_iff]

theorem art3_rights_safeguards_edges :
    art3RightsSafeguards.expected ⟨.established, .established⟩ = .established ∧
    art3RightsSafeguards.expected ⟨.negated, .established⟩ = .negated ∧
    art3RightsSafeguards.expected ⟨.established, .negated⟩ = .negated ∧
    art3RightsSafeguards.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art3RightsSafeguards.reading.source.provision.article.base,
        art3RightsSafeguards.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(3, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.RightsSafeguards
