import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国体育法》第六十三条：中国奥林匹克委员会

现行《中华人民共和国体育法》（`cn_04_025`，2022-06-24 修订，2023-01-01 施行）第六十三条：

中国奥林匹克委员会是以发展体育和推动奥林匹克运动为主要任务的体育组织，代表中国参与国际奥林匹克事务。

本模块核验第63条：中国奥林匹克委员会是以发展体育和推动奥林匹克运动为主要任务的体育组织 ∧ 代表中国参与国际奥林匹克事务 → 第63条要求成立。
组织任务与代表参与的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee

open CnLaw CnLaw.Organization

@[legal_model] structure ChineseOlympicCommitteeFacts where
  /-- 中国奥林匹克委员会是以发展体育和推动奥林匹克运动为主要任务的体育组织。 -/
  isSportsOrganizationForDevelopingSportsAndOlympicMovement : FactStatus
  /-- 代表中国参与国际奥林匹克事务。 -/
  representsChinaInInternationalOlympicAffairs : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art63ChineseOlympicCommittee :
    LegalModel (ChineseOlympicCommitteeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_025", "2022-06-24"⟩ 63 "1"
       "中国奥林匹克委员会是以发展体育和推动奥林匹克运动为主要任务的体育组织，代表中国参与国际奥林匹克事务。"
     methods := [.literal]
     conclusion := "中国奥林匹克委员会是以发展体育和推动奥林匹克运动为主要任务的体育组织 ∧ 代表中国参与国际奥林匹克事务的，第63条要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第63条两要件：组织主要任务与代表中国参与国际奥林匹克事务的认定由外部事实或有权解释核定。"
     externalFacts := ["是否中国奥林匹克委员会是以发展体育和推动奥林匹克运动为主要任务的体育组织，是否代表中国参与国际奥林匹克事务。"] },
   fun f =>
     f.isSportsOrganizationForDevelopingSportsAndOlympicMovement.and
       f.representsChinaInInternationalOlympicAffairs⟩

theorem art63_chinese_olympic_committee_iff (f : ChineseOlympicCommitteeFacts) :
    art63ChineseOlympicCommittee.expected f = .established ↔
      (f.isSportsOrganizationForDevelopingSportsAndOlympicMovement = .established ∧
        f.representsChinaInInternationalOlympicAffairs = .established) := by
  unfold art63ChineseOlympicCommittee
  simp only [FactStatus.and_eq_established_iff]

theorem art63_chinese_olympic_committee_negated_iff (f : ChineseOlympicCommitteeFacts) :
    art63ChineseOlympicCommittee.expected f = .negated ↔
      (f.isSportsOrganizationForDevelopingSportsAndOlympicMovement = .negated ∨
        f.representsChinaInInternationalOlympicAffairs = .negated) := by
  unfold art63ChineseOlympicCommittee
  simp only [FactStatus.and_eq_negated_iff]

theorem art63_chinese_olympic_committee_edges :
    art63ChineseOlympicCommittee.expected ⟨.established, .established⟩ = .established ∧
    art63ChineseOlympicCommittee.expected ⟨.negated, .established⟩ = .negated ∧
    art63ChineseOlympicCommittee.expected ⟨.established, .negated⟩ = .negated ∧
    art63ChineseOlympicCommittee.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art63ChineseOlympicCommittee.reading.source.provision.article.base,
        art63ChineseOlympicCommittee.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(63, "1")] := rfl

end CnLaw.Semantics.Administrative.Sports.ChineseOlympicCommittee
