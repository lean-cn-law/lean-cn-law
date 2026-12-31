import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国社区矫正法》第三十二条：限制人身自由情形的通知义务

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第三十二条：

社区矫正对象有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形的，有关机关应当及时通知社区矫正机构。

本模块核验第32条：社区矫正对象有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形 ∧ 有关机关及时通知社区矫正机构 → 第32条要求成立。
“被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形”“有关机关”“及时”的认定，不在本模型。

本模块不认定立法缺陷。上述概念及“及时”的时间认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.LibertyRestrictionNotice

open CnLaw CnLaw.Organization

@[legal_model] structure LibertyRestrictionNoticeFacts where
  /-- 社区矫正对象有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形。 -/
  subjectHasLibertyRestriction : FactStatus
  /-- 有关机关及时通知社区矫正机构。 -/
  relevantAuthoritiesTimelyNotify : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art32LibertyRestrictionNotice :
    LegalModel (LibertyRestrictionNoticeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 32 "1"
       "社区矫正对象有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形的，有关机关应当及时通知社区矫正机构。"
     methods := [.literal]
     conclusion := "社区矫正对象有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形 ∧ 有关机关及时通知社区矫正机构的，第32条要求成立；二要件之一不成立的不成立。"
     scopeNote := "只核第32条限制人身自由情形通知义务的二要件：“拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形”“有关机关”“及时”的认定由外部事实或有权解释核定。"
     externalFacts := ["社区矫正对象是否有被依法决定拘留、强制隔离戒毒、采取刑事强制措施等限制人身自由情形，有关机关是否及时通知社区矫正机构。"] },
   fun f =>
     f.subjectHasLibertyRestriction.and f.relevantAuthoritiesTimelyNotify⟩

theorem art32_liberty_restriction_notice_iff (f : LibertyRestrictionNoticeFacts) :
    art32LibertyRestrictionNotice.expected f = .established ↔
      (f.subjectHasLibertyRestriction = .established ∧
        f.relevantAuthoritiesTimelyNotify = .established) := by
  unfold art32LibertyRestrictionNotice
  simp only [FactStatus.and_eq_established_iff]

theorem art32_liberty_restriction_notice_negated_iff (f : LibertyRestrictionNoticeFacts) :
    art32LibertyRestrictionNotice.expected f = .negated ↔
      (f.subjectHasLibertyRestriction = .negated ∨
        f.relevantAuthoritiesTimelyNotify = .negated) := by
  unfold art32LibertyRestrictionNotice
  simp only [FactStatus.and_eq_negated_iff]

theorem art32_liberty_restriction_notice_edges :
    art32LibertyRestrictionNotice.expected ⟨.established, .established⟩ = .established ∧
    art32LibertyRestrictionNotice.expected ⟨.negated, .established⟩ = .negated ∧
    art32LibertyRestrictionNotice.expected ⟨.established, .negated⟩ = .negated ∧
    art32LibertyRestrictionNotice.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art32LibertyRestrictionNotice.reading.source.provision.article.base,
        art32LibertyRestrictionNotice.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(32, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.LibertyRestrictionNotice
