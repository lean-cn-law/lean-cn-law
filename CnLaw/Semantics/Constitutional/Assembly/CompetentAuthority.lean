import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第六条：主管机关的确定

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第六条：

集会、游行、示威的主管机关，是集会、游行、示威举行地的市、县公安局、城市公安分局；游行、示威路线经过两个以上区、县的，主管机关为所经过区、县的公安机关的共同上一级公安机关。

本模块分句核验第6条：
- 一般情形：在举行地的市、县公安机关或者城市公安分局 → 主管机关为该机关，一般情形要求成立。
- 跨区县情形：游行、示威路线经过两个以上区、县 ∧ 主管机关为所经过区、县的公安机关的共同上一级公安机关 → 跨区县情形要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 6, "1"⟩
  quotation := "集会、游行、示威的主管机关，是集会、游行、示威举行地的市、县公安局、城市公安分局；游行、示威路线经过两个以上区、县的，主管机关为所经过区、县的公安机关的共同上一级公安机关。"

@[legal_model] structure LocalAuthorityFacts where
  /-- 在举行地的市、县公安局或者城市公安分局。 -/
  heldLocalityPublicSecurityOrgan : FactStatus
  /-- 主管机关是举行地的市、县公安局或者城市公安分局。 -/
  localOrganIsCompetentAuthority : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6LocalAuthority :
    LegalModel (LocalAuthorityFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "在举行地所属市、县公安局或者城市公安分局 ∧ 该机关为主管机关的，第6条一般情形要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第6条一般情形两要件：举行地公安机关类别与主管机关认定的具体认定由外部事实或有权解释核定。"
     externalFacts := ["举行地是否在相关市、县公安局或者城市公安分局辖区，主管机关是否为该市、县公安局或者城市公安分局。"] },
   fun f =>
     f.heldLocalityPublicSecurityOrgan.and f.localOrganIsCompetentAuthority⟩

theorem art6_local_authority_iff (f : LocalAuthorityFacts) :
    art6LocalAuthority.expected f = .established ↔
      (f.heldLocalityPublicSecurityOrgan = .established ∧
        f.localOrganIsCompetentAuthority = .established) := by
  unfold art6LocalAuthority
  simp only [FactStatus.and_eq_established_iff]

theorem art6_local_authority_negated_iff (f : LocalAuthorityFacts) :
    art6LocalAuthority.expected f = .negated ↔
      (f.heldLocalityPublicSecurityOrgan = .negated ∨
        f.localOrganIsCompetentAuthority = .negated) := by
  unfold art6LocalAuthority
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_local_authority_edges :
    art6LocalAuthority.expected ⟨.established, .established⟩ = .established ∧
    art6LocalAuthority.expected ⟨.negated, .established⟩ = .negated ∧
    art6LocalAuthority.expected ⟨.established, .negated⟩ = .negated ∧
    art6LocalAuthority.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure SuperiorAuthorityFacts where
  /-- 游行、示威路线经过两个以上区、县。 -/
  routeCrossesTwoOrMoreDistrictsOrCounties : FactStatus
  /-- 主管机关为所经过区、县的公安机关的共同上一级公安机关。 -/
  authorityIsCommonSuperiorPublicSecurityOrgan : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6SuperiorAuthority :
    LegalModel (SuperiorAuthorityFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "游行、示威路线经过两个以上区、县 ∧ 主管机关为所经过区、县的公安机关的共同上一级公安机关的，第6条跨区县情形要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第6条跨区县情形两要件：路线经过两个以上区县与共同上一级公安机关认定的具体认定由外部事实或有权解释核定。"
     externalFacts := ["游行、示威路线是否经过两个以上区、县，主管机关是否为所经过区、县的公安机关的共同上一级公安机关。"] },
   fun f =>
     f.routeCrossesTwoOrMoreDistrictsOrCounties.and
       f.authorityIsCommonSuperiorPublicSecurityOrgan⟩

theorem art6_superior_authority_iff (f : SuperiorAuthorityFacts) :
    art6SuperiorAuthority.expected f = .established ↔
      (f.routeCrossesTwoOrMoreDistrictsOrCounties = .established ∧
        f.authorityIsCommonSuperiorPublicSecurityOrgan = .established) := by
  unfold art6SuperiorAuthority
  simp only [FactStatus.and_eq_established_iff]

theorem art6_superior_authority_negated_iff (f : SuperiorAuthorityFacts) :
    art6SuperiorAuthority.expected f = .negated ↔
      (f.routeCrossesTwoOrMoreDistrictsOrCounties = .negated ∨
        f.authorityIsCommonSuperiorPublicSecurityOrgan = .negated) := by
  unfold art6SuperiorAuthority
  simp only [FactStatus.and_eq_negated_iff]

theorem art6_superior_authority_edges :
    art6SuperiorAuthority.expected ⟨.established, .established⟩ = .established ∧
    art6SuperiorAuthority.expected ⟨.negated, .established⟩ = .negated ∧
    art6SuperiorAuthority.expected ⟨.established, .negated⟩ = .negated ∧
    art6SuperiorAuthority.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art6LocalAuthority.reading.source.provision.article.base,
        art6LocalAuthority.reading.source.provision.paragraph),
     (art6SuperiorAuthority.reading.source.provision.article.base,
        art6SuperiorAuthority.reading.source.provision.paragraph)] =
      [(6, "1"), (6, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.CompetentAuthority
