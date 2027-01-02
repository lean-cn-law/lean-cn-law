import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第十二条：不予许可的情形

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第十二条：

申请举行的集会、游行、示威，有下列情形之一的，不予许可：

（一）反对宪法所确定的基本原则的；

（二）危害国家统一、主权和领土完整的；

（三）煽动民族分裂的；

（四）有充分根据认定申请举行的集会、游行、示威将直接危害公共安全或者严重破坏社会秩序的。

本模块核验第12条：申请举行的集会、游行、示威 ∧ 属于第(一)至(四)项情形之一 → 不予许可，第12条要求成立。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds

open CnLaw CnLaw.Organization

@[legal_model] structure NonPermissionGroundsFacts where
  /-- 申请举行集会、游行、示威。 -/
  appliedForAssemblyProcessionDemonstration : FactStatus
  /-- 第(一)项：反对宪法所确定的基本原则。 -/
  opposesConstitutionalFundamentalPrinciples : FactStatus
  /-- 第(二)项：危害国家统一、主权和领土完整。 -/
  endangersNationalUnitySovereigntyTerritorialIntegrity : FactStatus
  /-- 第(三)项：煽动民族分裂。 -/
  incitesEthnicSeparation : FactStatus
  /-- 第(四)项：有充分根据认定将直接危害公共安全或者严重破坏社会秩序。 -/
  sufficientBasisDirectDangerOrSeriousDisorder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art12NonPermissionGrounds :
    LegalModel (NonPermissionGroundsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_015", "2009-08-27"⟩ 12 "1"
       "申请举行的集会、游行、示威，有下列情形之一的，不予许可：\n（一）反对宪法所确定的基本原则的；\n（二）危害国家统一、主权和领土完整的；\n（三）煽动民族分裂的；\n（四）有充分根据认定申请举行的集会、游行、示威将直接危害公共安全或者严重破坏社会秩序的。"
     methods := [.literal]
     conclusion := "申请举行集会、游行、示威 ∧ 属于第(一)至(四)项情形之一的，不予许可，第12条要求成立；未申请或者四项情形均不成立的不成立。"
     scopeNote := "只核第12条：申请行为与四项不予许可情形是否成立的认定由外部事实或有权解释核定。"
     externalFacts := ["是否申请举行集会、游行、示威，是否存在反对宪法基本原则、危害国家统一主权领土完整、煽动民族分裂或者有充分根据认定直接危害公共安全或严重破坏社会秩序情形之一。"] },
   fun f =>
     f.appliedForAssemblyProcessionDemonstration.and
       ((((f.opposesConstitutionalFundamentalPrinciples.or
          f.endangersNationalUnitySovereigntyTerritorialIntegrity).or
          f.incitesEthnicSeparation).or
          f.sufficientBasisDirectDangerOrSeriousDisorder))⟩

theorem art12_non_permission_grounds_iff (f : NonPermissionGroundsFacts) :
    art12NonPermissionGrounds.expected f = .established ↔
      (f.appliedForAssemblyProcessionDemonstration = .established ∧
        (f.opposesConstitutionalFundamentalPrinciples = .established ∨
          f.endangersNationalUnitySovereigntyTerritorialIntegrity = .established ∨
          f.incitesEthnicSeparation = .established ∨
          f.sufficientBasisDirectDangerOrSeriousDisorder = .established)) := by
  unfold art12NonPermissionGrounds
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art12_non_permission_grounds_negated_iff (f : NonPermissionGroundsFacts) :
    art12NonPermissionGrounds.expected f = .negated ↔
      (f.appliedForAssemblyProcessionDemonstration = .negated ∨
        (f.opposesConstitutionalFundamentalPrinciples = .negated ∧
          f.endangersNationalUnitySovereigntyTerritorialIntegrity = .negated ∧
          f.incitesEthnicSeparation = .negated ∧
          f.sufficientBasisDirectDangerOrSeriousDisorder = .negated)) := by
  unfold art12NonPermissionGrounds
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art12_non_permission_grounds_edges :
    art12NonPermissionGrounds.expected ⟨.established, .established, .negated, .negated, .negated⟩ = .established ∧
    art12NonPermissionGrounds.expected ⟨.established, .negated, .established, .negated, .negated⟩ = .established ∧
    art12NonPermissionGrounds.expected ⟨.established, .negated, .negated, .established, .negated⟩ = .established ∧
    art12NonPermissionGrounds.expected ⟨.established, .negated, .negated, .negated, .established⟩ = .established ∧
    art12NonPermissionGrounds.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art12NonPermissionGrounds.expected ⟨.negated, .established, .negated, .negated, .negated⟩ = .negated ∧
    art12NonPermissionGrounds.expected ⟨.established, .undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art12NonPermissionGrounds.reading.source.provision.article.base,
        art12NonPermissionGrounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(12, "1")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.NonPermissionGrounds
