import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第二十三条：过境或者逗留期间享有豁免和不受侵犯的人员

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第二十三条：

下列人员在中国过境或者逗留期间享有所必需的豁免和不受侵犯：

（一）途经中国的外国驻第三国的领事官员和与其共同生活的配偶及未成年子女；

（二）持有中国外交签证或者持有与中国互免签证国家外交护照的外国领事官员。

本模块核验第23条：属于第(一)项或第(二)项人员之一的，在中国过境或者逗留期间享有所必需的豁免和不受侵犯。
上述概念的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons

open CnLaw CnLaw.Organization

@[legal_model] structure TransitingPersonsFacts where
  /-- 第(一)项：途经中国的外国驻第三国领事官员及共同生活的配偶和未成年子女。 -/
  transitingThirdStateConsularOfficerAndFamily : FactStatus
  /-- 第(二)项：持有中国外交签证或与中国互免签证国家外交护照的外国领事官员。 -/
  foreignConsularOfficerWithDiplomaticVisaOrExemptPassport : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art23TransitingPersons :
    LegalModel (TransitingPersonsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 23 "1"
       "下列人员在中国过境或者逗留期间享有所必需的豁免和不受侵犯：\n（一）途经中国的外国驻第三国的领事官员和与其共同生活的配偶及未成年子女；\n（二）持有中国外交签证或者持有与中国互免签证国家外交护照的外国领事官员。"
     methods := [.literal]
     conclusion := "属于第(一)项途经中国的外国驻第三国领事官员及家属，或第(二)项持中国外交签证或互免签证国家外交护照的外国领事官员的，第23条要求成立；两项均不属于的不成立。"
     scopeNote := "只核第23条两项人员范围：领事官员身份、途经第三国身份及签证护照的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于途经中国的外国驻第三国领事官员及共同生活的配偶未成年子女，或持有中国外交签证或互免签证国家外交护照的外国领事官员。"] },
   fun f =>
     f.transitingThirdStateConsularOfficerAndFamily.or
       f.foreignConsularOfficerWithDiplomaticVisaOrExemptPassport⟩

theorem art23_transiting_persons_iff (f : TransitingPersonsFacts) :
    art23TransitingPersons.expected f = .established ↔
      (f.transitingThirdStateConsularOfficerAndFamily = .established ∨
        f.foreignConsularOfficerWithDiplomaticVisaOrExemptPassport = .established) := by
  unfold art23TransitingPersons
  simp only [FactStatus.or_eq_established_iff]

theorem art23_transiting_persons_negated_iff (f : TransitingPersonsFacts) :
    art23TransitingPersons.expected f = .negated ↔
      (f.transitingThirdStateConsularOfficerAndFamily = .negated ∧
        f.foreignConsularOfficerWithDiplomaticVisaOrExemptPassport = .negated) := by
  unfold art23TransitingPersons
  simp only [FactStatus.or_eq_negated_iff]

theorem art23_transiting_persons_edges :
    art23TransitingPersons.expected ⟨.established, .negated⟩ = .established ∧
    art23TransitingPersons.expected ⟨.negated, .established⟩ = .established ∧
    art23TransitingPersons.expected ⟨.negated, .negated⟩ = .negated ∧
    art23TransitingPersons.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art23TransitingPersons.reading.source.provision.article.base,
        art23TransitingPersons.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(23, "1")] := rfl

end CnLaw.Semantics.Constitutional.ConsularPrivileges.TransitingPersons
