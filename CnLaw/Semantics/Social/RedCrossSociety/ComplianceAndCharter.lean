import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第四条：守法遵章与国际原则、章程制定与合法性

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第四条：

中国红十字会应当遵守宪法和法律，遵循国际红十字和红新月运动确立的基本原则，依照中国批准或者加入的日内瓦公约及其附加议定书和中国红十字会章程，独立自主地开展工作。

中国红十字会全国会员代表大会依法制定或者修改中国红十字会章程，章程不得与宪法和法律相抵触。

本模块分款核验第4条：
- 第1款：遵守宪法和法律 ∧ 遵循国际红十字和红新月运动确立的基本原则 ∧ 依照日内瓦公约及其附加议定书和中国红十字会章程 ∧ 独立自主开展工作 → 第1款要求成立。
- 第2款：全国会员代表大会依法制定或者修改章程 ∧ 章程不与宪法和法律相抵触 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 4, "1"⟩
  quotation := "中国红十字会应当遵守宪法和法律，遵循国际红十字和红新月运动确立的基本原则，依照中国批准或者加入的日内瓦公约及其附加议定书和中国红十字会章程，独立自主地开展工作。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 4, "2"⟩
  quotation := "中国红十字会全国会员代表大会依法制定或者修改中国红十字会章程，章程不得与宪法和法律相抵触。"

@[legal_model] structure ComplianceAndPrinciplesFacts where
  /-- 遵守宪法和法律。 -/
  compliesWithConstitutionAndLaw : FactStatus
  /-- 遵循国际红十字和红新月运动确立的基本原则。 -/
  followsInternationalRedCrossPrinciples : FactStatus
  /-- 依照中国批准或者加入的日内瓦公约及其附加议定书和中国红十字会章程。 -/
  actsPerGenevaConventionsAndCharter : FactStatus
  /-- 独立自主地开展工作。 -/
  worksIndependently : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4ComplianceAndPrinciples :
    LegalModel (ComplianceAndPrinciplesFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "遵守宪法法律 ∧ 遵循国际红十字和红新月运动基本原则 ∧ 依照日内瓦公约及其附加议定书和中国红十字会章程 ∧ 独立自主开展工作的，第4条第1款要求成立；四要件之一不成立的不成立。"
     scopeNote := "只核第4条第1款四要件：守法、遵循原则、依照公约与章程及独立自主的认定由外部事实或有权解释核定。"
     externalFacts := ["是否遵守宪法和法律，是否遵循国际红十字和红新月运动确立的基本原则，是否依照中国批准或者加入的日内瓦公约及其附加议定书和中国红十字会章程，是否独立自主地开展工作。"] },
   fun f =>
     ((f.compliesWithConstitutionAndLaw.and f.followsInternationalRedCrossPrinciples).and
        f.actsPerGenevaConventionsAndCharter).and
        f.worksIndependently⟩

theorem art4_compliance_and_principles_iff (f : ComplianceAndPrinciplesFacts) :
    art4ComplianceAndPrinciples.expected f = .established ↔
      (f.compliesWithConstitutionAndLaw = .established ∧
        f.followsInternationalRedCrossPrinciples = .established ∧
        f.actsPerGenevaConventionsAndCharter = .established ∧
        f.worksIndependently = .established) := by
  unfold art4ComplianceAndPrinciples
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art4_compliance_and_principles_negated_iff (f : ComplianceAndPrinciplesFacts) :
    art4ComplianceAndPrinciples.expected f = .negated ↔
      (f.compliesWithConstitutionAndLaw = .negated ∨
        f.followsInternationalRedCrossPrinciples = .negated ∨
        f.actsPerGenevaConventionsAndCharter = .negated ∨
        f.worksIndependently = .negated) := by
  unfold art4ComplianceAndPrinciples
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art4_compliance_and_principles_edges :
    art4ComplianceAndPrinciples.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art4ComplianceAndPrinciples.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art4ComplianceAndPrinciples.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art4ComplianceAndPrinciples.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art4ComplianceAndPrinciples.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art4ComplianceAndPrinciples.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CharterFormulationFacts where
  /-- 全国会员代表大会依法制定或者修改中国红十字会章程。 -/
  nationalCongressFormulatesOrAmendsCharterPerLaw : FactStatus
  /-- 章程与宪法和法律相抵触。 -/
  charterConflictsWithConstitutionOrLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4CharterFormulation :
    LegalModel (CharterFormulationFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "全国会员代表大会依法制定或者修改章程 ∧ 章程不与宪法和法律相抵触的，第4条第2款要求成立；否则不成立。"
     scopeNote := "只核第4条第2款两要件：代表大会制定修改章程及章程是否与宪法法律相抵触的认定由外部事实或有权解释核定。"
     externalFacts := ["全国会员代表大会是否依法制定或者修改中国红十字会章程，章程是否与宪法和法律相抵触。"] },
   fun f =>
     f.nationalCongressFormulatesOrAmendsCharterPerLaw.and
       f.charterConflictsWithConstitutionOrLaw.not⟩

theorem art4_charter_formulation_iff (f : CharterFormulationFacts) :
    art4CharterFormulation.expected f = .established ↔
      (f.nationalCongressFormulatesOrAmendsCharterPerLaw = .established ∧
        f.charterConflictsWithConstitutionOrLaw = .negated) := by
  unfold art4CharterFormulation
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art4_charter_formulation_negated_iff (f : CharterFormulationFacts) :
    art4CharterFormulation.expected f = .negated ↔
      (f.nationalCongressFormulatesOrAmendsCharterPerLaw = .negated ∨
        f.charterConflictsWithConstitutionOrLaw = .established) := by
  unfold art4CharterFormulation
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art4_charter_formulation_edges :
    art4CharterFormulation.expected ⟨.established, .negated⟩ = .established ∧
    art4CharterFormulation.expected ⟨.established, .established⟩ = .negated ∧
    art4CharterFormulation.expected ⟨.negated, .negated⟩ = .negated ∧
    art4CharterFormulation.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art4ComplianceAndPrinciples.reading.source.provision.article.base,
        art4ComplianceAndPrinciples.reading.source.provision.paragraph),
     (art4CharterFormulation.reading.source.provision.article.base,
        art4CharterFormulation.reading.source.provision.paragraph)] =
      [(4, "1"), (4, "2")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.ComplianceAndCharter
