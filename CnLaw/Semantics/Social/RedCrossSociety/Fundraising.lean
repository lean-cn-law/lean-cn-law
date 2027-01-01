import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第十九条：依法募捐与慈善法衔接

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第十九条：

红十字会可以依法进行募捐活动。募捐活动应当符合《中华人民共和国慈善法》的有关规定。

本模块分句核验第19条：
- 第一句：红十字会进行募捐活动 ∧ 依法进行 → 第19条依法募捐要求成立。
- 第二句：募捐活动 ∧ 符合《中华人民共和国慈善法》有关规定 → 第19条慈善法衔接要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.Fundraising

open CnLaw CnLaw.Organization

@[legal_source] def articleText : LawSource.SourceText where
  provision := ⟨.registered "cn_06_009", "2017-02-24", 19, "1"⟩
  quotation := "红十字会可以依法进行募捐活动。募捐活动应当符合《中华人民共和国慈善法》的有关规定。"

@[legal_model] structure LawfulFundraisingFacts where
  /-- 红十字会进行募捐活动。 -/
  redCrossConductsFundraising : FactStatus
  /-- 依法进行募捐活动。 -/
  fundraisingConformsToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19LawfulFundraising :
    LegalModel (LawfulFundraisingFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "红十字会进行募捐活动 ∧ 依法进行的，第19条依法募捐要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第19条第一句：红十字会募捐主体资格与依法进行的认定由外部事实或有权解释核定；“可以依法进行”为裁量性规范，由输入事实标明是否进行。"
     externalFacts := ["红十字会是否进行募捐活动，募捐活动是否依法进行。"] },
   fun f =>
     f.redCrossConductsFundraising.and f.fundraisingConformsToLaw⟩

theorem art19_lawful_fundraising_iff (f : LawfulFundraisingFacts) :
    art19LawfulFundraising.expected f = .established ↔
      (f.redCrossConductsFundraising = .established ∧
        f.fundraisingConformsToLaw = .established) := by
  unfold art19LawfulFundraising
  simp only [FactStatus.and_eq_established_iff]

theorem art19_lawful_fundraising_negated_iff (f : LawfulFundraisingFacts) :
    art19LawfulFundraising.expected f = .negated ↔
      (f.redCrossConductsFundraising = .negated ∨
        f.fundraisingConformsToLaw = .negated) := by
  unfold art19LawfulFundraising
  simp only [FactStatus.and_eq_negated_iff]

theorem art19_lawful_fundraising_edges :
    art19LawfulFundraising.expected ⟨.established, .established⟩ = .established ∧
    art19LawfulFundraising.expected ⟨.negated, .established⟩ = .negated ∧
    art19LawfulFundraising.expected ⟨.established, .negated⟩ = .negated ∧
    art19LawfulFundraising.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure CharityLawComplianceFacts where
  /-- 进行募捐活动。 -/
  fundraisingActivityOccurs : FactStatus
  /-- 募捐活动符合《中华人民共和国慈善法》的有关规定。 -/
  compliesWithCharityLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art19CharityLawCompliance :
    LegalModel (CharityLawComplianceFacts → FactStatus) :=
  ⟨{ source := articleText, methods := [.literal]
     conclusion := "进行募捐活动 ∧ 募捐活动符合《中华人民共和国慈善法》有关规定的，第19条慈善法衔接要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第19条第二句：募捐活动及与慈善法规定符合性的认定由外部事实或有权解释核定。"
     externalFacts := ["是否进行募捐活动，募捐活动是否符合《中华人民共和国慈善法》的有关规定。"] },
   fun f =>
     f.fundraisingActivityOccurs.and f.compliesWithCharityLaw⟩

theorem art19_charity_law_compliance_iff (f : CharityLawComplianceFacts) :
    art19CharityLawCompliance.expected f = .established ↔
      (f.fundraisingActivityOccurs = .established ∧
        f.compliesWithCharityLaw = .established) := by
  unfold art19CharityLawCompliance
  simp only [FactStatus.and_eq_established_iff]

theorem art19_charity_law_compliance_negated_iff (f : CharityLawComplianceFacts) :
    art19CharityLawCompliance.expected f = .negated ↔
      (f.fundraisingActivityOccurs = .negated ∨
        f.compliesWithCharityLaw = .negated) := by
  unfold art19CharityLawCompliance
  simp only [FactStatus.and_eq_negated_iff]

theorem art19_charity_law_compliance_edges :
    art19CharityLawCompliance.expected ⟨.established, .established⟩ = .established ∧
    art19CharityLawCompliance.expected ⟨.negated, .established⟩ = .negated ∧
    art19CharityLawCompliance.expected ⟨.established, .negated⟩ = .negated ∧
    art19CharityLawCompliance.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art19LawfulFundraising.reading.source.provision.article.base,
        art19LawfulFundraising.reading.source.provision.paragraph),
     (art19CharityLawCompliance.reading.source.provision.article.base,
        art19CharityLawCompliance.reading.source.provision.paragraph)] =
      [(19, "1"), (19, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.Fundraising
