import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国红十字会法》第十七条：红十字会财产的主要来源

现行《中华人民共和国红十字会法》（`cn_06_009`，2017-02-24 修订，2017-05-08 施行）第十七条：

红十字会财产的主要来源：

（一）红十字会会员缴纳的会费；

（二）境内外组织和个人捐赠的款物；

（三）动产和不动产的收入；

（四）人民政府的拨款；

（五）其他合法收入。

本模块核验第17条：属于第(一)至(五)项来源之一 → 红十字会财产主要来源要求成立。
上述来源的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.RedCrossSociety.PropertySources

open CnLaw CnLaw.Organization

@[legal_model] structure PropertySourcesFacts where
  /-- 第(一)项：红十字会会员缴纳的会费。 -/
  membersDues : FactStatus
  /-- 第(二)项：境内外组织和个人捐赠的款物。 -/
  domesticAndForeignDonations : FactStatus
  /-- 第(三)项：动产和不动产的收入。 -/
  propertyIncome : FactStatus
  /-- 第(四)项：人民政府的拨款。 -/
  governmentAppropriations : FactStatus
  /-- 第(五)项：其他合法收入。 -/
  otherLawfulIncome : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17PropertySources :
    LegalModel (PropertySourcesFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_009", "2017-02-24"⟩ 17 "1"
       "红十字会财产的主要来源：\n（一）红十字会会员缴纳的会费；\n（二）境内外组织和个人捐赠的款物；\n（三）动产和不动产的收入；\n（四）人民政府的拨款；\n（五）其他合法收入。"
     methods := [.literal]
     conclusion := "属于第(一)至(五)项所列来源之一的，红十字会财产主要来源要求成立；五项均不属于的不成立。"
     scopeNote := "只核第17条列举来源：各项收入性质的认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于会员会费、境内外捐赠款物、动产和不动产收入、政府拨款或者其他合法收入之一。"] },
   fun f =>
     ((((f.membersDues.or f.domesticAndForeignDonations).or
        f.propertyIncome).or f.governmentAppropriations).or
        f.otherLawfulIncome)⟩

theorem art17_property_sources_iff (f : PropertySourcesFacts) :
    art17PropertySources.expected f = .established ↔
      (f.membersDues = .established ∨
        f.domesticAndForeignDonations = .established ∨
        f.propertyIncome = .established ∨
        f.governmentAppropriations = .established ∨
        f.otherLawfulIncome = .established) := by
  unfold art17PropertySources
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art17_property_sources_negated_iff (f : PropertySourcesFacts) :
    art17PropertySources.expected f = .negated ↔
      (f.membersDues = .negated ∧
        f.domesticAndForeignDonations = .negated ∧
        f.propertyIncome = .negated ∧
        f.governmentAppropriations = .negated ∧
        f.otherLawfulIncome = .negated) := by
  unfold art17PropertySources
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art17_property_sources_edges :
    art17PropertySources.expected ⟨.established, .negated, .negated, .negated, .negated⟩ = .established ∧
    art17PropertySources.expected ⟨.negated, .established, .negated, .negated, .negated⟩ = .established ∧
    art17PropertySources.expected ⟨.negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art17PropertySources.expected ⟨.negated, .negated, .negated, .established, .negated⟩ = .established ∧
    art17PropertySources.expected ⟨.negated, .negated, .negated, .negated, .established⟩ = .established ∧
    art17PropertySources.expected ⟨.negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art17PropertySources.expected ⟨.undetermined, .negated, .negated, .negated, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art17PropertySources.reading.source.provision.article.base,
        art17PropertySources.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(17, "1")] := rfl

end CnLaw.Semantics.Social.RedCrossSociety.PropertySources
