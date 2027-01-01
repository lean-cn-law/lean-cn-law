import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国进出口商品检验法》第三十三条：禁止性行为、行政罚款与刑事责任

现行《中华人民共和国进出口商品检验法》（`cn_05_008`，2021-04-29 修正并施行）第三十三条：

进口或者出口属于掺杂掺假、以假充真、以次充好的商品或者以不合格进出口商品冒充合格进出口商品的，由商检机构责令停止进口或者出口，没收违法所得，并处货值金额百分之五十以上三倍以下的罚款；构成犯罪的，依法追究刑事责任。

本模块核验第33条：
- 四种禁止性行为之一：掺杂掺假、以假充真、以次充好、以不合格冒充合格（任一项成立即成立）。
- 从事前项行为的：拒不? 由商检机构责令停止进口或者出口、没收违法所得、并处货值金额百分之五十以上三倍以下罚款（精确 Nat 且以整数分计，罚款金额须满足 货值*50 ≤ 罚款*100 且 罚款 ≤ 货值*3）。
- 构成犯罪的：依法追究刑事责任（条件式）。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties

open CnLaw CnLaw.Organization

@[legal_model] structure ProhibitedConductFacts where
  /-- 掺杂掺假。 -/
  adulteration : FactStatus
  /-- 以假充真。 -/
  passingFakeAsGenuine : FactStatus
  /-- 以次充好。 -/
  passingInferiorAsGood : FactStatus
  /-- 以不合格进出口商品冒充合格进出口商品。 -/
  passingNonconformingAsConforming : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33ProhibitedConduct :
    LegalModel (ProhibitedConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 33 "1"
       "进口或者出口属于掺杂掺假、以假充真、以次充好的商品或者以不合格进出口商品冒充合格进出口商品的，由商检机构责令停止进口或者出口，没收违法所得，并处货值金额百分之五十以上三倍以下的罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "进口或出口属于掺杂掺假、以假充真、以次充好、以不合格冒充合格商品之一的，第33条禁止性行为要求成立；四项均不属于的不成立。"
     scopeNote := "只核第33条四种禁止性行为任一：掺杂掺假、以假充真、以次充好、以不合格冒充合格的认定由外部事实或有权解释核定。"
     externalFacts := ["是否进口或者出口属于掺杂掺假的商品", "是否属于以假充真", "是否属于以次充好", "是否属于以不合格进出口商品冒充合格进出口商品"] },
   fun f =>
     ((f.adulteration.or f.passingFakeAsGenuine).or f.passingInferiorAsGood).or
        f.passingNonconformingAsConforming⟩

theorem art33_prohibited_conduct_iff (f : ProhibitedConductFacts) :
    art33ProhibitedConduct.expected f = .established ↔
      (f.adulteration = .established ∨ f.passingFakeAsGenuine = .established ∨
        f.passingInferiorAsGood = .established ∨
        f.passingNonconformingAsConforming = .established) := by
  unfold art33ProhibitedConduct
  simp only [FactStatus.or_eq_established_iff]
  grind

theorem art33_prohibited_conduct_negated_iff (f : ProhibitedConductFacts) :
    art33ProhibitedConduct.expected f = .negated ↔
      (f.adulteration = .negated ∧ f.passingFakeAsGenuine = .negated ∧
        f.passingInferiorAsGood = .negated ∧
        f.passingNonconformingAsConforming = .negated) := by
  unfold art33ProhibitedConduct
  simp only [FactStatus.or_eq_negated_iff]
  grind

theorem art33_prohibited_conduct_edges :
    art33ProhibitedConduct.expected ⟨.established, .negated, .negated, .negated⟩ = .established ∧
    art33ProhibitedConduct.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art33ProhibitedConduct.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art33ProhibitedConduct.expected ⟨.negated, .negated, .negated, .established⟩ = .established ∧
    art33ProhibitedConduct.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art33ProhibitedConduct.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_auxiliary "货值金额与罚款金额均以整数分计；百分之五十以上三倍以下即 货值*50 ≤ 罚款*100 且 罚款 ≤ 货值*3，含本数。"]
def fineWithinRange (goodsValueFen fineAmountFen : Nat) : Bool :=
  decide (goodsValueFen * 50 ≤ fineAmountFen * 100 ∧ fineAmountFen ≤ goodsValueFen * 3)

@[legal_model] structure PenaltyFacts where
  /-- 进口或出口属于第33条禁止性行为的商品。 -/
  committedProhibitedConduct : FactStatus
  /-- 由商检机构责令停止进口或者出口。 -/
  orderedToStopImportOrExport : FactStatus
  /-- 没收违法所得。 -/
  confiscationOfIllegalGains : FactStatus
  /-- 货值金额（整数分）。 -/
  goodsValueFen : Nat
  /-- 罚款金额（整数分）。 -/
  fineAmountFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art33PenaltiesAndFineRange :
    LegalModel (PenaltyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 33 "1"
       "进口或者出口属于掺杂掺假、以假充真、以次充好的商品或者以不合格进出口商品冒充合格进出口商品的，由商检机构责令停止进口或者出口，没收违法所得，并处货值金额百分之五十以上三倍以下的罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "未从事第33条禁止性行为 ∨ 已责令停止进出口 ∧ 没收违法所得 ∧ 罚款金额在货值金额百分之五十以上三倍以下（含本数）的，第33条行政责任要求成立；否则不成立。"
     scopeNote := "只核第33条行政责任三项（责令停止、没收违法所得、罚款幅度）：禁止性行为、责令、没收及货值罚款金额的认定由外部事实或有权解释核定；货值与罚款均以整数分计，罚款幅度按 货值*50 ≤ 罚款*100 且 罚款 ≤ 货值*3 精确判断；未从事禁止性行为时条件式成立。"
     externalFacts := ["是否进口或者出口属于掺杂掺假、以假充真、以次充好或者以不合格冒充合格的商品",
       "是否由商检机构责令停止进口或者出口",
       "是否没收违法所得",
       "货值金额（整数分）",
       "罚款金额（整数分）"] },
   fun f =>
     f.committedProhibitedConduct.not.or
       ((f.orderedToStopImportOrExport.and f.confiscationOfIllegalGains).and
         (FactStatus.ofBool (fineWithinRange f.goodsValueFen f.fineAmountFen)))⟩

theorem art33_penalties_and_fine_range_iff (f : PenaltyFacts) :
    art33PenaltiesAndFineRange.expected f = .established ↔
      (f.committedProhibitedConduct = .negated ∨
        (f.orderedToStopImportOrExport = .established ∧
          f.confiscationOfIllegalGains = .established ∧
          fineWithinRange f.goodsValueFen f.fineAmountFen = true)) := by
  unfold art33PenaltiesAndFineRange
  by_cases h : fineWithinRange f.goodsValueFen f.fineAmountFen <;>
    simp [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
      FactStatus.and_eq_established_iff, FactStatus.ofBool, h, and_assoc]

theorem art33_penalties_and_fine_range_negated_iff (f : PenaltyFacts) :
    art33PenaltiesAndFineRange.expected f = .negated ↔
      (f.committedProhibitedConduct = .established ∧
        (f.orderedToStopImportOrExport = .negated ∨
          f.confiscationOfIllegalGains = .negated ∨
          fineWithinRange f.goodsValueFen f.fineAmountFen = false)) := by
  unfold art33PenaltiesAndFineRange
  by_cases h : fineWithinRange f.goodsValueFen f.fineAmountFen <;>
    simp [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
      FactStatus.and_eq_negated_iff, FactStatus.ofBool, h]

theorem art33_penalties_and_fine_range_edges :
    art33PenaltiesAndFineRange.expected ⟨.negated, .negated, .negated, 100, 0⟩ = .established ∧
    art33PenaltiesAndFineRange.expected ⟨.established, .established, .established, 100, 50⟩ = .established ∧
    art33PenaltiesAndFineRange.expected ⟨.established, .established, .established, 100, 49⟩ = .negated ∧
    art33PenaltiesAndFineRange.expected ⟨.established, .established, .established, 201, 100⟩ = .negated ∧
    art33PenaltiesAndFineRange.expected ⟨.established, .established, .established, 100, 300⟩ = .established ∧
    art33PenaltiesAndFineRange.expected ⟨.established, .established, .established, 100, 301⟩ = .negated ∧
    art33PenaltiesAndFineRange.expected ⟨.established, .negated, .established, 100, 50⟩ = .negated ∧
    art33PenaltiesAndFineRange.expected ⟨.undetermined, .negated, .established, 100, 50⟩ = .undetermined := by
  decide

@[legal_model] structure CriminalLiabilityFacts where
  /-- 构成犯罪。 -/
  conductConstitutesCrime : FactStatus
  /-- 依法追究刑事责任。 -/
  criminalLiabilityPursuedAccordingToLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art33CriminalLiability :
    LegalModel (CriminalLiabilityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_008", "2021-04-29"⟩ 33 "1"
       "进口或者出口属于掺杂掺假、以假充真、以次充好的商品或者以不合格进出口商品冒充合格进出口商品的，由商检机构责令停止进口或者出口，没收违法所得，并处货值金额百分之五十以上三倍以下的罚款；构成犯罪的，依法追究刑事责任。"
     methods := [.literal]
     conclusion := "未构成犯罪 ∨ 构成犯罪时依法追究刑事责任的，第33条刑事责任要求成立；构成犯罪而未追究的不成立。"
     scopeNote := "只核第33条刑事责任条件式：是否构成犯罪及依法追究刑事责任的认定由外部事实或有权解释核定。"
     externalFacts := ["是否构成犯罪", "是否依法追究刑事责任"] },
   fun f =>
     f.conductConstitutesCrime.not.or f.criminalLiabilityPursuedAccordingToLaw⟩

theorem art33_criminal_liability_iff (f : CriminalLiabilityFacts) :
    art33CriminalLiability.expected f = .established ↔
      (f.conductConstitutesCrime = .negated ∨
        f.criminalLiabilityPursuedAccordingToLaw = .established) := by
  unfold art33CriminalLiability
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art33_criminal_liability_negated_iff (f : CriminalLiabilityFacts) :
    art33CriminalLiability.expected f = .negated ↔
      (f.conductConstitutesCrime = .established ∧
        f.criminalLiabilityPursuedAccordingToLaw = .negated) := by
  unfold art33CriminalLiability
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art33_criminal_liability_edges :
    art33CriminalLiability.expected ⟨.negated, .negated⟩ = .established ∧
    art33CriminalLiability.expected ⟨.established, .established⟩ = .established ∧
    art33CriminalLiability.expected ⟨.established, .negated⟩ = .negated ∧
    art33CriminalLiability.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art33ProhibitedConduct.reading.source.provision.article.base,
        art33ProhibitedConduct.reading.source.provision.paragraph),
     (art33PenaltiesAndFineRange.reading.source.provision.article.base,
        art33PenaltiesAndFineRange.reading.source.provision.paragraph),
     (art33CriminalLiability.reading.source.provision.article.base,
        art33CriminalLiability.reading.source.provision.paragraph)] =
      [(33, "1"), (33, "1"), (33, "1")] := rfl

end CnLaw.Semantics.Economic.ImportExportInspection.ProhibitedConductPenalties
