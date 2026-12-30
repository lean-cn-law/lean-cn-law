import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百零二条：背叛国家罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第一章第一百零二条：

第一款：勾结外国，危害中华人民共和国的主权、领土完整和安全的，处无期徒刑或者十年以上有期徒刑。

第二款：与境外机构、组织、个人相勾结，犯前款罪的，依照前款的规定处罚。

本模块按「构成要件 → 有期徒刑幅度」核验第102条：
第一款构成要件为“勾结外国 ∧ 危害中华人民共和国的主权、领土完整和安全”，法定刑为无期徒刑或者十年以上有期徒刑（本模型只核十年以上有期徒刑 120 至 180 个月，依第45条上限十五年）；
第二款构成要件为“与境外机构、组织、个人相勾结 ∧ 犯前款罪”，依前款处罚。无期徒刑不在本模型。

本模块不认定立法缺陷。“勾结外国”“与境外机构、组织、个人相勾结”“危害主权、领土完整和安全”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalTreasonColludingForeignState

open CnLaw CnLaw.Organization

/-! ## 一、第102条第一款：背叛国家罪的构成要件 -/

@[legal_model] structure TreasonColludingForeignStateFacts where
  /-- 勾结外国。 -/
  colludesWithForeignState : FactStatus
  /-- 危害中华人民共和国的主权、领土完整和安全。 -/
  endangersSovereigntyTerritorialIntegrityOrSecurity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art102Elements :
    LegalModel (TreasonColludingForeignStateFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 102 "1"
       "勾结外国，危害中华人民共和国的主权、领土完整和安全的，处无期徒刑或者十年以上有期徒刑。"
     methods := [.literal]
     conclusion := "勾结外国 ∧ 危害中华人民共和国的主权、领土完整和安全的，第102条第一款背叛国家罪的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第102条第一款的构成要件：“勾结外国”“危害主权、领土完整和安全”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否勾结外国，是否危害中华人民共和国的主权、领土完整和安全。"] },
   fun f =>
     f.colludesWithForeignState.and
       f.endangersSovereigntyTerritorialIntegrityOrSecurity⟩

theorem art102_elements_iff (f : TreasonColludingForeignStateFacts) :
    art102Elements.expected f = .established ↔
      f.colludesWithForeignState = .established ∧
        f.endangersSovereigntyTerritorialIntegrityOrSecurity = .established := by
  unfold art102Elements
  simp only [FactStatus.and_eq_established_iff]

theorem art102_elements_negated_iff (f : TreasonColludingForeignStateFacts) :
    art102Elements.expected f = .negated ↔
      f.colludesWithForeignState = .negated ∨
        f.endangersSovereigntyTerritorialIntegrityOrSecurity = .negated := by
  unfold art102Elements
  simp only [FactStatus.and_eq_negated_iff]

theorem art102_elements_edges :
    art102Elements.expected ⟨.established, .established⟩ = .established ∧
    art102Elements.expected ⟨.negated, .established⟩ = .negated ∧
    art102Elements.expected ⟨.established, .negated⟩ = .negated ∧
    art102Elements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第102条第一款有期徒刑幅度：十年以上有期徒刑 = 120–180 个月（第45条、第99条） -/

@[legal_model] structure TreasonFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art102FixedTermBounds :
    LegalModel (TreasonFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 102 "1"
       "处无期徒刑或者十年以上有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，本条“十年以上有期徒刑”的上限为十五年（180个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上”包括本数，故十年以上有期徒刑的下界为120个月且包括120个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第102条“十年以上有期徒刑”的宣告刑月数须在 120 至 180 个月之间（含本数，上限依第45条十五年）；无期徒刑不在本模型。"
     scopeNote := "只核第102条有期徒刑的闭区间（第45条上限十五年、第99条以上包括本数）；无期徒刑不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12))⟩

theorem art102_fixed_term_bounds_iff (f : TreasonFixedTermFacts) :
    art102FixedTermBounds.expected f = .established ↔
      120 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 15 * 12 := by
  unfold art102FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art102_fixed_term_bounds_negated_iff (f : TreasonFixedTermFacts) :
    art102FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 120 ∨ 15 * 12 < f.sentencedMonths := by
  unfold art102FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art102_fixed_term_bounds_edges :
    art102FixedTermBounds.expected ⟨119⟩ = .negated ∧
    art102FixedTermBounds.expected ⟨120⟩ = .established ∧
    art102FixedTermBounds.expected ⟨15 * 12⟩ = .established ∧
    art102FixedTermBounds.expected ⟨15 * 12 + 1⟩ = .negated := by
  decide

/-! ## 三、第102条第二款：与境外机构、组织、个人相勾结 -/

@[legal_model] structure OverseasCollusionFacts where
  /-- 与境外机构、组织、个人相勾结。 -/
  colludesWithOverseasEntity : FactStatus
  /-- 犯前款罪（第102条第一款之罪）。 -/
  commitsParagraphOneCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art102ParagraphTwoElements :
    LegalModel (OverseasCollusionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 102 "2"
       "与境外机构、组织、个人相勾结，犯前款罪的，依照前款的规定处罚。"
     methods := [.literal]
     conclusion := "与境外机构、组织、个人相勾结 ∧ 犯前款罪的，第102条第二款依照前款的规定处罚的构成要件成立；二要件之一不成立的不成立。"
     scopeNote := "只核第102条第二款的构成要件（依照前款的规定处罚）：“与境外机构、组织、个人相勾结”“犯前款罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否与境外机构、组织、个人相勾结，是否犯前款罪。"] },
   fun f => f.colludesWithOverseasEntity.and f.commitsParagraphOneCrime⟩

theorem art102_paragraph_two_elements_iff (f : OverseasCollusionFacts) :
    art102ParagraphTwoElements.expected f = .established ↔
      f.colludesWithOverseasEntity = .established ∧
        f.commitsParagraphOneCrime = .established := by
  unfold art102ParagraphTwoElements
  simp only [FactStatus.and_eq_established_iff]

theorem art102_paragraph_two_elements_negated_iff (f : OverseasCollusionFacts) :
    art102ParagraphTwoElements.expected f = .negated ↔
      f.colludesWithOverseasEntity = .negated ∨
        f.commitsParagraphOneCrime = .negated := by
  unfold art102ParagraphTwoElements
  simp only [FactStatus.and_eq_negated_iff]

theorem art102_paragraph_two_elements_edges :
    art102ParagraphTwoElements.expected ⟨.established, .established⟩ = .established ∧
    art102ParagraphTwoElements.expected ⟨.negated, .established⟩ = .negated ∧
    art102ParagraphTwoElements.expected ⟨.established, .negated⟩ = .negated ∧
    art102ParagraphTwoElements.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art102Elements.reading.source.provision.article.base,
        art102Elements.reading.source.provision.paragraph),
      (art102FixedTermBounds.reading.source.provision.article.base,
        art102FixedTermBounds.reading.source.provision.paragraph),
      (art102ParagraphTwoElements.reading.source.provision.article.base,
        art102ParagraphTwoElements.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(102, "1"), (102, "1"), (102, "2")] := rfl

-- 核对辅助法源条号（第45条、第99条）。
example : art102FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalTreasonColludingForeignState
