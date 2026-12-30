import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三百二十七条：非法出售、私赠文物藏品罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第六章第三百二十七条：

违反文物保护法规，国有博物馆、图书馆等单位将国家保护的文物藏品出售或者私自送给非国有单位或者个人的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。

本模块按「构成要件 → 有期徒刑幅度」核验第327条：
构成要件为“违反文物保护法规 ∧ 国有博物馆、图书馆等单位 ∧ （将国家保护的文物藏品出售 ∨ 私自送给非国有单位或者个人）”；
本条对单位判处罚金，并对直接负责的主管人员和其他直接责任人员处刑；
有期徒刑幅度依第45条与第99条核定（三年以下 = 6 至 36 个月）；拘役与罚金不在本模型。

本模块不认定立法缺陷。“文物保护法规”“国有博物馆、图书馆等单位”“国家保护的文物藏品”“非国有单位或者个人”
“直接负责的主管人员和其他直接责任人员”的认定与罚金数额，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalSellingGiftingProtectedRelicCollections

open CnLaw CnLaw.Organization

/-! ## 一、第327条：非法出售、私赠文物藏品罪的构成要件 -/

@[legal_model] structure ProtectedRelicCollectionFacts where
  /-- 违反文物保护法规。 -/
  violatesCulturalRelicsProtectionRegulations : FactStatus
  /-- 主体为国有博物馆、图书馆等单位。 -/
  subjectIsStateMuseumLibraryOrOtherUnit : FactStatus
  /-- 将国家保护的文物藏品出售。 -/
  sellsStateProtectedCulturalRelicCollection : FactStatus
  /-- 将国家保护的文物藏品私自送给非国有单位或者个人。 -/
  privatelyGivesStateProtectedCulturalRelicCollection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art327Elements :
    LegalModel (ProtectedRelicCollectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 327 "1"
       "违反文物保护法规，国有博物馆、图书馆等单位将国家保护的文物藏品出售或者私自送给非国有单位或者个人的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。"
     methods := [.literal]
     conclusion := "违反文物保护法规 ∧ 国有博物馆、图书馆等单位 ∧ （将国家保护的文物藏品出售 ∨ 私自送给非国有单位或者个人）的，第327条非法出售、私赠文物藏品罪的构成要件成立；违反文物保护法规这一事实被否定，或单位主体要件被否定，或出售和私自送给两项行为均被否定时，构成要件不成立。"
     scopeNote := "本模型将受领方范围写入私赠事实，出售事实未区分买方。出售分支是否也受同一限制，留待法学复核。“文物保护法规”“国有博物馆、图书馆等单位”“国家保护的文物藏品”“非国有单位或者个人”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反文物保护法规，是否为国有博物馆、图书馆等单位，是否将国家保护的文物藏品出售或者私自送给非国有单位或者个人。"] },
   fun f =>
     (f.violatesCulturalRelicsProtectionRegulations.and
       f.subjectIsStateMuseumLibraryOrOtherUnit).and
       (f.sellsStateProtectedCulturalRelicCollection.or
         f.privatelyGivesStateProtectedCulturalRelicCollection)⟩

theorem art327_elements_iff (f : ProtectedRelicCollectionFacts) :
    art327Elements.expected f = .established ↔
      (f.violatesCulturalRelicsProtectionRegulations = .established ∧
        f.subjectIsStateMuseumLibraryOrOtherUnit = .established ∧
          (f.sellsStateProtectedCulturalRelicCollection = .established ∨
            f.privatelyGivesStateProtectedCulturalRelicCollection = .established)) := by
  unfold art327Elements
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]
  grind

theorem art327_elements_negated_iff (f : ProtectedRelicCollectionFacts) :
    art327Elements.expected f = .negated ↔
      (f.violatesCulturalRelicsProtectionRegulations = .negated ∨
        f.subjectIsStateMuseumLibraryOrOtherUnit = .negated ∨
          (f.sellsStateProtectedCulturalRelicCollection = .negated ∧
            f.privatelyGivesStateProtectedCulturalRelicCollection = .negated)) := by
  unfold art327Elements
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]
  grind

theorem art327_elements_edges :
    art327Elements.expected ⟨.established, .established, .established, .negated⟩ =
        .established ∧
    art327Elements.expected ⟨.established, .established, .negated, .established⟩ =
        .established ∧
    art327Elements.expected ⟨.established, .established, .negated, .negated⟩ = .negated ∧
    art327Elements.expected ⟨.negated, .established, .established, .negated⟩ = .negated ∧
    art327Elements.expected ⟨.established, .negated, .established, .negated⟩ = .negated ∧
    art327Elements.expected ⟨.established, .established, .undetermined, .negated⟩ =
        .undetermined ∧
    art327Elements.expected ⟨.established, .established, .undetermined, .established⟩ =
        .established := by
  decide

/-! ## 二、第327条有期徒刑幅度：三年以下 = 6–36 个月（第45条、第99条） -/

@[legal_model] structure ProtectedRelicCollectionFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art327FixedTermBounds :
    LegalModel (ProtectedRelicCollectionFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 327 "1"
       "处三年以下有期徒刑或者拘役"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第327条三年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故三年以下以36个月为上界且包括36个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第327条对直接负责的主管人员和其他直接责任人员“三年以下有期徒刑”的宣告刑月数须在 6 至 36 个月之间（含本数）；拘役与对单位判处的罚金不在本模型。"
     scopeNote := "只核第327条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；拘役与罚金不在本模型。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36))⟩

theorem art327_fixed_term_bounds_iff (f : ProtectedRelicCollectionFixedTermFacts) :
    art327FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 36 := by
  unfold art327FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art327_fixed_term_bounds_negated_iff (f : ProtectedRelicCollectionFixedTermFacts) :
    art327FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 36 < f.sentencedMonths := by
  unfold art327FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art327_fixed_term_bounds_edges :
    art327FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art327FixedTermBounds.expected ⟨6⟩ = .established ∧
    art327FixedTermBounds.expected ⟨36⟩ = .established ∧
    art327FixedTermBounds.expected ⟨37⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art327Elements.reading.source.provision.article.base,
        art327Elements.reading.source.provision.paragraph),
      (art327FixedTermBounds.reading.source.provision.article.base,
        art327FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(327, "1"), (327, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art327FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalSellingGiftingProtectedRelicCollections
