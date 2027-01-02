import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第四百二十九条：拒不救援友邻部队罪

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）分则第十章第四百二十九条：

在战场上明知友邻部队处境危急请求救援，能救援而不救援，致使友邻部队遭受重大损失的，对指挥人员，处五年以下有期徒刑。

本模块按「构成要件 → 有期徒刑幅度」核验第429条：
构成要件为“（在战场上）明知友邻部队处境危急 ∧ 友邻部队请求救援 ∧ 能救援 ∧ 不救援 ∧ 致使友邻部队遭受重大损失”；
本条处罚对象为指挥人员；有期徒刑幅度依第45条与第99条核定（五年以下 = 6 至 60 个月）。

本模块不认定立法缺陷。“战场”“友邻部队”“处境危急”“请求救援”“能救援”“不救援”“重大损失”“指挥人员”的认定、
自首立功、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalFailureToRescueNeighboringUnit

open CnLaw CnLaw.Organization

/-! ## 一、第429条：拒不救援友邻部队罪的构成要件 -/

@[legal_model] structure FailureToRescueNeighboringUnitFacts where
  /-- 明知友邻部队处境危急（在战场上）。 -/
  knowsNeighboringUnitInCriticalSituation : FactStatus
  /-- 友邻部队请求救援。 -/
  neighboringUnitRequestsRescue : FactStatus
  /-- 能救援。 -/
  ableToRescue : FactStatus
  /-- 而不救援。 -/
  failsToRescue : FactStatus
  /-- 致使友邻部队遭受重大损失。 -/
  causesMajorLossToNeighboringUnit : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art429Elements :
    LegalModel (FailureToRescueNeighboringUnitFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 429 "1"
       "在战场上明知友邻部队处境危急请求救援，能救援而不救援，致使友邻部队遭受重大损失的，对指挥人员，处五年以下有期徒刑。"
     methods := [.literal]
     conclusion := "明知友邻部队处境危急 ∧ 友邻部队请求救援 ∧ 能救援 ∧ 不救援 ∧ 致使友邻部队遭受重大损失的，第429条拒不救援友邻部队罪的构成要件成立；任一要件不成立的不成立。"
     scopeNote := "只核第429条的构成要件（处罚对象为指挥人员）：“战场”“友邻部队”“处境危急”“请求救援”“能救援”“不救援”“重大损失”“指挥人员”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否在战场上明知友邻部队处境危急，友邻部队是否请求救援，是否能够救援，是否不救援，是否致使友邻部队遭受重大损失。"] },
   fun f =>
     (((f.knowsNeighboringUnitInCriticalSituation.and
       f.neighboringUnitRequestsRescue).and
       (f.ableToRescue.and f.failsToRescue)).and
       f.causesMajorLossToNeighboringUnit)⟩

theorem art429_elements_iff (f : FailureToRescueNeighboringUnitFacts) :
    art429Elements.expected f = .established ↔
      (f.knowsNeighboringUnitInCriticalSituation = .established ∧
        f.neighboringUnitRequestsRescue = .established ∧
        f.ableToRescue = .established ∧
        f.failsToRescue = .established ∧
          f.causesMajorLossToNeighboringUnit = .established) := by
  unfold art429Elements
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art429_elements_negated_iff (f : FailureToRescueNeighboringUnitFacts) :
    art429Elements.expected f = .negated ↔
      (f.knowsNeighboringUnitInCriticalSituation = .negated ∨
        f.neighboringUnitRequestsRescue = .negated ∨
        f.ableToRescue = .negated ∨
        f.failsToRescue = .negated ∨
          f.causesMajorLossToNeighboringUnit = .negated) := by
  unfold art429Elements
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art429_elements_edges :
    art429Elements.expected
        ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art429Elements.expected
        ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art429Elements.expected
        ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art429Elements.expected
        ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art429Elements.expected
        ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art429Elements.expected
        ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art429Elements.expected
        ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art429Elements.expected
        ⟨.established, .established, .established, .established, .undetermined⟩ =
        .undetermined := by
  decide

/-! ## 二、第429条有期徒刑幅度：五年以下 = 6–60 个月（第45条、第99条） -/

@[legal_model] structure FailureToRescueNeighboringUnitFixedTermFacts where
  /-- 拟宣告的有期徒刑月数（1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art429FixedTermBounds :
    LegalModel (FailureToRescueNeighboringUnitFixedTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 429 "1"
       "处五年以下有期徒刑"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 45 "1"
         "有期徒刑的期限，除本法第五十条、第六十九条规定外，为六个月以上十五年以下。",
         .relatedProvision,
         "第45条设定有期徒刑六个月以上十五年以下的总则幅度，第429条五年以下有期徒刑的下限为六个月（6个月）。"⟩,
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第429条“五年以下有期徒刑”的宣告刑月数须在 6 至 60 个月之间（含本数）；本条法定刑未设拘役。"
     scopeNote := "只核第429条有期徒刑的闭区间（第45条六个月下限、第99条以下包括本数）；本条法定刑仅设“五年以下有期徒刑”。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["法院拟宣告的有期徒刑月数。"] },
   fun f => FactStatus.ofBool (decide (6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60))⟩

theorem art429_fixed_term_bounds_iff (f : FailureToRescueNeighboringUnitFixedTermFacts) :
    art429FixedTermBounds.expected f = .established ↔
      6 ≤ f.sentencedMonths ∧ f.sentencedMonths ≤ 60 := by
  unfold art429FixedTermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art429_fixed_term_bounds_negated_iff (f : FailureToRescueNeighboringUnitFixedTermFacts) :
    art429FixedTermBounds.expected f = .negated ↔
      f.sentencedMonths < 6 ∨ 60 < f.sentencedMonths := by
  unfold art429FixedTermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art429_fixed_term_bounds_edges :
    art429FixedTermBounds.expected ⟨5⟩ = .negated ∧
    art429FixedTermBounds.expected ⟨6⟩ = .established ∧
    art429FixedTermBounds.expected ⟨60⟩ = .established ∧
    art429FixedTermBounds.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art429Elements.reading.source.provision.article.base,
        art429Elements.reading.source.provision.paragraph),
      (art429FixedTermBounds.reading.source.provision.article.base,
        art429FixedTermBounds.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(429, "1"), (429, "1")] := rfl

-- 核对辅助法源条号（第45条、第99条），防止辅助法源条文错位。
example : art429FixedTermBounds.supporting.map
    (fun s => s.provision.article.base) = [45, 99] := rfl

end CnLaw.Semantics.CriminalFailureToRescueNeighboringUnit
