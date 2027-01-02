import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第五条：国务院计量行政部门建立计量基准器具

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第五条：

国务院计量行政部门负责建立各种计量基准器具，作为统一全国量值的最高依据。

本模块核验第5条：国务院计量行政部门 ∧ 建立各种计量基准器具 ∧ 作为统一全国量值的最高依据 → 第5条要求成立。
职责主体与基准器具的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority

open CnLaw CnLaw.Organization

@[legal_model] structure BenchmarkInstrumentsAuthorityFacts where
  /-- 国务院计量行政部门。 -/
  stateCouncilMetrologyDepartment : FactStatus
  /-- 负责建立各种计量基准器具。 -/
  establishesVariousMetrologyBenchmarkInstruments : FactStatus
  /-- 作为统一全国量值的最高依据。 -/
  servesAsSupremeBasisForUnifyingNationalValues : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5BenchmarkInstrumentsAuthority :
    LegalModel (BenchmarkInstrumentsAuthorityFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 5 "1"
       "国务院计量行政部门负责建立各种计量基准器具，作为统一全国量值的最高依据。"
     methods := [.literal]
     conclusion := "国务院计量行政部门 ∧ 负责建立各种计量基准器具 ∧ 作为统一全国量值最高依据的，第5条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第5条三要件：职责主体、基准器具建立与最高依据地位的认定由外部事实或有权解释核定。"
     externalFacts := ["是否国务院计量行政部门，是否负责建立各种计量基准器具，是否作为统一全国量值的最高依据。"] },
   fun f =>
     (f.stateCouncilMetrologyDepartment.and
        f.establishesVariousMetrologyBenchmarkInstruments).and
        f.servesAsSupremeBasisForUnifyingNationalValues⟩

theorem art5_benchmark_instruments_authority_iff (f : BenchmarkInstrumentsAuthorityFacts) :
    art5BenchmarkInstrumentsAuthority.expected f = .established ↔
      (f.stateCouncilMetrologyDepartment = .established ∧
        f.establishesVariousMetrologyBenchmarkInstruments = .established ∧
        f.servesAsSupremeBasisForUnifyingNationalValues = .established) := by
  unfold art5BenchmarkInstrumentsAuthority
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art5_benchmark_instruments_authority_negated_iff (f : BenchmarkInstrumentsAuthorityFacts) :
    art5BenchmarkInstrumentsAuthority.expected f = .negated ↔
      (f.stateCouncilMetrologyDepartment = .negated ∨
        f.establishesVariousMetrologyBenchmarkInstruments = .negated ∨
        f.servesAsSupremeBasisForUnifyingNationalValues = .negated) := by
  unfold art5BenchmarkInstrumentsAuthority
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art5_benchmark_instruments_authority_edges :
    art5BenchmarkInstrumentsAuthority.expected ⟨.established, .established, .established⟩ = .established ∧
    art5BenchmarkInstrumentsAuthority.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art5BenchmarkInstrumentsAuthority.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art5BenchmarkInstrumentsAuthority.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5BenchmarkInstrumentsAuthority.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5BenchmarkInstrumentsAuthority.reading.source.provision.article.base,
        art5BenchmarkInstrumentsAuthority.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(5, "1")] := rfl

end CnLaw.Semantics.Economic.Metrology.BenchmarkInstrumentsAuthority
