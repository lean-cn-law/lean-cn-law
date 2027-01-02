import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第三十四条：施行日期

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第三十四条：

本法自1986年7月1日起施行。

本模块核验第34条：本法自1986年7月1日起施行的，第34条要求成立。
施行日期的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Metrology.MetrologyCommencement

open CnLaw CnLaw.Organization

@[legal_model] structure MetrologyCommencementFacts where
  /-- 本法自1986年7月1日起施行。 -/
  lawTakesEffectOn1986Jul1 : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art34MetrologyCommencement :
    LegalModel (MetrologyCommencementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 34 "1"
       "本法自1986年7月1日起施行。"
     methods := [.literal]
     conclusion := "本法自1986年7月1日起施行的，第34条要求成立；否则不成立。"
     scopeNote := "只核第34条施行日期要件；日期效力由外部事实或有权解释核定。"
     externalFacts := ["本法是否自1986年7月1日起施行。"] },
   fun f => f.lawTakesEffectOn1986Jul1⟩

theorem art34_metrology_commencement_iff (f : MetrologyCommencementFacts) :
    art34MetrologyCommencement.expected f = .established ↔
      f.lawTakesEffectOn1986Jul1 = .established := by
  unfold art34MetrologyCommencement
  rfl

theorem art34_metrology_commencement_negated_iff (f : MetrologyCommencementFacts) :
    art34MetrologyCommencement.expected f = .negated ↔
      f.lawTakesEffectOn1986Jul1 = .negated := by
  unfold art34MetrologyCommencement
  rfl

theorem art34_metrology_commencement_edges :
    art34MetrologyCommencement.expected ⟨.established⟩ = .established ∧
    art34MetrologyCommencement.expected ⟨.negated⟩ = .negated ∧
    art34MetrologyCommencement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art34MetrologyCommencement.reading.source.provision.article.base,
        art34MetrologyCommencement.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(34, "1")] := rfl

@[legal_model, legal_non_action] inductive MetrologyCommencementClause where
  | effectiveOn1986Jul1
  deriving DecidableEq, Repr

@[legal_model] def art34ClauseModel : LegalModel (List MetrologyCommencementClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_05_005", "2018-10-26"⟩ (.ordinary 34) "1"
    "本法自1986年7月1日起施行。").literalModel
    "第34条规定本法自1986年7月1日起施行。"
    "仅核对第34条施行日期及原文逐字映射，不扩展施行衔接判断。"
    [.effectiveOn1986Jul1]

@[legal_model] def art34ClauseMapping : LegalModel.EnumerationMapping art34ClauseModel :=
  art34ClauseModel.mapSingleExplicit
    "本法自1986年7月1日起施行"
    [.effectiveOn1986Jul1]

@[norm_projection] def art34ClauseProjection : LegalModel.EnumerationProjection art34ClauseModel :=
  art34ClauseMapping.statement .effect "本法"
    (decode := art34ClauseMapping.decodeExact
      "自1986年7月1日起施行"
      "本法自1986年7月1日起施行")
    (proceduralTiming := some "1986年7月1日")

end CnLaw.Semantics.Economic.Metrology.MetrologyCommencement
