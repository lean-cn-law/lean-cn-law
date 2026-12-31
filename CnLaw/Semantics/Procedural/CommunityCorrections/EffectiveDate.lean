import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国社区矫正法》第六十三条：施行日期

现行《中华人民共和国社区矫正法》（`cn_04_072`，2019-12-28 通过，2020-07-01 施行）第六十三条：

本法自2020年7月1日起施行。

本模块核验第63条：有效公历日期不早于2020年7月1日的，落入本法施行日起范围；早于2020年7月1日的否定；无效公历日期保持未决。
本模型不构成统一登记的 `TemporalValidity.Directive`；过渡适用与历史案件溯及力另核。

本模块不认定立法缺陷。“2020年7月1日”的公历日期计算与溯及力判断，由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CommunityCorrections.EffectiveDate

open CnLaw CnLaw.Organization CnLaw.TimePeriod

@[legal_model] def art63EffectiveOnDate : LegalModel (Ymd → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_04_072", "2020-07-01"⟩ 63 "1"
       "本法自2020年7月1日起施行。"
     methods := [.literal]
     conclusion := "《中华人民共和国社区矫正法》自2020年7月1日起施行；有效公历日期不早于2020年7月1日即落入施行日起范围。"
     scopeNote := "无效日期保持未决；过渡适用与历史案件溯及力另核。"
     externalFacts := ["待核验的公历日期。"] },
   fun queryDay =>
     if !queryDay.valid then .undetermined
     else FactStatus.ofBool ((Ymd.mk 2020 7 1).le queryDay)⟩

theorem art63_effective_on_date_established_iff (d : Ymd) :
    art63EffectiveOnDate.expected d = .established ↔
      d.valid = true ∧ (Ymd.mk 2020 7 1).le d = true := by
  cases hvalid : d.valid
  · simp [art63EffectiveOnDate, hvalid]
  · cases hle : (Ymd.mk 2020 7 1).le d <;>
      simp [art63EffectiveOnDate, hvalid, hle, FactStatus.ofBool]

theorem art63_effective_on_date_negated_iff (d : Ymd) :
    art63EffectiveOnDate.expected d = .negated ↔
      d.valid = true ∧ (Ymd.mk 2020 7 1).le d = false := by
  cases hvalid : d.valid
  · simp [art63EffectiveOnDate, hvalid]
  · cases hle : (Ymd.mk 2020 7 1).le d <;>
      simp [art63EffectiveOnDate, hvalid, hle, FactStatus.ofBool]

theorem art63_effective_date_boundary :
    art63EffectiveOnDate.expected ⟨2020, 6, 30⟩ = .negated ∧
    art63EffectiveOnDate.expected ⟨2020, 7, 1⟩ = .established ∧
    art63EffectiveOnDate.expected ⟨2026, 12, 31⟩ = .established ∧
    art63EffectiveOnDate.expected ⟨2020, 2, 30⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art63EffectiveOnDate.reading.source.provision.article.base,
        art63EffectiveOnDate.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(63, "1")] := rfl

end CnLaw.Semantics.CommunityCorrections.EffectiveDate
