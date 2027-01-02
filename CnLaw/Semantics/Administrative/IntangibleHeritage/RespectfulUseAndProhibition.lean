import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国非物质文化遗产法》第五条：尊重形式与内涵、禁止歪曲贬损使用

现行《中华人民共和国非物质文化遗产法》（`cn_04_056`，2011-02-25 通过，2011-06-01 施行）第五条：

使用非物质文化遗产，应当尊重其形式和内涵。

禁止以歪曲、贬损等方式使用非物质文化遗产。

本模块分款核验第5条：
- 第1款：使用非物质文化遗产 ∧ 尊重其形式和内涵 → 第1款要求成立。
- 第2款：不存在以歪曲或者贬损等方式使用非物质文化遗产 → 第2款禁止性要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 5, "1"⟩
  quotation := "使用非物质文化遗产，应当尊重其形式和内涵。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_04_056", "2011-02-25", 5, "2"⟩
  quotation := "禁止以歪曲、贬损等方式使用非物质文化遗产。"

@[legal_model] structure RespectfulUseFacts where
  /-- 使用非物质文化遗产。 -/
  usesIntangibleCulturalHeritage : FactStatus
  /-- 尊重其形式和内涵。 -/
  respectsFormAndConnotation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5RespectfulUse :
    LegalModel (RespectfulUseFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "使用非物质文化遗产 ∧ 尊重其形式和内涵的，第5条第1款要求成立；两要件之一不成立的不成立。"
     scopeNote := "只核第5条第1款两要件：使用行为及尊重形式和内涵的认定由外部事实或有权解释核定。"
     externalFacts := ["是否使用非物质文化遗产，是否尊重其形式和内涵。"] },
   fun f =>
     f.usesIntangibleCulturalHeritage.and f.respectsFormAndConnotation⟩

theorem art5_respectful_use_iff (f : RespectfulUseFacts) :
    art5RespectfulUse.expected f = .established ↔
      (f.usesIntangibleCulturalHeritage = .established ∧
        f.respectsFormAndConnotation = .established) := by
  unfold art5RespectfulUse
  simp only [FactStatus.and_eq_established_iff]

theorem art5_respectful_use_negated_iff (f : RespectfulUseFacts) :
    art5RespectfulUse.expected f = .negated ↔
      (f.usesIntangibleCulturalHeritage = .negated ∨
        f.respectsFormAndConnotation = .negated) := by
  unfold art5RespectfulUse
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_respectful_use_edges :
    art5RespectfulUse.expected ⟨.established, .established⟩ = .established ∧
    art5RespectfulUse.expected ⟨.negated, .established⟩ = .negated ∧
    art5RespectfulUse.expected ⟨.established, .negated⟩ = .negated ∧
    art5RespectfulUse.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure ProhibitedUseFacts where
  /-- 以歪曲方式使用非物质文化遗产。 -/
  distortsIntangibleCulturalHeritage : FactStatus
  /-- 以贬损方式使用非物质文化遗产。 -/
  derogatesIntangibleCulturalHeritage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5ProhibitedUse :
    LegalModel (ProhibitedUseFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "不存在以歪曲或者贬损等方式使用非物质文化遗产的，第5条第2款要求成立；存在歪曲或者贬损使用的，不成立。"
     scopeNote := "只核第5条第2款禁止性规则：歪曲、贬损等方式的认定由外部事实或有权解释核定。"
     externalFacts := ["是否以歪曲方式使用非物质文化遗产，是否以贬损方式使用非物质文化遗产。"] },
   fun f => (f.distortsIntangibleCulturalHeritage.or f.derogatesIntangibleCulturalHeritage).not⟩

theorem art5_prohibited_use_iff (f : ProhibitedUseFacts) :
    art5ProhibitedUse.expected f = .established ↔
      (f.distortsIntangibleCulturalHeritage = .negated ∧
        f.derogatesIntangibleCulturalHeritage = .negated) := by
  unfold art5ProhibitedUse
  simp only [FactStatus.not_eq_established_iff, FactStatus.or_eq_negated_iff]

theorem art5_prohibited_use_negated_iff (f : ProhibitedUseFacts) :
    art5ProhibitedUse.expected f = .negated ↔
      (f.distortsIntangibleCulturalHeritage = .established ∨
        f.derogatesIntangibleCulturalHeritage = .established) := by
  unfold art5ProhibitedUse
  simp only [FactStatus.not_eq_negated_iff, FactStatus.or_eq_established_iff]

theorem art5_prohibited_use_edges :
    art5ProhibitedUse.expected ⟨.negated, .negated⟩ = .established ∧
    art5ProhibitedUse.expected ⟨.established, .negated⟩ = .negated ∧
    art5ProhibitedUse.expected ⟨.negated, .established⟩ = .negated ∧
    art5ProhibitedUse.expected ⟨.established, .established⟩ = .negated ∧
    art5ProhibitedUse.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art5RespectfulUse.reading.source.provision.article.base,
        art5RespectfulUse.reading.source.provision.paragraph),
     (art5ProhibitedUse.reading.source.provision.article.base,
        art5ProhibitedUse.reading.source.provision.paragraph)] =
      [(5, "1"), (5, "2")] := rfl

end CnLaw.Semantics.Administrative.IntangibleHeritage.RespectfulUseAndProhibition
