import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国计量法》第十六条：使用计量器具不得破坏准确度、损害利益

现行《中华人民共和国计量法》（`cn_05_005`，2018-10-26 第五次修正施行）第十六条：

使用计量器具不得破坏其准确度，损害国家和消费者的利益。

本模块核验第16条：使用计量器具 ∧ 不破坏其准确度 ∧ 不损害国家和消费者的利益 → 第16条要求成立。
使用行为、准确度与利益损害的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy

open CnLaw CnLaw.Organization

@[legal_model] structure InstrumentUseAccuracyFacts where
  /-- 使用计量器具。 -/
  usesMeasuringInstruments : FactStatus
  /-- 不得破坏其准确度。 -/
  doesNotDestroyAccuracy : FactStatus
  /-- 不得损害国家和消费者的利益。 -/
  doesNotHarmStateAndConsumerInterests : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art16InstrumentUseAccuracy :
    LegalModel (InstrumentUseAccuracyFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_005", "2018-10-26"⟩ 16 "1"
       "使用计量器具不得破坏其准确度，损害国家和消费者的利益。"
     methods := [.literal]
     conclusion := "使用计量器具 ∧ 不破坏准确度 ∧ 不损害国家和消费者利益的，第16条要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第16条三要件：使用行为、准确度保持与国家和消费者利益不受损害的认定由外部事实或有权解释核定。"
     externalFacts := ["是否使用计量器具，是否不破坏其准确度，是否不损害国家和消费者的利益。"] },
   fun f =>
     (f.usesMeasuringInstruments.and
        f.doesNotDestroyAccuracy).and
        f.doesNotHarmStateAndConsumerInterests⟩

theorem art16_instrument_use_accuracy_iff (f : InstrumentUseAccuracyFacts) :
    art16InstrumentUseAccuracy.expected f = .established ↔
      (f.usesMeasuringInstruments = .established ∧
        f.doesNotDestroyAccuracy = .established ∧
        f.doesNotHarmStateAndConsumerInterests = .established) := by
  unfold art16InstrumentUseAccuracy
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art16_instrument_use_accuracy_negated_iff (f : InstrumentUseAccuracyFacts) :
    art16InstrumentUseAccuracy.expected f = .negated ↔
      (f.usesMeasuringInstruments = .negated ∨
        f.doesNotDestroyAccuracy = .negated ∨
        f.doesNotHarmStateAndConsumerInterests = .negated) := by
  unfold art16InstrumentUseAccuracy
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art16_instrument_use_accuracy_edges :
    art16InstrumentUseAccuracy.expected ⟨.established, .established, .established⟩ = .established ∧
    art16InstrumentUseAccuracy.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art16InstrumentUseAccuracy.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art16InstrumentUseAccuracy.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art16InstrumentUseAccuracy.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art16InstrumentUseAccuracy.reading.source.provision.article.base,
        art16InstrumentUseAccuracy.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(16, "1")] := rfl

end CnLaw.Semantics.Economic.Metrology.InstrumentUseAccuracy
