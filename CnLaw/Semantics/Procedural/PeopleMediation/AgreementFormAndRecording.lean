import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.PeopleMediation.Organization

/-!
# 《中华人民共和国人民调解法》第二十八条：调解协议书与口头协议、记录协议内容

现行《中华人民共和国人民调解法》（`cn_09_009`，2010-08-28 通过，2011-01-01 施行）第二十八条：

经人民调解委员会调解达成调解协议的，可以制作调解协议书。当事人认为无需制作调解协议书的，可以采取口头协议方式，人民调解员应当记录协议内容。

本模块分句核验第28条：
- 第一句：经人民调解委员会调解达成调解协议，可以制作调解协议书 → 书面协议书权限要求成立。
- 第二句前段：当事人认为无需制作调解协议书，可以采取口头协议方式 → 口头协议方式权限要求成立。
- 第二句后段：人民调解员应当记录协议内容 → 记录义务要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording

open CnLaw CnLaw.Organization

@[legal_model] structure WrittenAgreementFacts where
  /-- 经人民调解委员会调解达成调解协议，可以制作调解协议书。 -/
  mayMakeWrittenMediationAgreement : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28WrittenAgreement :
    LegalModel (WrittenAgreementFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 28 "1"
       "经人民调解委员会调解达成调解协议的，可以制作调解协议书。当事人认为无需制作调解协议书的，可以采取口头协议方式，人民调解员应当记录协议内容。", methods := [.literal]
     conclusion := "经调解达成协议可以制作调解协议书的，第28条第一句要求成立；否则不成立。"
     scopeNote := "只核第28条第一句：经调解达成协议及可以制作书面协议书的认定由外部事实或有权解释核定；“可以制作”为授权性规范。"
     externalFacts := ["经人民调解委员会调解达成调解协议后，是否可以制作调解协议书。"] },
   fun f => f.mayMakeWrittenMediationAgreement⟩

theorem art28_written_agreement_iff (f : WrittenAgreementFacts) :
    art28WrittenAgreement.expected f = .established ↔
      f.mayMakeWrittenMediationAgreement = .established := by
  unfold art28WrittenAgreement
  rfl

theorem art28_written_agreement_negated_iff (f : WrittenAgreementFacts) :
    art28WrittenAgreement.expected f = .negated ↔
      f.mayMakeWrittenMediationAgreement = .negated := by
  unfold art28WrittenAgreement
  rfl

theorem art28_written_agreement_edges :
    art28WrittenAgreement.expected ⟨.established⟩ = .established ∧
    art28WrittenAgreement.expected ⟨.negated⟩ = .negated ∧
    art28WrittenAgreement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure OralAgreementFacts where
  /-- 当事人认为无需制作调解协议书，可以采取口头协议方式。 -/
  mayAdoptOralAgreementWhenPartiesDeemWrittenUnnecessary : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28OralAgreement :
    LegalModel (OralAgreementFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 28 "1"
       "经人民调解委员会调解达成调解协议的，可以制作调解协议书。当事人认为无需制作调解协议书的，可以采取口头协议方式，人民调解员应当记录协议内容。", methods := [.literal]
     conclusion := "当事人认为无需制作调解协议书时可以采取口头协议方式的，第28条第二句前段要求成立；否则不成立。"
     scopeNote := "只核第28条第二句前段：当事人认为无需制作协议书及口头协议方式的认定由外部事实或有权解释核定；“可以”为授权性规范。"
     externalFacts := ["当事人认为无需制作调解协议书时，是否可以采取口头协议方式。"] },
   fun f => f.mayAdoptOralAgreementWhenPartiesDeemWrittenUnnecessary⟩

theorem art28_oral_agreement_iff (f : OralAgreementFacts) :
    art28OralAgreement.expected f = .established ↔
      f.mayAdoptOralAgreementWhenPartiesDeemWrittenUnnecessary = .established := by
  unfold art28OralAgreement
  rfl

theorem art28_oral_agreement_negated_iff (f : OralAgreementFacts) :
    art28OralAgreement.expected f = .negated ↔
      f.mayAdoptOralAgreementWhenPartiesDeemWrittenUnnecessary = .negated := by
  unfold art28OralAgreement
  rfl

theorem art28_oral_agreement_edges :
    art28OralAgreement.expected ⟨.established⟩ = .established ∧
    art28OralAgreement.expected ⟨.negated⟩ = .negated ∧
    art28OralAgreement.expected ⟨.undetermined⟩ = .undetermined := by
  decide

@[legal_model] structure RecordContentFacts where
  /-- 人民调解员应当记录协议内容。 -/
  mediatorShallRecordAgreementContent : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28RecordContent :
    LegalModel (RecordContentFacts → FactStatus) :=
  ⟨{ source := CnLaw.Semantics.PeopleMediation.mediationFamily.source .enacted2010 28 "1"
       "经人民调解委员会调解达成调解协议的，可以制作调解协议书。当事人认为无需制作调解协议书的，可以采取口头协议方式，人民调解员应当记录协议内容。", methods := [.literal]
     conclusion := "人民调解员记录协议内容的，第28条第二句后段要求成立；否则不成立。"
     scopeNote := "只核第28条第二句后段：记录协议内容的认定由外部事实或有权解释核定。"
     externalFacts := ["人民调解员是否记录协议内容。"] },
   fun f => f.mediatorShallRecordAgreementContent⟩

theorem art28_record_content_iff (f : RecordContentFacts) :
    art28RecordContent.expected f = .established ↔
      f.mediatorShallRecordAgreementContent = .established := by
  unfold art28RecordContent
  rfl

theorem art28_record_content_negated_iff (f : RecordContentFacts) :
    art28RecordContent.expected f = .negated ↔
      f.mediatorShallRecordAgreementContent = .negated := by
  unfold art28RecordContent
  rfl

theorem art28_record_content_edges :
    art28RecordContent.expected ⟨.established⟩ = .established ∧
    art28RecordContent.expected ⟨.negated⟩ = .negated ∧
    art28RecordContent.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28WrittenAgreement.reading.source.provision.article.base,
        art28WrittenAgreement.reading.source.provision.paragraph),
     (art28OralAgreement.reading.source.provision.article.base,
        art28OralAgreement.reading.source.provision.paragraph),
     (art28RecordContent.reading.source.provision.article.base,
        art28RecordContent.reading.source.provision.paragraph)] =
      [(28, "1"), (28, "1"), (28, "1")] := rfl

end CnLaw.Semantics.Procedural.PeopleMediation.AgreementFormAndRecording
