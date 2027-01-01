import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第十七条：向外国国家送达传票或其他诉讼文书的方式

现行《中华人民共和国外国国家豁免法》（`cn_02_052`，2023-09-01 通过，2024-01-01 施行）第十七条：

中华人民共和国的法院向外国国家送达传票或者其他诉讼文书，应当按照下列方式进行：
（一）该外国国家与中华人民共和国缔结或者共同参加的国际条约规定的方式；
（二）该外国国家接受且中华人民共和国法律不禁止的其他方式。

通过前款方式无法完成送达的，可以通过外交照会方式送交该外国国家外交部门，外交照会发出之日视为完成送达。

按照本条第一款、第二款规定的方式进行送达的诉讼文书，应当依照该外国国家与中华人民共和国缔结或者共同参加的国际条约的规定附上有关语言的译本，没有相关国际条约的，附上该外国国家官方语言的译本。

本模块限中国法院向外国国家送达传票或者其他诉讼文书的场景，核对前三款。
第一款的一般方式、第二款的照会条件和发出日、第三款的译本分别判断。
法〔2025〕39号第三、四项用于说明现行办理程序，不据此推断程序瑕疵的法律后果。
第四款的答辩通知与第五款的异议限制另查。
-/

namespace CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods

open CnLaw CnLaw.Organization

@[legal_model] structure OrdinaryMethodFacts where
  /-- 所查方式为公告送达。 -/
  publicNotice : FactStatus
  /-- 该方式由两国缔结或共同参加的国际条约规定。 -/
  prescribedByTreaty : FactStatus
  /-- 外国国家接受所查其他方式。 -/
  acceptedByState : FactStatus
  /-- 中国法律禁止所查其他方式。 -/
  prohibitedByChineseLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17OrdinaryMethod :
    LegalModel (OrdinaryMethodFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 17 "1"
       "中华人民共和国的法院向外国国家送达传票或者其他诉讼文书，应当按照下列方式进行：\n（一）该外国国家与中华人民共和国缔结或者共同参加的国际条约规定的方式；\n（二）该外国国家接受且中华人民共和国法律不禁止的其他方式。"
     methods := [.literal, .systematic]
     conclusion := "第一款的一般方式包括条约规定方式，或外国国家接受且中国法律不禁止的其他方式。"
     scopeNote := "法〔2025〕39号第三项明确两种方式无先后顺序，排除公告送达。此项只核对所选一般方式，不判断两种方式能否实际完成送达。"
     externalFacts := ["是否公告、条约规定、外国国家接受及我国法禁止情况。"] },
   fun f => (f.publicNotice.not).and (f.prescribedByTreaty.or (f.acceptedByState.and (f.prohibitedByChineseLaw.not)))⟩

theorem art17_ordinary_method_iff (f : OrdinaryMethodFacts) :
    art17OrdinaryMethod.expected f = .established ↔
      f.publicNotice = .negated ∧
      (f.prescribedByTreaty = .established ∨ (f.acceptedByState = .established ∧ f.prohibitedByChineseLaw = .negated)) := by
  unfold art17OrdinaryMethod
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art17_ordinary_method_negated_iff (f : OrdinaryMethodFacts) :
    art17OrdinaryMethod.expected f = .negated ↔
      f.publicNotice = .established ∨
      (f.prescribedByTreaty = .negated ∧ (f.acceptedByState = .negated ∨ f.prohibitedByChineseLaw = .established)) := by
  unfold art17OrdinaryMethod
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art17_ordinary_method_edges :
    art17OrdinaryMethod.expected ⟨.negated, .established, .negated, .negated⟩ = .established ∧
    art17OrdinaryMethod.expected ⟨.negated, .established, .negated, .established⟩ = .established ∧
    art17OrdinaryMethod.expected ⟨.negated, .negated, .established, .negated⟩ = .established ∧
    art17OrdinaryMethod.expected ⟨.negated, .negated, .established, .established⟩ = .negated ∧
    art17OrdinaryMethod.expected ⟨.negated, .negated, .negated, .negated⟩ = .negated ∧
    art17OrdinaryMethod.expected ⟨.negated, .negated, .undetermined, .negated⟩ = .undetermined ∧
    art17OrdinaryMethod.expected ⟨.negated, .negated, .established, .undetermined⟩ = .undetermined ∧
    art17OrdinaryMethod.expected ⟨.negated, .undetermined, .negated, .negated⟩ = .undetermined ∧
    art17OrdinaryMethod.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art17OrdinaryMethod.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined := by decide

@[legal_model] structure DiplomaticNoteFacts where
  /-- 条约规定方式无法完成送达。 -/
  treatyRouteUnavailable : FactStatus
  /-- 外国国家接受且中国法律不禁止的其他方式也无法完成送达。 -/
  otherRouteUnavailable : FactStatus
  /-- 拟送达的文书已逐级报最高人民法院。 -/
  reportedToSupremeCourt : FactStatus
  /-- 最高人民法院已通过外交部发出外交照会。 -/
  dispatchedThroughMinistry : FactStatus
  /-- 照会送交对象为该外国国家外交部门。 -/
  addressedToForeignMinistry : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17DiplomaticPermission :
    LegalModel (DiplomaticNoteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 17 "2"
       "通过前款方式无法完成送达的，可以通过外交照会方式送交该外国国家外交部门，外交照会发出之日视为完成送达。"
     methods := [.literal, .systematic]
     conclusion := "第一款两种方式均无法完成送达时，可以采用外交照会方式。"
     scopeNote := "不能从未选用或一次尝试未成功直接推定无法完成。无须先证明照会已经发出。"
     externalFacts := ["两种一般方式分别能否完成送达。"] },
   fun f => f.treatyRouteUnavailable.and f.otherRouteUnavailable⟩

theorem art17_diplomatic_permission_iff (f : DiplomaticNoteFacts) :
    art17DiplomaticPermission.expected f = .established ↔
      f.treatyRouteUnavailable = .established ∧
      f.otherRouteUnavailable = .established := by
  unfold art17DiplomaticPermission
  simp only [FactStatus.and_eq_established_iff]

theorem art17_diplomatic_permission_negated_iff (f : DiplomaticNoteFacts) :
    art17DiplomaticPermission.expected f = .negated ↔
      f.treatyRouteUnavailable = .negated ∨
      f.otherRouteUnavailable = .negated := by
  unfold art17DiplomaticPermission
  simp only [FactStatus.and_eq_negated_iff]

theorem art17_diplomatic_permission_edges :
    art17DiplomaticPermission.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art17DiplomaticPermission.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art17DiplomaticPermission.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art17DiplomaticPermission.expected ⟨.established, .established, .negated, .established, .established⟩ = .established ∧
    art17DiplomaticPermission.expected ⟨.established, .established, .established, .negated, .established⟩ = .established ∧
    art17DiplomaticPermission.expected ⟨.established, .established, .established, .established, .negated⟩ = .established ∧
    art17DiplomaticPermission.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art17DiplomaticPermission.expected ⟨.established, .undetermined, .established, .established, .established⟩ = .undetermined ∧
    art17DiplomaticPermission.expected ⟨.established, .established, .undetermined, .established, .established⟩ = .established ∧
    art17DiplomaticPermission.expected ⟨.established, .established, .established, .undetermined, .established⟩ = .established ∧
    art17DiplomaticPermission.expected ⟨.established, .established, .established, .established, .undetermined⟩ = .established ∧
    art17DiplomaticPermission.expected ⟨.negated, .negated, .established, .established, .established⟩ = .negated := by decide

@[legal_model] def art17DiplomaticService :
    LegalModel (DiplomaticNoteFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 17 "2"
       "通过前款方式无法完成送达的，可以通过外交照会方式送交该外国国家外交部门，外交照会发出之日视为完成送达。"
     methods := [.literal, .systematic]
     conclusion := "具备照会条件且文书逐级上报，最高人民法院通过外交部向该国外交部门发出照会。"
     scopeNote := "按法〔2025〕39号第三项核对办理过程。送达日按发出日确定，不用实际收件日。译本另查，不由本项判定全部程序效力。"
     externalFacts := ["两种一般方式无法完成、逐级上报、照会发出及送交对象。"] },
   fun f => (art17DiplomaticPermission.expected f).and (f.reportedToSupremeCourt.and (f.dispatchedThroughMinistry.and f.addressedToForeignMinistry))⟩

theorem art17_diplomatic_service_iff (f : DiplomaticNoteFacts) :
    art17DiplomaticService.expected f = .established ↔
      art17DiplomaticPermission.expected f = .established ∧
      (f.reportedToSupremeCourt = .established ∧ (f.dispatchedThroughMinistry = .established ∧ f.addressedToForeignMinistry = .established)) := by
  unfold art17DiplomaticService
  simp only [FactStatus.and_eq_established_iff]

theorem art17_diplomatic_service_negated_iff (f : DiplomaticNoteFacts) :
    art17DiplomaticService.expected f = .negated ↔
      art17DiplomaticPermission.expected f = .negated ∨
      (f.reportedToSupremeCourt = .negated ∨ (f.dispatchedThroughMinistry = .negated ∨ f.addressedToForeignMinistry = .negated)) := by
  unfold art17DiplomaticService
  simp only [FactStatus.and_eq_negated_iff]

theorem art17_diplomatic_service_edges :
    art17DiplomaticService.expected ⟨.established, .established, .established, .established, .established⟩ = .established ∧
    art17DiplomaticService.expected ⟨.negated, .established, .established, .established, .established⟩ = .negated ∧
    art17DiplomaticService.expected ⟨.established, .negated, .established, .established, .established⟩ = .negated ∧
    art17DiplomaticService.expected ⟨.established, .established, .negated, .established, .established⟩ = .negated ∧
    art17DiplomaticService.expected ⟨.established, .established, .established, .negated, .established⟩ = .negated ∧
    art17DiplomaticService.expected ⟨.established, .established, .established, .established, .negated⟩ = .negated ∧
    art17DiplomaticService.expected ⟨.undetermined, .established, .established, .established, .established⟩ = .undetermined ∧
    art17DiplomaticService.expected ⟨.established, .undetermined, .established, .established, .established⟩ = .undetermined ∧
    art17DiplomaticService.expected ⟨.established, .established, .undetermined, .established, .established⟩ = .undetermined ∧
    art17DiplomaticService.expected ⟨.established, .established, .established, .undetermined, .established⟩ = .undetermined ∧
    art17DiplomaticService.expected ⟨.established, .established, .established, .established, .undetermined⟩ = .undetermined ∧
    art17DiplomaticService.expected ⟨.negated, .negated, .established, .established, .established⟩ = .negated := by decide

/-- 输入已核实的发出日序号。缺少日期或未能核实本路径时，不推算日期。 -/
def diplomaticCompletionDay (f : DiplomaticNoteFacts) (sentOn : Option Nat) : Option Nat :=
  if art17DiplomaticService.expected f = .established then sentOn else none

theorem art17_completion_day_iff (f : DiplomaticNoteFacts) (d : Option Nat) (day : Nat) :
    diplomaticCompletionDay f d = some day ↔
      art17DiplomaticService.expected f = .established ∧ d = some day := by
  unfold diplomaticCompletionDay
  split <;> simp_all

theorem art17_completion_day_none_iff (f : DiplomaticNoteFacts) (d : Option Nat) :
    diplomaticCompletionDay f d = none ↔
      art17DiplomaticService.expected f ≠ .established ∨ d = none := by
  unfold diplomaticCompletionDay
  split <;> simp_all

theorem art17_completion_day_edges :
    diplomaticCompletionDay ⟨.established, .established, .established, .established, .established⟩ (some 32) = some 32 ∧
    diplomaticCompletionDay ⟨.negated, .established, .established, .established, .established⟩ (some 32) = none ∧
    diplomaticCompletionDay ⟨.established, .undetermined, .established, .established, .established⟩ (some 32) = none ∧
    diplomaticCompletionDay ⟨.established, .established, .established, .established, .established⟩ none = none := by
  decide

@[legal_model] structure TranslationFacts where
  /-- 存在适用于本次译本的相关国际条约。 -/
  relevantTreaty : FactStatus
  /-- 附有条约规定的有关语言译本。 -/
  treatyTranslationAttached : FactStatus
  /-- 附有该外国国家官方语言的译本。 -/
  officialTranslationAttached : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art17Translation :
    LegalModel (TranslationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_052", "2023-09-01"⟩ 17 "3"
       "按照本条第一款、第二款规定的方式进行送达的诉讼文书，应当依照该外国国家与中华人民共和国缔结或者共同参加的国际条约的规定附上有关语言的译本，没有相关国际条约的，附上该外国国家官方语言的译本。"
     methods := [.literal]
     conclusion := "有相关国际条约时按约附译本，无相关条约时附该国官方语言译本。"
     scopeNote := "适用于第一款或第二款送达的文书。条约是否适用待核时，不能直接选用无条约分支。"
     externalFacts := ["相关条约及两类译本的随附情况。"] },
   fun f => (f.relevantTreaty.and f.treatyTranslationAttached).or ((f.relevantTreaty.not).and f.officialTranslationAttached)⟩

theorem art17_translation_iff (f : TranslationFacts) :
    art17Translation.expected f = .established ↔
      (f.relevantTreaty = .established ∧ f.treatyTranslationAttached = .established) ∨
      (f.relevantTreaty = .negated ∧ f.officialTranslationAttached = .established) := by
  unfold art17Translation
  simp only [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art17_translation_negated_iff (f : TranslationFacts) :
    art17Translation.expected f = .negated ↔
      (f.relevantTreaty = .negated ∨ f.treatyTranslationAttached = .negated) ∧
      (f.relevantTreaty = .established ∨ f.officialTranslationAttached = .negated) := by
  unfold art17Translation
  simp only [FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art17_translation_edges :
    art17Translation.expected ⟨.established, .established, .negated⟩ = .established ∧
    art17Translation.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art17Translation.expected ⟨.negated, .negated, .established⟩ = .established ∧
    art17Translation.expected ⟨.negated, .established, .negated⟩ = .negated ∧
    art17Translation.expected ⟨.negated, .negated, .negated⟩ = .negated ∧
    art17Translation.expected ⟨.undetermined, .established, .established⟩ = .undetermined ∧
    art17Translation.expected ⟨.undetermined, .negated, .established⟩ = .undetermined ∧
    art17Translation.expected ⟨.undetermined, .undetermined, .negated⟩ = .undetermined ∧
    art17Translation.expected ⟨.established, .negated, .undetermined⟩ = .negated ∧
    art17Translation.expected ⟨.established, .undetermined, .undetermined⟩ = .undetermined := by decide

example :
    [art17OrdinaryMethod.reading.source,
     art17DiplomaticPermission.reading.source,
     art17DiplomaticService.reading.source,
     art17Translation.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(17, "1"), (17, "2"), (17, "2"), (17, "3")] := rfl

end CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods
