import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation

/-!
# 《行政强制法》第 18 条第（九）项与第 24 条第 1 款：当事人不到场时的交付死锁

《中华人民共和国行政强制法》（2011-06-30 通过，2012-01-01 施行），全国骨架 `cn_04_057`。

第 18 条第（九）项明文预设「当事人不到场」仍可继续实施，改由见证人见证并在现场笔录上签名；
第 24 条第 1 款却把「制作并**当场交付**查封、扣押决定书和清单」设为实施要件，
第 3 款进一步要求「清单一式二份，由当事人和行政机关分别保存」。

本模块只做一件事：把「交付当事人」按字面理解为需要当事人到场受领，证明
**当事人不到场、第 18 条程序合规、第 24 条字面完成**三者不能同时成立；
再并列「见证人受领、当事人份额由行政机关留存待领」的体系读法，证明该读法下同一场景可以完成。
两种读法在适用域内给出相反结果，条文本身没有指明哪一种，属解释空白候选，不作定性。

边界：
- 不判断个案是否应当查封、扣押，不判断见证人资格与笔录记载内容是否真实；
- 不把「留置」「事后送达」当作原文已有的规则，仅作为候选读法显式建模；
- 不建模第 25 条期限、第 28 条解除等后续效果，另见 `Enforcement/Suspension.lean` 等模块。
-/

namespace CnLaw.Semantics.EnforcementSeizureDelivery

open CnLaw CnLaw.Interpretation

/-- 第 18 条第（四）项：通知当事人到场。 -/
@[legal_source] def art18p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 18, "1.4"⟩
  quotation := "（四）通知当事人到场；"

/-- 第 18 条第（八）项：当事人签名或拒绝注明。 -/
@[legal_source] def art18p8 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 18, "1.8"⟩
  quotation := "（八）现场笔录由当事人和行政执法人员签名或者盖章，当事人拒绝的，在笔录中予以注明；"

@[legal_source] def art18p9 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 18, "1.9"⟩
  quotation := "（九）当事人不到场的，邀请见证人到场，由见证人和行政执法人员在现场笔录上签名或者盖章；"

@[legal_source] def art24p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 24, "1"⟩
  quotation := "行政机关决定实施查封、扣押的，应当履行本法第十八条规定的程序，制作并当场交付查封、扣押决定书和清单。"

@[legal_source] def art24p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 24, "3"⟩
  quotation := "查封、扣押清单一式二份，由当事人和行政机关分别保存。"

/-! ## 一、到场与交付方式 -/

/-- 第 18 条第（四）（九）项区分的到场状态，只取条文原文的两个词项。 -/
@[legal_model, legal_non_action] inductive Attendance where
  | present
  | absent
  deriving DecidableEq, Repr

@[legal_model] def attendances : LegalModel (List Attendance) :=
  ⟨{ source := art18p9
     methods := [.literal]
     supporting := [⟨art18p4, .relatedProvision, "第（四）项写作「通知当事人到场」。"⟩]
     conclusion := "第（四）项与第（九）项合起来只区分「到场」与「不到场」两种状态。"
     scopeNote := "只登记这两项出现的两种状态，不涵盖迟到、中途离场等事实形态。"
     externalFacts := ["个案中当事人是否在场。"] },
   [.present, .absent]⟩

@[legal_model] def attendancesMapping : LegalModel.EnumerationMapping attendances :=
  { entries := [("到场", [.present]), ("不到场", [.absent])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 一次查封、扣押的现场事实。份数按第 24 条第 3 款的「一式二份」分别计数。
`deliveredToParty` 只记录「交付对象是否为当事人」这一事实，不预设法律评价。 -/
@[legal_model] structure Scene where
  attendance : Attendance
  /-- 第 18 条第（四）项：已通知当事人到场。 -/
  noticeGiven : Bool
  witnessPresent : Bool
  witnessSigned : Bool
  officersSigned : Bool
  /-- 第 18 条第（七）项：已制作现场笔录。 -/
  recordMade : Bool
  partySigned : Bool
  /-- 第 18 条第（八）项后段：当事人拒绝签名时已在笔录中注明。 -/
  refusalNoted : Bool
  /-- 第 24 条第 1 款：已制作决定书和清单。 -/
  documentsMade : Bool
  /-- 第 24 条第 1 款：已在现场交付。 -/
  deliveredOnSpot : Bool
  /-- 交付对象是否为当事人本人。 -/
  deliveredToParty : Bool
  /-- 由当事人保存的清单份数。 -/
  copiesToParty : Nat
  /-- 由行政机关保存的清单份数。 -/
  copiesToAgency : Nat
  deriving Repr

/-! ## 二、第 18 条程序合规 -/

/-- 第 18 条第（四）（七）（八）（九）项的共同要求。当事人到场时核对签名或拒绝注明；
不到场时改为核对见证人到场并签名，两项互斥，不叠加。 -/
@[legal_model] def art18Compliant (s : Scene) : Bool :=
  s.noticeGiven && s.recordMade && s.officersSigned &&
    match s.attendance with
    | .present => s.partySigned || s.refusalNoted
    | .absent => s.witnessPresent && s.witnessSigned

@[legal_model] def art18Model : LegalModel (Scene → Bool) :=
  ⟨{ source := art18p9
     methods := [.literal]
     supporting := [⟨art18p4, .relatedProvision, "第（四）项的通知义务。"⟩,
       ⟨⟨⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 18, "1.7"⟩,
          "（七）制作现场笔录；"⟩, .relatedProvision, "第（七）项的现场笔录义务。"⟩,
       ⟨⟨⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 18, "1.8"⟩,
          "（八）现场笔录由当事人和行政执法人员签名或者盖章，当事人拒绝的，在笔录中予以注明；"⟩,
         .relatedProvision, "第（八）项区分当事人签名与拒绝注明。"⟩]
     conclusion := "当事人到场时以当事人签名或拒绝注明为合规；不到场时以见证人到场并签名替代，两条分支互斥。"
     scopeNote := "只核对第 18 条第（四）（七）（八）（九）项的到场、笔录与签名要件，不判断措施本身是否合法或适当。"
     externalFacts := ["是否通知到场、是否制作笔录、到场状态、签名与注明事实、见证人是否到场并签名。"] },
   art18Compliant⟩

/-- 第 18 条合规且当事人不到场时，见证人到场并签名已经成立。
防误报；不作为缺陷入库；待法学复核。 -/
theorem art18_absent_witness (s : Scene) (h : art18Compliant s = true)
    (ha : s.attendance = .absent) :
    s.witnessPresent = true ∧ s.witnessSigned = true := by
  unfold art18Compliant at h
  rw [ha] at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- 第 18 条合规且当事人到场时，当事人签名或拒绝注明至少成立一项。
防误报；不作为缺陷入库；待法学复核。 -/
theorem art18_present_signed_or_noted (s : Scene) (h : art18Compliant s = true)
    (hp : s.attendance = .present) :
    s.partySigned = true ∨ s.refusalNoted = true := by
  unfold art18Compliant at h
  rw [hp] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.2

/-! ## 三、第 24 条第 1 款的两种读法 -/

/-- 字面读法：交付对象是当事人，故以当事人到场受领为前提；清单一式二份由当事人与行政机关各执一份。 -/
@[legal_model] def literalComplete (s : Scene) : Bool :=
  s.attendance = .present && s.documentsMade && s.deliveredOnSpot && s.deliveredToParty &&
    s.copiesToParty = 1 && s.copiesToAgency = 1

/-- 体系读法：第 24 条第 1 款要求「履行本法第十八条规定的程序」，故交付方式随第 18 条第（九）项
的缺席程序调整——见证人受领或留置，当事人份额由行政机关留存。该读法不是原文表述。 -/
@[legal_model] def systematicComplete (s : Scene) : Bool :=
  s.documentsMade && s.deliveredOnSpot &&
    match s.attendance with
    | .present => s.deliveredToParty && s.copiesToParty = 1 && s.copiesToAgency = 1
    | .absent => !s.deliveredToParty && s.copiesToParty = 0 && s.copiesToAgency = 2

@[legal_model] def literalModel : LegalModel (Scene → Bool) :=
  ⟨{ source := art24p1
     methods := [.literal]
     supporting := [⟨art24p3, .relatedProvision, "第 3 款要求清单由当事人和行政机关分别保存。"⟩]
     conclusion := "第 24 条第 1 款的「当场交付」对象是当事人，第 3 款要求当事人保存一份清单；两者都以当事人在场受领为前提。"
     scopeNote := "只记录字面读法下的完成条件，不判断该读法是否为有权解释，也不判断个案交付是否已经发生。"
     assumptions := ["「交付当事人」以当事人到场受领为必要条件；条文未另设替代受领人。"]
     externalFacts := ["是否制作决定书和清单、实际交付对象、双方各自保存的份数。"] },
   literalComplete⟩

@[legal_model] def systematicModel : LegalModel (Scene → Bool) :=
  ⟨{ source := art24p1
     methods := [.systematic]
     supporting := [⟨art18p9, .relatedProvision, "第 24 条第 1 款要求履行第 18 条程序，第（九）项已预设当事人不到场。"⟩,
       ⟨art24p3, .relatedProvision, "第 3 款只分配保存主体，未指定受领方式。"⟩,
       ⟨⟨⟨.registered "cn_04_057", "2012-01-01", ArticleId.ordinary 31, "1"⟩,
          "依照法律规定冻结存款、汇款的，作出决定的行政机关应当在三日内向当事人交付冻结决定书。"⟩,
         .relatedProvision, "冻结章同类交付写「三日内」，与查封章的「当场」不同，仅作对照。"⟩]
     conclusion := "将「交付」与第 18 条第（九）项的缺席程序一并理解时，见证人受领或留置可满足当场交付，当事人份额由行政机关留存。"
     scopeNote := "该读法为体系解释候选，条文本身未写见证人受领或留置，不得当作原文规则；不判断其是否为有权解释。"
     externalFacts := ["是否制作决定书和清单、实际交付对象、双方各自保存的份数。"] },
   systematicComplete⟩

/-! ## 四、死锁与读法分歧 -/

/-- 当事人不到场且第 18 条程序合规时，第 24 条字面读法下的完成条件不可能成立。
这是本专题的核心命题：两项要求在同一场景上不可同时满足。防误报；不作为缺陷入库；待法学复核。 -/
theorem absent_literal_deadlock (s : Scene)
    (h18 : art18Compliant s = true) (ha : s.attendance = .absent) :
    literalComplete s = false := by
  obtain ⟨_, _⟩ := art18_absent_witness s h18 ha
  unfold literalComplete
  simp [ha]

/-- 全称形式：不存在同时满足第 18 条合规、当事人不到场与第 24 条字面完成的现场。
防误报；不作为缺陷入库；待法学复核。 -/
theorem no_absent_literal_completion :
    ¬ ∃ s : Scene, art18Compliant s = true ∧ s.attendance = .absent ∧
      literalComplete s = true := by
  rintro ⟨s, h18, ha, hlit⟩
  have := absent_literal_deadlock s h18 ha
  rw [hlit] at this
  exact Bool.noConfusion this

/-- 体系读法下同一场景可以完成：见证人受领、行政机关留存两份清单。 -/
@[legal_auxiliary "构造见证受领的合成场景，仅供两读法分歧的见证使用"]
def witnessScene : Scene :=
  ⟨.absent, true, true, true, true, true, false, false, true, true, false, 0, 2⟩

/-- 当事人到场时字面读法可以完成，排除「字面读法本就不可满足」的空真解释。
防误报；不作为缺陷入库；待法学复核。 -/
theorem literal_satisfiable_when_present :
    ∃ s : Scene, s.attendance = .present ∧ art18Compliant s = true ∧
      literalComplete s = true :=
  ⟨⟨.present, true, false, false, true, true, true, false, true, true, true, 1, 1⟩,
    rfl, by decide, by decide⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem witness_scene_completes :
    art18Compliant witnessScene = true ∧ witnessScene.attendance = .absent ∧
      systematicComplete witnessScene = true ∧ literalComplete witnessScene = false := by
  decide

/-- 两种读法在「当事人不到场且第 18 条合规」的适用域上给出相反结果。
防误报；不作为缺陷入库；待法学复核。 -/
theorem readings_disagree_on_absence :
    DisagreeOn (fun s : Scene => art18Compliant s = true ∧ s.attendance = .absent)
      (fun s => literalComplete s = true) (fun s => systematicComplete s = true) := by
  refine ⟨witnessScene, ⟨by decide, rfl⟩, Or.inr ⟨by decide, by decide⟩⟩

/-- 当事人到场时两种读法一致，分歧只出现在缺席分支。防误报；不作为缺陷入库；待法学复核。 -/
theorem readings_agree_when_present (s : Scene) (hp : s.attendance = .present) :
    literalComplete s = systematicComplete s := by
  unfold literalComplete systematicComplete
  rw [hp]
  simp [Bool.and_assoc]

/-- 候选修法：把第 24 条的受领人扩至见证人、并允许行政机关留存当事人份额后，
缺席场景在第 18 条合规时即可完成，两种读法不再分歧。防误报；不作为缺陷入库；待法学复核。 -/
theorem patch_removes_deadlock (s : Scene)
    (h18 : art18Compliant s = true) (ha : s.attendance = .absent)
    (hm : s.documentsMade = true)
    (ho : s.deliveredOnSpot = true) (hd : s.deliveredToParty = false)
    (hc : s.copiesToParty = 0 ∧ s.copiesToAgency = 2) :
    systematicComplete s = true := by
  obtain ⟨_, _⟩ := art18_absent_witness s h18 ha
  unfold systematicComplete
  rw [ha, hm]
  simp [ho, hd, hc.1, hc.2]

/-! ## 五、并列解释候选（均不进入现行规则集） -/

@[legal_model] def literalCandidate : Candidate Scene where
  id := "enforcement-24-literal-party-delivery"
  provisionId := "cn_04_057#art24p1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国行政强制法第 24 条第 1 款"
             effectiveDate := some 20120101
             scopeNote := "按原文将交付对象限定为当事人。" }
  status := .unverified
  applies := fun s => s.attendance = .absent
  holds := fun s => literalComplete s = true

@[legal_model] def systematicCandidate : Candidate Scene where
  id := "enforcement-24-witness-delivery"
  provisionId := "cn_04_057#art24p1"
  methods := [.systematic]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "以第 18 条第（九）项缺席程序衔接第 24 条交付的待复核假设"
             effectiveDate := some 20120101
             scopeNote := "见证人受领与留置均非原文用语，属体系解释候选。" }
  status := .unverified
  applies := fun s => s.attendance = .absent
  holds := fun s => systematicComplete s = true

@[legal_model] def deliveryCandidates (_ : Unit) : List (Candidate Scene) :=
  [literalCandidate, systematicCandidate]

@[legal_model] def deliveryCandidatesModel :
    LegalModel (Unit → List (Candidate Scene)) :=
  ⟨{ source := art24p1
     methods := [.literal, .systematic]
     supporting := [⟨art18p9, .relatedProvision, "第（九）项明文预设当事人不到场。"⟩,
       ⟨art24p3, .relatedProvision, "第 3 款的清单保存主体。"⟩]
     conclusion := "就当事人不到场时的交付方式并列字面读法与体系读法两项候选，二者在同一场景给出相反结果。"
     scopeNote := "候选解释均不进入现行规则集，不擅自定性为立法瑕疵、解释空白或有意留白。"
     externalFacts := ["到场状态、交付对象、清单份数分配。"] },
   deliveryCandidates⟩

/-- 两项候选均不进入现行规则集。防误报；不作为缺陷入库；待法学复核。 -/
theorem candidates_pending :
    (deliveryCandidatesModel.expected ()).all (fun c => c.status = .unverified) = true ∧
    literalCandidate.isCurrent = false ∧ systematicCandidate.isCurrent = false := by
  simp [deliveryCandidatesModel, deliveryCandidates, literalCandidate, systematicCandidate,
    Candidate.isCurrent, CandidateStatus.inCurrentRuleSet]

end CnLaw.Semantics.EnforcementSeizureDelivery
