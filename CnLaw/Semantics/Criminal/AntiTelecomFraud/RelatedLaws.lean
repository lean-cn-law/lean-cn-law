import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Edition
import CnLaw.Kernel.TimePeriod

/-!
# 《中华人民共和国反电信网络诈骗法》第四十九条：相关法律的适用

现行《中华人民共和国反电信网络诈骗法》（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）第四十九条：

反电信网络诈骗工作涉及的有关管理和责任制度，本法没有规定的，适用《中华人民共和国网络安全法》、《中华人民共和国个人信息保护法》、《中华人民共和国反洗钱法》等相关法律规定。

在本法适用的前提下，先从反诈事项和规范缺口推出补充适用的要求。
各候选目标另按事项、法名标识、版别键、条号和日期逐一核对。本条不证明其他法律的实体要件。
候选版别与日期范围由外部提供。测试用的反洗钱法两个条号仅作检索输入，不在此登记该法的版本或规则。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.AntiTelecomFraud.RelatedLaws

open CnLaw CnLaw.Organization

@[legal_model] structure RelatedLawsFacts where
  /-- 事项涉及反电信网络诈骗工作中的有关管理和责任制度。 -/
  involvesManagementAndLiabilitySystem : FactStatus
  /-- 本法对同一事项没有规定。 -/
  notProvidedByThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art49RelatedLaws :
    LegalModel (RelatedLawsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 49 "1"
       "反电信网络诈骗工作涉及的有关管理和责任制度，本法没有规定的，适用《中华人民共和国网络安全法》、《中华人民共和国个人信息保护法》、《中华人民共和国反洗钱法》等相关法律规定。"
     methods := [.literal]
     conclusion := "反电信网络诈骗工作涉及的有关管理和责任制度，本法没有规定的，应启动补充适用。"
     scopeNote := "仅判断第四十九条的转致条件。否定不排除其他法律有独立的适用根据。"
     externalFacts := ["事项性质与本法对该事项是否存在规定。"] },
   fun f => f.involvesManagementAndLiabilitySystem.and f.notProvidedByThisLaw⟩

theorem art49_related_laws_iff (f : RelatedLawsFacts) :
    art49RelatedLaws.expected f = .established ↔
      f.involvesManagementAndLiabilitySystem = .established ∧
      f.notProvidedByThisLaw = .established := by
  unfold art49RelatedLaws
  simp only [FactStatus.and_eq_established_iff]

theorem art49_related_laws_negated_iff (f : RelatedLawsFacts) :
    art49RelatedLaws.expected f = .negated ↔
      f.involvesManagementAndLiabilitySystem = .negated ∨
      f.notProvidedByThisLaw = .negated := by
  unfold art49RelatedLaws
  simp only [FactStatus.and_eq_negated_iff]

theorem art49_related_laws_edges :
    art49RelatedLaws.expected ⟨.established, .established⟩ = .established ∧
    art49RelatedLaws.expected ⟨.established, .negated⟩ = .negated ∧
    art49RelatedLaws.expected ⟨.negated, .established⟩ = .negated ∧
    art49RelatedLaws.expected ⟨.established, .undetermined⟩ = .undetermined ∧
    art49RelatedLaws.expected ⟨.undetermined, .established⟩ = .undetermined ∧
    art49RelatedLaws.expected ⟨.undetermined, .negated⟩ = .negated ∧
    art49RelatedLaws.expected ⟨.negated, .undetermined⟩ = .negated ∧
    art49RelatedLaws.expected ⟨.undetermined, .undetermined⟩ = .undetermined ∧
    art49RelatedLaws.expected ⟨.negated, .negated⟩ = .negated := by decide

/-! ## 逐个记录候选目标，由外部提供相关性与版本证据 -/

@[legal_model] structure RelatedTarget where
  matter : String
  edition : Edition.Reference
  article : ArticleId
  /-- 以外部核对的目标条文效力期间为准，截止日不包含在内。 -/
  firstDay : TimePeriod.Ymd
  stop : Option (TimePeriod.Ymd × TemporalValidity.EndReason)
  /-- 对该事项、该条款的相关性已有何种证据，不预判最终适用。 -/
  relevantToMatter : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure ReferralQuery where
  matter : String
  day : TimePeriod.Ymd
  facts : RelatedLawsFacts
  target : Option RelatedTarget
  deriving DecidableEq, Repr

@[legal_auxiliary "校验查询字段并复用内核的半开效力期间，缺失或无效记录保留待核"]
def targetAt (q : ReferralQuery) : FactStatus :=
  match q.target with
  | none => .undetermined
  | some t =>
    let w : TemporalValidity.ProvisionWindow :=
      { scope := .provision t.edition.key t.article []
        begins := t.firstDay.toDay
        ending := t.stop.map (Prod.map TimePeriod.Ymd.toDay id) }
    if q.matter.toList.all Char.isWhitespace || t.matter.toList.all Char.isWhitespace ||
       t.edition.key.toList.all Char.isWhitespace || t.edition.instrument.toList.all Char.isWhitespace ||
       t.article.base == 0 || !q.day.valid || !t.firstDay.valid ||
       t.stop.any (fun x => !x.1.valid) || !w.validInterval then .undetermined
    else if q.matter != t.matter || w.statusAt q.day.toDay != .inForce then .negated
    else t.relevantToMatter

@[legal_model] def art49CandidateForReview :
    LegalModel (ReferralQuery → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_004", "2022-09-02"⟩ 49 "1"
       "反电信网络诈骗工作涉及的有关管理和责任制度，本法没有规定的，适用《中华人民共和国网络安全法》、《中华人民共和国个人信息保护法》、《中华人民共和国反洗钱法》等相关法律规定。"
     methods := [.literal]
     conclusion := "转致条件成立，候选条文与事项对应、查询日在所给期间内且相关性已证实，才将该候选交给后续实体核验。"
     scopeNote := "条件核对限本法适用期间内的事项。无候选时保留待核。可以对多项候选分别查询，任何一项都不能代替过渡规则与实体要件判断。"
     assumptions := ["检索按输入的条文期间核对起日与不含当日的止日，不自行确认文本真伪或法条是否存在。"]
     externalFacts := ["外部核对事项、条文位置、版本依据、期间、相关性及本法适用前提。"] },
   fun f => (art49RelatedLaws.expected f.facts).and (targetAt f)⟩

theorem art49_candidate_iff (f : ReferralQuery) :
    art49CandidateForReview.expected f = .established ↔
      art49RelatedLaws.expected f.facts = .established ∧ targetAt f = .established := by
  unfold art49CandidateForReview
  simp only [FactStatus.and_eq_established_iff]

theorem art49_candidate_negated_iff (f : ReferralQuery) :
    art49CandidateForReview.expected f = .negated ↔
      art49RelatedLaws.expected f.facts = .negated ∨ targetAt f = .negated := by
  unfold art49CandidateForReview
  simp only [FactStatus.and_eq_negated_iff]

theorem art49_gap_without_target (q : ReferralQuery)
    (a : q.facts.involvesManagementAndLiabilitySystem = .established)
    (b : q.facts.notProvidedByThisLaw = .established) (h : q.target = none) :
    art49RelatedLaws.expected q.facts = .established ∧
    art49CandidateForReview.expected q = .undetermined := by
  have trigger := (art49_related_laws_iff q.facts).mpr ⟨a, b⟩
  refine ⟨trigger, ?_⟩
  change (art49RelatedLaws.expected q.facts).and (targetAt q) = _
  rw [trigger]
  simp [targetAt, h, FactStatus.and]

theorem art49_no_gap (q : ReferralQuery) (h : q.facts.notProvidedByThisLaw = .negated) :
    art49RelatedLaws.expected q.facts = .negated ∧
    art49CandidateForReview.expected q = .negated := by
  have absent := (art49_related_laws_negated_iff q.facts).mpr (.inr h)
  exact ⟨absent, (art49_candidate_negated_iff q).mpr (.inl absent)⟩

-- 对照两个外部候选。假设本法对待查事项存在缺口，不在这里认定真实案件存在该缺口。
theorem art49_candidate_edges :
    let m := "金融机构客户身份核验"
    let old : RelatedTarget :=
      ⟨m, ⟨"反洗钱法", "2006-10-31"⟩, 16, ⟨2007, 1, 1⟩,
        some (⟨2025, 1, 1⟩, .superseded), .established⟩
    let current : RelatedTarget :=
      ⟨m, ⟨"反洗钱法", "2024-11-08"⟩, 28, ⟨2025, 1, 1⟩, none, .established⟩
    let prior : ReferralQuery := ⟨m, ⟨2024, 12, 31⟩, ⟨.established, .established⟩, some old⟩
    let next := { prior with day := ⟨2025, 1, 1⟩ }
    art49CandidateForReview.expected prior = .established ∧
    art49CandidateForReview.expected { prior with target := some current } = .negated ∧
    art49CandidateForReview.expected next = .negated ∧
    art49CandidateForReview.expected { next with target := some current } = .established ∧
    art49CandidateForReview.expected { next with target := none } = .undetermined ∧
    art49CandidateForReview.expected { prior with day := ⟨2024, 2, 30⟩ } = .undetermined ∧
    art49CandidateForReview.expected { prior with matter := "个人信息处理" } = .negated ∧
    art49CandidateForReview.expected { prior with facts := ⟨.established, .negated⟩ } = .negated := by decide

theorem art49_record_edges :
    let t : RelatedTarget := ⟨"M", ⟨"L", "v"⟩, 1, ⟨2024, 1, 1⟩, none, .established⟩
    let q : ReferralQuery := ⟨"M", ⟨2024, 9, 1⟩, ⟨.established, .established⟩, some t⟩
    let check := fun (x : RelatedTarget) => art49CandidateForReview.expected { q with target := some x }
    check t = .established ∧
    art49CandidateForReview.expected { q with matter := " " } = .undetermined ∧
    check { t with matter := "" } = .undetermined ∧
    check { t with edition := ⟨"L", ""⟩ } = .undetermined ∧
    check { t with edition := ⟨"", "v"⟩ } = .undetermined ∧
    check { t with article := 0 } = .undetermined ∧
    check { t with firstDay := ⟨2024, 2, 31⟩ } = .undetermined ∧
    check { t with stop := some (⟨2024, 13, 1⟩, .superseded) } = .undetermined ∧
    check { t with stop := some (⟨2024, 1, 1⟩, .superseded) } = .undetermined ∧
    check { t with relevantToMatter := .negated } = .negated ∧
    check { t with relevantToMatter := .undetermined } = .undetermined := by decide

example :
    [art49RelatedLaws.reading.source,
     art49CandidateForReview.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(49, "1"), (49, "1")] := rfl

end CnLaw.Semantics.AntiTelecomFraud.RelatedLaws
