import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国集会游行示威法》第二十八条：违反治安管理与未申请、未按许可进行的处罚

现行《中华人民共和国集会游行示威法》（`cn_02_015`，2009-08-27 修正并施行）第二十八条：

举行集会、游行、示威，有违反治安管理行为的，依照治安管理处罚法有关规定予以处罚。

举行集会、游行、示威，有下列情形之一的，公安机关可以对其负责人和直接责任人员处以警告或者十五日以下拘留：

（一）未依照本法规定申请或者申请未获许可的；

（二）未按照主管机关许可的目的、方式、标语、口号、起止时间、地点、路线进行，不听制止的。

本模块分款核验第28条：
- 第1款：举行集会、游行、示威 ∧ 有违反治安管理行为 ∧ 依照治安管理处罚法有关规定予以处罚 → 第1款要求成立。
- 第2款：举行集会、游行、示威 ∧ （未依照本法申请或者申请未获许可 ∨ 未按许可目的、方式、标语、口号、起止时间、地点、路线进行且不听制止）∧ 拘留天数不超过十五日（`detentionDays ≤ 15`）∧ 公安机关对负责人和直接责任人员处以警告或者拘留 → 第2款要求成立。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties

open CnLaw CnLaw.Organization

@[legal_source] def paragraph1Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 28, "1"⟩
  quotation := "举行集会、游行、示威，有违反治安管理行为的，依照治安管理处罚法有关规定予以处罚。"

@[legal_source] def paragraph2Text : LawSource.SourceText where
  provision := ⟨.registered "cn_02_015", "2009-08-27", 28, "2"⟩
  quotation := "举行集会、游行、示威，有下列情形之一的，公安机关可以对其负责人和直接责任人员处以警告或者十五日以下拘留：\n（一）未依照本法规定申请或者申请未获许可的；\n（二）未按照主管机关许可的目的、方式、标语、口号、起止时间、地点、路线进行，不听制止的。"

@[legal_model] structure PublicOrderPenaltyFacts where
  /-- 举行集会、游行、示威。 -/
  holdsAssemblyProcessionDemonstration : FactStatus
  /-- 有违反治安管理行为。 -/
  commitsPublicOrderViolation : FactStatus
  /-- 依照治安管理处罚法有关规定予以处罚。 -/
  punishedPerPublicSecurityAdministrationPenaltiesLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28PublicOrderPenalty :
    LegalModel (PublicOrderPenaltyFacts → FactStatus) :=
  ⟨{ source := paragraph1Text, methods := [.literal]
     conclusion := "举行集会、游行、示威 ∧ 有违反治安管理行为 ∧ 依照治安管理处罚法有关规定予以处罚的，第28条第1款要求成立；三要件之一不成立的不成立。"
     scopeNote := "只核第28条第1款三要件：举行活动、违反治安管理行为及依法处罚的认定由外部事实或有权解释核定。"
     externalFacts := ["是否举行集会、游行、示威，是否有违反治安管理行为，是否依照治安管理处罚法有关规定予以处罚。"] },
   fun f =>
     (f.holdsAssemblyProcessionDemonstration.and
        f.commitsPublicOrderViolation).and
        f.punishedPerPublicSecurityAdministrationPenaltiesLaw⟩

theorem art28_public_order_penalty_iff (f : PublicOrderPenaltyFacts) :
    art28PublicOrderPenalty.expected f = .established ↔
      (f.holdsAssemblyProcessionDemonstration = .established ∧
        f.commitsPublicOrderViolation = .established ∧
        f.punishedPerPublicSecurityAdministrationPenaltiesLaw = .established) := by
  unfold art28PublicOrderPenalty
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art28_public_order_penalty_negated_iff (f : PublicOrderPenaltyFacts) :
    art28PublicOrderPenalty.expected f = .negated ↔
      (f.holdsAssemblyProcessionDemonstration = .negated ∨
        f.commitsPublicOrderViolation = .negated ∨
        f.punishedPerPublicSecurityAdministrationPenaltiesLaw = .negated) := by
  unfold art28PublicOrderPenalty
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art28_public_order_penalty_edges :
    art28PublicOrderPenalty.expected ⟨.established, .established, .established⟩ = .established ∧
    art28PublicOrderPenalty.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art28PublicOrderPenalty.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art28PublicOrderPenalty.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art28PublicOrderPenalty.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure PermitPenaltyFacts where
  /-- 举行集会、游行、示威。 -/
  holdsAssemblyProcessionDemonstration : FactStatus
  /-- 第(一)项：未依照本法规定申请或者申请未获许可。 -/
  noApplicationOrPermissionDenied : FactStatus
  /-- 第(二)项：未按照主管机关许可的目的、方式、标语、口号、起止时间、地点、路线进行，不听制止。 -/
  deviatesFromPermittedTermsAndIgnoresStop : FactStatus
  /-- 拘留天数（自然日，精确整数）。 -/
  detentionDays : Nat
  /-- 公安机关对负责人和直接责任人员处以警告或者拘留。 -/
  imposesWarningOrDetentionOnResponsiblePersons : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28PermitPenalty :
    LegalModel (PermitPenaltyFacts → FactStatus) :=
  ⟨{ source := paragraph2Text, methods := [.literal]
     conclusion := "举行集会、游行、示威 ∧ （未依照本法申请或者申请未获许可 ∨ 未按许可目的、方式、标语、口号、起止时间、地点、路线进行且不听制止）∧ 拘留不超过十五日（detentionDays ≤ 15）∧ 公安机关对负责人和直接责任人员处以警告或者拘留的，第28条第2款要求成立；否则不成立。"
     scopeNote := "只核第28条第2款：两种情形、负责人和直接责任人员及警告或拘留的认定由外部事实或有权解释核定；十五日上限以精确整数天数表达；“可以处以”为裁量性规范，由输入事实标明是否处罚。"
     externalFacts := ["是否举行集会、游行、示威，是否未申请或者申请未获许可，是否未按许可内容进行且不听制止，拘留天数为几日，公安机关是否对负责人和直接责任人员处以警告或者拘留。"] },
   fun f =>
     (f.holdsAssemblyProcessionDemonstration.and
        (((f.noApplicationOrPermissionDenied.or
           f.deviatesFromPermittedTermsAndIgnoresStop).and
          (FactStatus.ofBool (decide (f.detentionDays ≤ 15)))))).and
        f.imposesWarningOrDetentionOnResponsiblePersons⟩

theorem art28_permit_penalty_iff (f : PermitPenaltyFacts) :
    art28PermitPenalty.expected f = .established ↔
      (f.holdsAssemblyProcessionDemonstration = .established ∧
        (f.noApplicationOrPermissionDenied = .established ∨
          f.deviatesFromPermittedTermsAndIgnoresStop = .established) ∧
        f.detentionDays ≤ 15 ∧
        f.imposesWarningOrDetentionOnResponsiblePersons = .established) := by
  unfold art28PermitPenalty
  by_cases h : f.detentionDays ≤ 15 <;>
    simp [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
      FactStatus.ofBool, h] <;>
    grind

theorem art28_permit_penalty_negated_iff (f : PermitPenaltyFacts) :
    art28PermitPenalty.expected f = .negated ↔
      (f.holdsAssemblyProcessionDemonstration = .negated ∨
        (f.noApplicationOrPermissionDenied = .negated ∧
          f.deviatesFromPermittedTermsAndIgnoresStop = .negated) ∨
        ¬ f.detentionDays ≤ 15 ∨
        f.imposesWarningOrDetentionOnResponsiblePersons = .negated) := by
  unfold art28PermitPenalty
  by_cases h : f.detentionDays ≤ 15 <;>
    simp [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
      FactStatus.ofBool, h] <;>
    grind

theorem art28_permit_penalty_edges :
    art28PermitPenalty.expected ⟨.established, .established, .negated, 15, .established⟩ = .established ∧
    art28PermitPenalty.expected ⟨.established, .negated, .established, 15, .established⟩ = .established ∧
    art28PermitPenalty.expected ⟨.established, .established, .negated, 16, .established⟩ = .negated ∧
    art28PermitPenalty.expected ⟨.established, .negated, .negated, 0, .established⟩ = .negated ∧
    art28PermitPenalty.expected ⟨.established, .established, .negated, 1, .negated⟩ = .negated ∧
    art28PermitPenalty.expected ⟨.undetermined, .established, .negated, 15, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28PublicOrderPenalty.reading.source.provision.article.base,
        art28PublicOrderPenalty.reading.source.provision.paragraph),
     (art28PermitPenalty.reading.source.provision.article.base,
        art28PermitPenalty.reading.source.provision.paragraph)] =
      [(28, "1"), (28, "2")] := rfl

end CnLaw.Semantics.Constitutional.Assembly.PublicOrderAndPermitPenalties
