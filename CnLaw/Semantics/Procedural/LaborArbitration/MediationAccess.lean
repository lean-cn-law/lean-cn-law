import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国劳动争议调解仲裁法》调解、仲裁入口与证据
2007-12-29通过，2008-05-01施行。第5、14至16条查申请依据，第29条查受理阶段，
第6、39条对照用人单位举证义务和仲裁庭指定期限。每次限同一劳动争议、同一事项。
https://chinajob.mohrss.gov.cn/c/2022-07-15/356212.shtml
办案规则（2017-07-01施行）https://chinajob.mohrss.gov.cn/h5/c/2022-07-15/356204.shtml
只判各引句的条件。期间输入已核定的计入日数，起算、顺延和截止时点在外部处理。
-/

namespace CnLaw.Semantics.LaborArbitration.MediationAccess
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取成立的逻辑展开"]
private theorem either_pos (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 已收到申请。输入截至观察时已经完整经过的计期日数，及期内截至观察时未达成协议的事实。 -/
@[legal_model] def elapsedGround : LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 14) "3"
       "自劳动争议调解组织收到调解申请之日起十五日内未达成调解协议的，当事人可以依法申请仲裁。"
     methods := [.literal]
     conclusion := "第十五日届满才满足时间条件。查截至期满是否未达成协议。"
     scopeNote := "只查届满事由，不处理事后另达成协议的效力。"
     externalFacts := ["调解组织收件后已届满的计期日数、期内截至观察时未达成协议。"] },
   fun days noDeal => (match days with
     | none => FactStatus.undetermined
     | some n => FactStatus.ofBool (decide (15 ≤ n))).and noDeal⟩

theorem elapsed_iff (d : Option Nat) (a : FactStatus) :
    elapsedGround.expected d a = .established ↔
      (∃ n, d = some n ∧ 15 ≤ n) ∧ a = .established := by
  cases d with
  | none => simp [elapsedGround, FactStatus.and_eq_established_iff]
  | some n => by_cases h : 15 ≤ n <;> simp [elapsedGround, FactStatus.and_eq_established_iff,
      h, FactStatus.ofBool]

theorem fifteen_days (a : FactStatus) :
    elapsedGround.expected (some 14) a = .negated ∧
    elapsedGround.expected (some 15) a = a ∧ elapsedGround.expected (some 16) a = a ∧
    elapsedGround.expected none a = FactStatus.undetermined.and a := by
  cases a <;> decide

/-- 第5条前两种仲裁事由可独立成立，第三种另查第15条。 -/
@[legal_model] def directGround : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 5) "1"
       "不愿调解、调解不成或者达成调解协议后不履行的，可以向劳动争议仲裁委员会申请仲裁"
     methods := [.literal]
     conclusion := "不愿调解和调解不成各自足以支持当事人申请仲裁。"
     scopeNote := "仅查前两项，不据此认定已受理。"
     externalFacts := ["当事人不愿调解、调解已经失败分别核定。"] },
   fun unwilling failed => unwilling.or failed⟩

theorem direct_iff (u f : FactStatus) :
    directGround.expected u f = .established ↔ u = .established ∨ f = .established :=
  either_pos u f

/-- 在已经申请调解但提前失败的情形，不能把十五日当成统一等待期。 -/
theorem early_failure (d : Nat) (h : d < 15) (u : FactStatus) :
    directGround.expected u .established = .established ∧
    elapsedGround.expected (some d) .established = .negated := by
  refine ⟨(direct_iff _ _).mpr (.inr rfl), ?_⟩
  simp [elapsedGround, Nat.not_le.mpr h, FactStatus.ofBool]
  <;> rfl

/-- 每方分别核定签名和盖章，不要求双方采用同一方式。 -/
@[legal_model] structure Endorsement where
  signed : FactStatus
  sealed : FactStatus

@[legal_model] def effectiveForm :
    LegalModel (Endorsement → Endorsement → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 14) "2"
       "调解协议书由双方当事人签名或者盖章，经调解员签名并加盖调解组织印章后生效，对双方当事人具有约束力，当事人应当履行。"
     methods := [.literal]
     conclusion := "每方可签名或盖章，调解员签名与调解组织印章则须兼具。"
     scopeNote := "已达成并制作的协议书，仅检查生效形式，不推断内容合法性。"
     externalFacts := ["双方各自签章、调解员签名、调解组织印章。"] },
   fun w e mediator stamp => ((w.signed.or w.sealed).and (e.signed.or e.sealed)).and
     (mediator.and stamp)⟩

theorem form_iff (w e : Endorsement) (m s : FactStatus) :
    effectiveForm.expected w e m s = .established ↔
      ((w.signed = .established ∨ w.sealed = .established) ∧
       (e.signed = .established ∨ e.sealed = .established)) ∧
      m = .established ∧ s = .established := by
  simp only [effectiveForm, FactStatus.and_eq_established_iff, either_pos]

theorem mixed_signatures (s : FactStatus) :
    effectiveForm.expected ⟨.established, .negated⟩ ⟨.negated, .established⟩ .established s = s := by
  cases s <;> rfl

/-- 对申请人的相对方所负的一项协议义务，检查约定期限届满和期内未履行。 -/
@[legal_model] def defaultGround : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 15) "1"
       "达成调解协议后，一方当事人在协议约定期限内不履行调解协议的，另一方当事人可以依法申请仲裁。"
     methods := [.literal, .systematic]
     supporting := [⟨effectiveForm.reading.source, .relatedProvision, "履行义务以协议约束力为基础。"⟩]
     conclusion := "另一方申请仲裁须查约定期限已届及义务方期内未履行。"
     scopeNote := "协议约束力不足以确认时留待复核，不据形式欠缺排除其他请求。"
     externalFacts := ["已达成协议对该义务的约束力、约定期限是否已届、相对方期内未履行。"] },
   fun binding due unpaid =>
     if binding = .established then due.and unpaid else .undetermined⟩

theorem default_iff (b d u : FactStatus) :
    defaultGround.expected b d u = .established ↔
      b = .established ∧ d = .established ∧ u = .established := by
  cases b <;> simp [defaultGround, FactStatus.and_eq_established_iff]

theorem binding_pending (b d u : FactStatus) (h : b ≠ .established) :
    defaultGround.expected b d u = .undetermined := by simp [defaultGround, h]

/-- 第16条列举的支付事项，限协议所涉给付。 -/
@[legal_model, legal_non_action] inductive Payment where
  | arrears -- 拖欠劳动报酬
  | medical -- 工伤医疗费
  | compensation -- 经济补偿
  | damages -- 赔偿金
  deriving DecidableEq

@[legal_model] def paymentKinds : LegalModel (List Payment) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 16) "1"
       "拖欠劳动报酬、工伤医疗费、经济补偿或者赔偿金"
     methods := [.literal]
     conclusion := "任一所列事项均可进入本条申请条件的审查。"
     scopeNote := "仅此条的给付类型。" },
   [.arrears, .medical, .compensation, .damages]⟩

@[legal_model] def paymentTerms : LegalModel.EnumerationMapping paymentKinds :=
  { entries := [("拖欠劳动报酬", [.arrears]), ("工伤医疗费", [.medical]),
                ("经济补偿", [.compensation]), ("赔偿金", [.damages])] }

/-- 对每种给付核定本项是否属于该种。均否表示其他事项。 -/
@[legal_model] def orderGround :
    LegalModel (FactStatus → (Payment → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 16) "1"
       "因支付拖欠劳动报酬、工伤医疗费、经济补偿或者赔偿金事项达成调解协议，用人单位在协议约定期限内不履行的，劳动者可以持调解协议书依法向人民法院申请支付令。"
     methods := [.literal, .systematic]
     supporting := [⟨defaultGround.reading.source, .relatedProvision, "相对方固定为用人单位，沿用同一履行事实。"⟩]
     conclusion := "劳动者须持协议书，事项在列且用人单位在约定期限内未履行。"
     scopeNote := "只查劳动者申请的特别根据，不判断法院发令或督促程序的其他条件。"
     externalFacts := ["申请人为劳动者且相对方为用人单位、事项分类、协议约束力、期限届满、单位期内未履行、劳动者持协议书。"] },
   fun workerAgainstEmployer kind binding due unpaid document =>
     let listed := paymentKinds.expected.foldr (fun k acc => (kind k).or acc) .negated
     if workerAgainstEmployer = .established then
       (defaultGround.expected binding due unpaid).and (listed.and document)
     else .undetermined⟩

theorem order_iff (actor : FactStatus) (k : Payment → FactStatus) (b d u p : FactStatus) :
    orderGround.expected actor k b d u p = .established ↔
      actor = .established ∧ (b = .established ∧ d = .established ∧ u = .established) ∧
      (k .arrears = .established ∨ k .medical = .established ∨
       k .compensation = .established ∨ k .damages = .established) ∧ p = .established := by
  cases actor <;> simp [orderGround, paymentKinds, FactStatus.and_eq_established_iff, default_iff, either_pos]

theorem party_pending (actor : FactStatus) (k : Payment → FactStatus) (b d u p : FactStatus)
    (h : actor ≠ .established) :
    orderGround.expected actor k b d u p = .undetermined := by simp [orderGround, h]

theorem document_matters (k : Payment → FactStatus) (h : k .arrears = .established) :
    defaultGround.expected .established .established .established = .established ∧
    ∀ p, orderGround.expected .established k .established .established .established p = p := by
  refine ⟨rfl, fun p => ?_⟩
  simp only [orderGround, paymentKinds, List.foldr_cons, h]
  cases p <;> rfl

/-- 仅查申请人起诉的两项依据。未决定与已拒收同时为真，须先核实记录。 -/
@[legal_model] def suitGround :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 29) "1"
       "劳动争议仲裁委员会收到仲裁申请之日起五日内，认为符合受理条件的，应当受理，并通知申请人；认为不符合受理条件的，应当书面通知申请人不予受理，并说明理由。对劳动争议仲裁委员会不予受理或者逾期未作出决定的，申请人可以就该劳动争议事项向人民法院提起诉讼。"
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "labor_arbitration_case_rules",
       "2017-07-01", .ordinary 80, "1"⟩,
       "本规则规定的“三日”、“五日”、“十日”指工作日，“十五日”、“四十五日”指自然日。"⟩,
       .companionNorm, "按办案规则第30、31条办理时，五日按工作日计。"⟩]
     conclusion := "不予受理无需再等待。未作决定须过第五个工作日的截止时点。"
     scopeNote := "仅查同一事项的起诉事由，不判断通知合规、法院受理或管辖指引。"
     externalFacts := ["按办案规则核定收件后已完整届满的工作日数、不予受理、尚未决定。"] },
   fun days refused waiting =>
     if refused = .established ∧ waiting = .established then .undetermined
     else refused.or (waiting.and (match days with
       | none => .undetermined
       | some n => .ofBool (decide (5 ≤ n))))⟩

theorem suit_iff (d : Option Nat) (r w : FactStatus) :
    suitGround.expected d r w = .established ↔
      ¬ (r = .established ∧ w = .established) ∧
      (r = .established ∨ (w = .established ∧ ∃ n, d = some n ∧ 5 ≤ n)) := by
  by_cases h : r = .established ∧ w = .established
  · simp [suitGround, h]
  cases d with
  | none => simp [suitGround, h, either_pos, FactStatus.and_eq_established_iff]
  | some n => by_cases hn : 5 ≤ n <;>
      simp [suitGround, h, either_pos, FactStatus.and_eq_established_iff, hn, FactStatus.ofBool]

theorem waiting_boundary (w : FactStatus) :
    suitGround.expected (some 4) .negated w = .negated ∧
    suitGround.expected (some 5) .negated w = w ∧
    suitGround.expected (some 6) .negated w = w ∧
    suitGround.expected none .negated w = w.and .undetermined := by
  cases w <;> decide

theorem unknown_days (r w : FactStatus) :
    suitGround.expected none r w = .undetermined ↔
      r = .undetermined ∨ (r = .negated ∧ w ≠ .negated) ∨
        (r = .established ∧ w = .established) := by
  cases r <;> cases w <;> decide

theorem refusal_and_conflict (d : Option Nat) :
    suitGround.expected d .established .negated = .established ∧
    suitGround.expected d .established .established = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第6条后两分句。分别返回单位提供义务与不提供的不利后果。 -/
@[legal_model] def employerEvidence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 6) "1"
       "与争议事项有关的证据属于用人单位掌握管理的，用人单位应当提供；用人单位不提供的，应当承担不利后果。"
     methods := [.literal]
     conclusion := "争议关联性和单位掌管共同触发提供义务，承担不利后果还须不提供。"
     scopeNote := "只查单位掌管证据的特别规则，不自动认定主张成立。"
     externalFacts := ["证据与争议事项有关、单位掌握管理、单位不提供。"] },
   fun related controlled withheld =>
     let duty := related.and controlled
     (duty, duty.and withheld)⟩

theorem evidence_iff (r c w : FactStatus) :
    ((employerEvidence.expected r c w).1 = .established ↔
      r = .established ∧ c = .established) ∧
    ((employerEvidence.expected r c w).2 = .established ↔
      (r = .established ∧ c = .established) ∧ w = .established) := by
  simp only [employerEvidence, FactStatus.and_eq_established_iff, and_self, iff_self]

/-- 分别核对仲裁庭可以要求限期提供的条件，及实际要求后单位承担不利后果的条件。 -/
@[legal_model] def tribunalEvidence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 39) "2"
       "劳动者无法提供由用人单位掌握管理的与仲裁请求有关的证据，仲裁庭可以要求用人单位在指定期限内提供。用人单位在指定期限内不提供的，应当承担不利后果。"
     methods := [.literal]
     conclusion := "仲裁庭有权要求不等于已经指定期限。后句另查实际要求和期内未提供。"
     scopeNote := "只查本款规定的程序。实际要求与权限条件冲突时，后果待核。"
     externalFacts := ["与仲裁请求有关、单位掌管、劳动者无法提供、已要求限期提供、届满仍未提供。"] },
   fun related controlled unable ordered missed =>
     let power := (related.and controlled).and unable
     (power, if ordered = .negated then (if missed = .established then .undetermined else .negated)
       else if power = .established then ordered.and missed else .undetermined)⟩

/-- 限期举证权限由三项事实决定，后果另查实际要求与逾期，未要求却记为逾期时待核。 -/
theorem tribunalEvidence_status (related controlled unable ordered missed : FactStatus) :
    tribunalEvidence.expected related controlled unable ordered missed =
      ((related.and controlled).and unable,
       match ordered with
       | .negated => if missed = .established then .undetermined else .negated
       | _ => if related = .established ∧ controlled = .established ∧ unable = .established
              then ordered.and missed else .undetermined) := by
  cases ordered <;> simp [tribunalEvidence, FactStatus.and_eq_established_iff, and_assoc]

theorem tribunal_iff (r c a o m : FactStatus) :
    ((tribunalEvidence.expected r c a o m).1 = .established ↔
      (r = .established ∧ c = .established) ∧ a = .established) ∧
    ((tribunalEvidence.expected r c a o m).2 = .established ↔
      ((r = .established ∧ c = .established) ∧ a = .established) ∧
        o = .established ∧ m = .established) := by
  constructor
  · simp only [tribunalEvidence, FactStatus.and_eq_established_iff]
  · simp only [tribunalEvidence, FactStatus.and_eq_established_iff]
    by_cases h : (r = .established ∧ c = .established) ∧ a = .established <;>
      cases o <;> cases m <;> simp [h, FactStatus.and_eq_established_iff]

theorem no_order (a : FactStatus) :
    (employerEvidence.expected .established .established .established).2 = .established ∧
    tribunalEvidence.expected .established .established a .negated .undetermined =
      (a, .negated) := by
  cases a <;> decide

theorem unsupported_order (m : FactStatus) :
    tribunalEvidence.expected .established .established .negated .established m =
      (.negated, .undetermined) := by rfl

example : orderGround.expected .established (fun _ => .negated) .established .established
    .established .established = .negated := by decide

example : elapsedGround.expected (some 0) .established = .negated ∧
    suitGround.expected (some 0) .established .negated = .established := by decide

-- 按核过的条款顺序复查定位，防止期限与条号中的相近数字一并改动。
example :
    [directGround.reading.source, employerEvidence.reading.source, effectiveForm.reading.source,
     elapsedGround.reading.source, defaultGround.reading.source, paymentKinds.reading.source,
     orderGround.reading.source, suitGround.reading.source, tribunalEvidence.reading.source].map
      (fun s => (s.provision.article, s.provision.paragraph)) =
      [(5,"1"), (6,"1"), (14,"2"), (14,"3"), (15,"1"), (16,"1"), (16,"1"), (29,"1"), (39,"2")] ∧
    suitGround.reading.supporting.map (fun s => s.source.provision.article) = [80] := by decide

/-! ## 全条文款句补齐模型（第5条全三段、第6条前句、第14条第1款、第16条后句、第29条前句、第39条第1款） -/

/-- 第5条全三段程序分流：协商无果可申请调解，调解无果可申请仲裁，对裁决不服且无法定终局除外情形可起诉。 -/
@[legal_model] def art5FullDisputePath :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 5) "1"
    "发生劳动争议，当事人不愿协商、协商不成或者达成和解协议后不履行的，可以向调解组织申请调解；不愿调解、调解不成或者达成调解协议后不履行的，可以向劳动争议仲裁委员会申请仲裁；对仲裁裁决不服的，除本法另有规定的外，可以向人民法院提起诉讼。").literalModel
    "分别核定进入调解、进入仲裁及对裁决不服向人民法院起诉三阶段入口条件，且起诉阶段受本法另有规定之终局例外限制。"
    "仅查各阶段法定启动事由，不替代管辖、时效及第47至50条关于终局裁决特别救济的具体判定。"
    (fun dispute negBypass medBypass dissatisfied noStatutoryException =>
      (dispute.and negBypass,
       dispute.and medBypass,
       (dispute.and dissatisfied).and noStatutoryException))

theorem art5_full_dispute_path_iff (d n m s e : FactStatus) :
    ((art5FullDisputePath.expected d n m s e).1 = .established ↔ d = .established ∧ n = .established) ∧
    ((art5FullDisputePath.expected d n m s e).2.1 = .established ↔ d = .established ∧ m = .established) ∧
    ((art5FullDisputePath.expected d n m s e).2.2 = .established ↔
      d = .established ∧ s = .established ∧ e = .established) := by
  simp [art5FullDisputePath, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, and_assoc]

/-- 第6条前句：发生劳动争议，当事人对自己提出的主张，有责任提供证据。 -/
@[legal_model] def art6PartyBurden : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 6) "1"
    "发生劳动争议，当事人对自己提出的主张，有责任提供证据。").literalModel
    "发生劳动争议且当事人提出主张时，该当事人对自己提出的主张负有举证责任。"
    "仅刻画一般举证责任起点，与后句用人单位掌握管理证据的特别提供义务并行。"
    (fun dispute assertedClaim => dispute.and assertedClaim)

theorem art6_party_burden_iff (d c : FactStatus) :
    (art6PartyBurden.expected d c = .established ↔ d = .established ∧ c = .established) ∧
    (art6PartyBurden.expected d c = .negated ↔ d = .negated ∨ c = .negated) := by
  cases d <;> cases c <;> decide

/-- 第14条第1款：经调解达成协议的，应当制作调解协议书。 -/
@[legal_model] def art14DraftingDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 14) "1"
    "经调解达成协议的，应当制作调解协议书。").literalModel
    "经调解程序且双方达成协议即触发制作调解协议书义务，协议书生效形式另查第14条第2款。"
    "仅核定制作协议书的触发条件，不替代各方签章与调解组织印章核验。"
    (fun mediationConducted agreementReached => mediationConducted.and agreementReached)

theorem art14_drafting_duty_iff (m a : FactStatus) :
    (art14DraftingDuty.expected m a = .established ↔ m = .established ∧ a = .established) ∧
    (art14DraftingDuty.expected m a = .negated ↔ m = .negated ∨ a = .negated) := by
  cases m <;> cases a <;> decide

/-- 第16条后句：劳动者符合前句条件并持调解协议书依法向人民法院申请支付令的，人民法院应当依法发出支付令。 -/
@[legal_model] def art16CourtPaymentOrder :
    LegalModel (FactStatus → (Payment → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 16) "1"
    "人民法院应当依法发出支付令。").literalModel
    "劳动者满足第16条前句四类给付、协议约束力、用人单位逾期未履行及持协议书要件并依法向法院提出申请的，人民法院负有依法发出支付令义务。"
    "具体督促程序审查与异议效力按《民事诉讼法》及相关司法解释另核。"
    (methods := [.literal, .systematic])
    (supporting := [⟨orderGround.reading.source, .relatedProvision, "以第16条前句劳动者依法申请支付令要件为前提。"⟩])
    (fun workerAgainstEmployer kind binding due unpaid document appliedToCourt =>
      (orderGround.expected workerAgainstEmployer kind binding due unpaid document).and appliedToCourt)

theorem art16_court_payment_order_iff (actor : FactStatus) (k : Payment → FactStatus)
    (b d u p app : FactStatus) :
    art16CourtPaymentOrder.expected actor k b d u p app = .established ↔
      (actor = .established ∧ (b = .established ∧ d = .established ∧ u = .established) ∧
        (k .arrears = .established ∨ k .medical = .established ∨
         k .compensation = .established ∨ k .damages = .established) ∧ p = .established) ∧
      app = .established := by
  simp only [art16CourtPaymentOrder, LawSource.SourceText.literalModel, LegalModel.literal,
    FactStatus.and_eq_established_iff, order_iff]

/-- 第29条前句：收到仲裁申请之日起五日内，符合条件应当受理并通知，不符合条件应当书面通知不予受理并说明理由。 -/
@[legal_model] def art29AcceptanceReview :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 29) "1"
    "劳动争议仲裁委员会收到仲裁申请之日起五日内，认为符合受理条件的，应当受理，并通知申请人；认为不符合受理条件的，应当书面通知申请人不予受理，并说明理由。").literalModel
    "五日审查期内须依是否符合受理条件分流：符合的应当受理并通知；不符合的应当书面通知不予受理并说明理由。"
    "仅核验审查决定与通知形式合规性；不予受理或逾期未决时的起诉权另由 `suitGround` 刻画。"
    (fun days eligible accepted notified writtenRefusal reasonsStated =>
      let timely : FactStatus := match days with
        | some n => FactStatus.ofBool (decide (n ≤ 5))
        | none => .undetermined
      match eligible with
      | .established => timely.and (accepted.and notified)
      | .negated => timely.and (writtenRefusal.and reasonsStated)
      | .undetermined => .undetermined)

theorem art29_acceptance_review_iff (d : Option Nat) (ac nt wr rs : FactStatus) :
    (art29AcceptanceReview.expected d .established ac nt wr rs = .established ↔
      (∃ n, d = some n ∧ n ≤ 5) ∧ ac = .established ∧ nt = .established) ∧
    (art29AcceptanceReview.expected d .negated ac nt wr rs = .established ↔
      (∃ n, d = some n ∧ n ≤ 5) ∧ wr = .established ∧ rs = .established) ∧
    art29AcceptanceReview.expected d .undetermined ac nt wr rs = .undetermined := by
  refine ⟨?_, ?_, rfl⟩
  · cases d with
    | none => simp [art29AcceptanceReview, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and_eq_established_iff]
    | some n => by_cases h : n ≤ 5 <;> simp [art29AcceptanceReview, LawSource.SourceText.literalModel, LegalModel.literal, h, FactStatus.ofBool, FactStatus.and_eq_established_iff]
  · cases d with
    | none => simp [art29AcceptanceReview, LawSource.SourceText.literalModel, LegalModel.literal, FactStatus.and_eq_established_iff]
    | some n => by_cases h : n ≤ 5 <;> simp [art29AcceptanceReview, LawSource.SourceText.literalModel, LegalModel.literal, h, FactStatus.ofBool, FactStatus.and_eq_established_iff]

/-- 第39条第1款：当事人提供的证据经查证属实的，仲裁庭应当将其作为认定事实的根据。 -/
@[legal_model] def art39VerifiedEvidence : LegalModel (FactStatus → FactStatus → FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 39) "1"
    "当事人提供的证据经查证属实的，仲裁庭应当将其作为认定事实的根据。").literalModel
    "当事人提供且经查证属实的证据，仲裁庭应当采信并作为认定事实的根据。"
    "证据真实性、合法性与关联性查证由外部事实核定，未经查证属实时不强制采信。"
    (fun partyProvided verifiedTrue => partyProvided.and verifiedTrue)

theorem art39_verified_evidence_iff (p v : FactStatus) :
    (art39VerifiedEvidence.expected p v = .established ↔ p = .established ∧ v = .established) ∧
    (art39VerifiedEvidence.expected p v = .negated ↔ p = .negated ∨ v = .negated) := by
  cases p <;> cases v <;> decide

/-! ## 逐条原文—规则机器核验（NormVerify）投影与逐字词项映射 -/

/-- 本模块覆盖条款在逐条原文—规则机器核验中的类型化条款标签。 -/
@[legal_model, legal_non_action] inductive MediationAccessNormClause where
  | art5p1
  | art6p1n1
  | art6p1n2
  | art14p1
  | art14p2n1
  | art14p2n2
  | art14p2n3
  | art14p3
  | art15p1
  | art16p1n1
  | art16p1n2
  | art29p1n1
  | art29p1n2
  | art39p1
  | art39p2n1
  | art39p2n2
  | art16p1Prefix
  deriving DecidableEq, Repr

@[legal_model] def nvArt5p1Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 5) "1" "发生劳动争议，当事人不愿协商、协商不成或者达成和解协议后不履行的，可以向调解组织申请调解；不愿调解、调解不成或者达成调解协议后不履行的，可以向劳动争议仲裁委员会申请仲裁；对仲裁裁决不服的，除本法另有规定的外，可以向人民法院提起诉讼。").literalModel
    "第5条第1款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第5条第1款该项抽取记录。"
    [.art5p1]

@[legal_model] def nvArt5p1Map : LegalModel.EnumerationMapping nvArt5p1Model :=
  nvArt5p1Model.mapSingleExplicit "发生劳动争议，当事人不愿协商、协商不成或者达成和解协议后不履行的，可以向调解组织申请调解；不愿调解、调解不成或者达成调解协议后不履行的，可以向劳动争议仲裁委员会申请仲裁；对仲裁裁决不服的，除本法另有规定的外，可以向人民法院提起诉讼" [.art5p1]

@[norm_projection] def nvArt5p1Projection : LegalModel.EnumerationProjection nvArt5p1Model :=
  nvArt5p1Map.statement .permission "当事人"
    (decode := nvArt5p1Map.decodeExact "可以向调解组织申请调解；可以向劳动争议仲裁委员会申请仲裁；可以向人民法院提起诉讼" "发生劳动争议，当事人不愿协商、协商不成或者达成和解协议后不履行的，可以向调解组织申请调解；不愿调解、调解不成或者达成调解协议后不履行的，可以向劳动争议仲裁委员会申请仲裁；对仲裁裁决不服的，除本法另有规定的外，可以向人民法院提起诉讼")
    (prerequisites := ["不愿协商、协商不成或者达成和解协议后不履行", "不愿调解、调解不成或者达成调解协议后不履行", "对仲裁裁决不服"])
    (exceptions := ["本法另有规定的外"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt6p1n1Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 6) "1" "发生劳动争议，当事人对自己提出的主张，有责任提供证据。").literalModel
    "第6条第1款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第6条第1款该项抽取记录。"
    [.art6p1n1]

@[legal_model] def nvArt6p1n1Map : LegalModel.EnumerationMapping nvArt6p1n1Model :=
  nvArt6p1n1Model.mapSingleExplicit "发生劳动争议，当事人对自己提出的主张，有责任提供证据" [.art6p1n1]

@[norm_projection] def nvArt6p1n1Projection : LegalModel.EnumerationProjection nvArt6p1n1Model :=
  nvArt6p1n1Map.statement .duty "当事人"
    (decode := nvArt6p1n1Map.decodeExact "对自己提出的主张有责任提供证据" "发生劳动争议，当事人对自己提出的主张，有责任提供证据")
    (prerequisites := ["发生劳动争议"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt6p1n2Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 6) "1" "与争议事项有关的证据属于用人单位掌握管理的，用人单位应当提供；用人单位不提供的，应当承担不利后果。").literalModel
    "第6条后句（上游抽取省略“用人单位不提供的，应当承担不利后果”，诚实保留未投影逐字映射）。"
    "仅作逐字原文词项映射，不对存在上游抽取瑕疵的记录构造失真投影。"
    [.art6p1n2]

@[legal_model] def nvArt6p1n2Map : LegalModel.EnumerationMapping nvArt6p1n2Model :=
  nvArt6p1n2Model.mapSingleExplicit "与争议事项有关的证据属于用人单位掌握管理的，用人单位应当提供；用人单位不提供的，应当承担不利后果" [.art6p1n2]

@[legal_model] def nvArt14p1Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 14) "1" "经调解达成协议的，应当制作调解协议书。").literalModel
    "第14条第1款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第14条第1款该项抽取记录。"
    [.art14p1]

@[legal_model] def nvArt14p1Map : LegalModel.EnumerationMapping nvArt14p1Model :=
  nvArt14p1Model.mapSingleExplicit "经调解达成协议的，应当制作调解协议书" [.art14p1]

@[norm_projection] def nvArt14p1Projection : LegalModel.EnumerationProjection nvArt14p1Model :=
  nvArt14p1Map.statement .duty "调解组织"
    (decode := nvArt14p1Map.decodeExact "制作调解协议书" "经调解达成协议的，应当制作调解协议书")
    (prerequisites := ["经调解达成协议"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt14p2n1Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 14) "2" "调解协议书由双方当事人签名或者盖章，经调解员签名并加盖调解组织印章后生效").literalModel
    "第14条第2款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第14条第2款该项抽取记录。"
    [.art14p2n1]

@[legal_model] def nvArt14p2n1Map : LegalModel.EnumerationMapping nvArt14p2n1Model :=
  nvArt14p2n1Model.mapSingleExplicit "调解协议书由双方当事人签名或者盖章，经调解员签名并加盖调解组织印章后生效" [.art14p2n1]

@[norm_projection] def nvArt14p2n1Projection : LegalModel.EnumerationProjection nvArt14p2n1Model :=
  nvArt14p2n1Map.statement .procedure "双方当事人、调解员、调解组织"
    (decode := nvArt14p2n1Map.decodeExact "调解协议书由双方当事人签名或者盖章，经调解员签名并加盖调解组织印章后生效" "调解协议书由双方当事人签名或者盖章，经调解员签名并加盖调解组织印章后生效")
    (prerequisites := ["调解协议书制作完成"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt14p2n2Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 14) "2" "对双方当事人具有约束力").literalModel
    "第14条第2款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第14条第2款该项抽取记录。"
    [.art14p2n2]

@[legal_model] def nvArt14p2n2Map : LegalModel.EnumerationMapping nvArt14p2n2Model :=
  nvArt14p2n2Model.mapSingleExplicit "对双方当事人具有约束力" [.art14p2n2]

@[norm_projection] def nvArt14p2n2Projection : LegalModel.EnumerationProjection nvArt14p2n2Model :=
  nvArt14p2n2Map.statement .effect "调解协议书"
    (decode := nvArt14p2n2Map.decodeExact "对双方当事人具有约束力" "对双方当事人具有约束力")
    (prerequisites := ["调解协议书生效"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt14p2n3Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 14) "2" "当事人应当履行").literalModel
    "第14条第2款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第14条第2款该项抽取记录。"
    [.art14p2n3]

@[legal_model] def nvArt14p2n3Map : LegalModel.EnumerationMapping nvArt14p2n3Model :=
  nvArt14p2n3Model.mapSingleExplicit "当事人应当履行" [.art14p2n3]

@[norm_projection] def nvArt14p2n3Projection : LegalModel.EnumerationProjection nvArt14p2n3Model :=
  nvArt14p2n3Map.statement .duty "当事人"
    (decode := nvArt14p2n3Map.decodeExact "履行调解协议书" "当事人应当履行")
    (prerequisites := ["调解协议书生效"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt14p3Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 14) "3" "自劳动争议调解组织收到调解申请之日起十五日内未达成调解协议的，当事人可以依法申请仲裁。").literalModel
    "第14条第3款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第14条第3款该项抽取记录。"
    [.art14p3]

@[legal_model] def nvArt14p3Map : LegalModel.EnumerationMapping nvArt14p3Model :=
  nvArt14p3Model.mapSingleExplicit "自劳动争议调解组织收到调解申请之日起十五日内未达成调解协议的，当事人可以依法申请仲裁" [.art14p3]

@[norm_projection] def nvArt14p3Projection : LegalModel.EnumerationProjection nvArt14p3Model :=
  nvArt14p3Map.statement .permission "当事人"
    (decode := nvArt14p3Map.decodeExact "依法申请仲裁" "自劳动争议调解组织收到调解申请之日起十五日内未达成调解协议的，当事人可以依法申请仲裁")
    (prerequisites := ["自劳动争议调解组织收到调解申请之日起十五日内未达成调解协议"])
    (proceduralTiming := some "自收到调解申请之日起十五日内")
    (quantityConstraint := some "十五日")
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt15p1Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 15) "1" "达成调解协议后，一方当事人在协议约定期限内不履行调解协议的，另一方当事人可以依法申请仲裁。").literalModel
    "第15条第1款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第15条第1款该项抽取记录。"
    [.art15p1]

@[legal_model] def nvArt15p1Map : LegalModel.EnumerationMapping nvArt15p1Model :=
  nvArt15p1Model.mapSingleExplicit "达成调解协议后，一方当事人在协议约定期限内不履行调解协议的，另一方当事人可以依法申请仲裁" [.art15p1]

@[norm_projection] def nvArt15p1Projection : LegalModel.EnumerationProjection nvArt15p1Model :=
  nvArt15p1Map.statement .permission "另一方当事人"
    (decode := nvArt15p1Map.decodeExact "依法申请仲裁" "达成调解协议后，一方当事人在协议约定期限内不履行调解协议的，另一方当事人可以依法申请仲裁")
    (prerequisites := ["达成调解协议后，一方当事人在协议约定期限内不履行调解协议"])
    (proceduralTiming := some "协议约定期限内")
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt16p1n1Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 16) "1" "劳动者可以持调解协议书依法向人民法院申请支付令。").literalModel
    "第16条第1款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第16条第1款该项抽取记录。"
    [.art16p1n1]

@[legal_model] def nvArt16p1n1Map : LegalModel.EnumerationMapping nvArt16p1n1Model :=
  nvArt16p1n1Model.mapSingleExplicit "劳动者可以持调解协议书依法向人民法院申请支付令" [.art16p1n1]

@[norm_projection] def nvArt16p1n1Projection : LegalModel.EnumerationProjection nvArt16p1n1Model :=
  nvArt16p1n1Map.statement .permission "劳动者"
    (decode := nvArt16p1n1Map.decodeExact "持调解协议书依法向人民法院申请支付令" "劳动者可以持调解协议书依法向人民法院申请支付令")
    (prerequisites := ["因支付拖欠劳动报酬、工伤医疗费、经济补偿或者赔偿金事项达成调解协议", "用人单位在协议约定期限内不履行"])
    (proceduralTiming := some "协议约定期限内")
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt16p1n2Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 16) "1" "人民法院应当依法发出支付令。").literalModel
    "第16条第1款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第16条第1款该项抽取记录。"
    [.art16p1n2]

@[legal_model] def nvArt16p1n2Map : LegalModel.EnumerationMapping nvArt16p1n2Model :=
  nvArt16p1n2Model.mapSingleExplicit "人民法院应当依法发出支付令" [.art16p1n2]

@[norm_projection] def nvArt16p1n2Projection : LegalModel.EnumerationProjection nvArt16p1n2Model :=
  nvArt16p1n2Map.statement .duty "人民法院"
    (decode := nvArt16p1n2Map.decodeExact "依法发出支付令" "人民法院应当依法发出支付令")
    (prerequisites := ["劳动者依法申请支付令"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt29p1n1Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 29) "1" "劳动争议仲裁委员会收到仲裁申请之日起五日内，认为符合受理条件的，应当受理，并通知申请人；认为不符合受理条件的，应当书面通知申请人不予受理，并说明理由。").literalModel
    "第29条前句（上游省略“认为符合/不符合受理条件的”法定审查标准，诚实保留未投影逐字映射）。"
    "仅作逐字原文词项映射，不对存在上游抽取瑕疵的记录构造失真投影。"
    [.art29p1n1]

@[legal_model] def nvArt29p1n1Map : LegalModel.EnumerationMapping nvArt29p1n1Model :=
  nvArt29p1n1Model.mapSingleExplicit "劳动争议仲裁委员会收到仲裁申请之日起五日内，认为符合受理条件的，应当受理，并通知申请人；认为不符合受理条件的，应当书面通知申请人不予受理，并说明理由" [.art29p1n1]

@[legal_model] def nvArt29p1n2Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 29) "1" "对劳动争议仲裁委员会不予受理或者逾期未作出决定的，申请人可以就该劳动争议事项向人民法院提起诉讼。").literalModel
    "第29条第1款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第29条第1款该项抽取记录。"
    [.art29p1n2]

@[legal_model] def nvArt29p1n2Map : LegalModel.EnumerationMapping nvArt29p1n2Model :=
  nvArt29p1n2Model.mapSingleExplicit "对劳动争议仲裁委员会不予受理或者逾期未作出决定的，申请人可以就该劳动争议事项向人民法院提起诉讼" [.art29p1n2]

@[norm_projection] def nvArt29p1n2Projection : LegalModel.EnumerationProjection nvArt29p1n2Model :=
  nvArt29p1n2Map.statement .right "申请人"
    (decode := nvArt29p1n2Map.decodeExact "可以就该劳动争议事项向人民法院提起诉讼" "对劳动争议仲裁委员会不予受理或者逾期未作出决定的，申请人可以就该劳动争议事项向人民法院提起诉讼")
    (prerequisites := ["劳动争议仲裁委员会不予受理或者逾期未作出决定"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt39p1Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 39) "1" "当事人提供的证据经查证属实的，仲裁庭应当将其作为认定事实的根据。").literalModel
    "第39条第1款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第39条第1款该项抽取记录。"
    [.art39p1]

@[legal_model] def nvArt39p1Map : LegalModel.EnumerationMapping nvArt39p1Model :=
  nvArt39p1Model.mapSingleExplicit "当事人提供的证据经查证属实的，仲裁庭应当将其作为认定事实的根据" [.art39p1]

@[norm_projection] def nvArt39p1Projection : LegalModel.EnumerationProjection nvArt39p1Model :=
  nvArt39p1Map.statement .duty "仲裁庭"
    (decode := nvArt39p1Map.decodeExact "将经查证属实的证据作为认定事实的根据" "当事人提供的证据经查证属实的，仲裁庭应当将其作为认定事实的根据")
    (prerequisites := ["当事人提供的证据经查证属实"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt39p2n1Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 39) "2" "劳动者无法提供由用人单位掌握管理的与仲裁请求有关的证据，仲裁庭可以要求用人单位在指定期限内提供。").literalModel
    "第39条第2款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第39条第2款该项抽取记录。"
    [.art39p2n1]

@[legal_model] def nvArt39p2n1Map : LegalModel.EnumerationMapping nvArt39p2n1Model :=
  nvArt39p2n1Model.mapSingleExplicit "劳动者无法提供由用人单位掌握管理的与仲裁请求有关的证据，仲裁庭可以要求用人单位在指定期限内提供" [.art39p2n1]

@[norm_projection] def nvArt39p2n1Projection : LegalModel.EnumerationProjection nvArt39p2n1Model :=
  nvArt39p2n1Map.statement .authority "仲裁庭"
    (decode := nvArt39p2n1Map.decodeExact "要求用人单位在指定期限内提供证据" "劳动者无法提供由用人单位掌握管理的与仲裁请求有关的证据，仲裁庭可以要求用人单位在指定期限内提供")
    (prerequisites := ["劳动者无法提供由用人单位掌握管理的与仲裁请求有关的证据"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt39p2n2Model : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 39) "2" "用人单位在指定期限内不提供的，应当承担不利后果。").literalModel
    "第39条第2款忠实抽取记录的逐字原文与类型化规范核对锚点。"
    "仅核对第39条第2款该项抽取记录。"
    [.art39p2n2]

@[legal_model] def nvArt39p2n2Map : LegalModel.EnumerationMapping nvArt39p2n2Model :=
  nvArt39p2n2Model.mapSingleExplicit "用人单位在指定期限内不提供的，应当承担不利后果" [.art39p2n2]

@[norm_projection] def nvArt39p2n2Projection : LegalModel.EnumerationProjection nvArt39p2n2Model :=
  nvArt39p2n2Map.statement .penalty "用人单位"
    (decode := nvArt39p2n2Map.decodeExact "承担不利后果" "用人单位在指定期限内不提供的，应当承担不利后果")
    (prerequisites := ["在指定期限内不提供证据"])
    (wrongActors := ["非本条法定主体"])
    (variants := [(fun s => s ++ "（非本条事项）", none)])

@[legal_model] def nvArt16p1PrefixModel : LegalModel (List MediationAccessNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_09_007", "2007-12-29"⟩ (.ordinary 16) "1" "因支付拖欠劳动报酬、工伤医疗费、经济补偿或者赔偿金事项达成调解协议，用人单位在协议约定期限内不履行的，").literalModel
    "第16条前提从句（上游抽取引文省略该47字前提段，保留逐字映射）。"
    "仅作逐字原文词项映射，对应上游抽取未覆盖分项或前提段。"
    [.art16p1Prefix]

@[legal_model] def nvArt16p1PrefixMap : LegalModel.EnumerationMapping nvArt16p1PrefixModel :=
  nvArt16p1PrefixModel.mapSingleExplicit "因支付拖欠劳动报酬、工伤医疗费、经济补偿或者赔偿金事项达成调解协议，用人单位在协议约定期限内不履行的，" [.art16p1Prefix]

end CnLaw.Semantics.LaborArbitration.MediationAccess
