import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 军人保险经办中的支付、接续、权益记录和咨询
军人保险法第38、39条。2012-04-27 通过，2012-07-01 施行。2026-12-30 核对两份法条文本。
https://www.nhsa.gov.cn/art/2012/4/27/art_104_6421.html
https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/201204/t20120401_444444.html

每次核对一个主体的一项职责。下文军队财务部门指军队后勤（联勤）机关财务部门。
军人身份包括依法适用本法相关权益和义务的人民武装警察。按第50条另行区分基金管理。
具体承办机关、个人应享待遇、接续条件、履行时限和其他规范下的义务均须另查。
-/

namespace CnLaw.Semantics.Social.MilitaryInsurance.Administration
open CnLaw CnLaw.Organization

@[legal_model, legal_non_action] inductive HandlingDuty where
  | system
  | payment
  | continuity
  | record
  | advice
  deriving Repr, DecidableEq

@[legal_model] def systemClause : LegalModel (List HandlingDuty) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 38) "1"
       "军队后勤（联勤）机关财务部门和地方社会保险经办机构应当建立健全军人保险经办管理制度。"
     methods := [.literal]
     conclusion := "军队财务部门和地方经办机构均应建立健全经办管理制度。"
     scopeNote := "分别核实各主体，不能用一方履职代替另一方。" },
    [.system]⟩

@[legal_model] def systemMapping : LegalModel.EnumerationMapping systemClause :=
  systemClause.mapSingleExplicit
    "军队后勤（联勤）机关财务部门和地方社会保险经办机构应当建立健全军人保险经办管理制度" [.system]

@[norm_projection] def systemProjection :
    LegalModel.EnumerationProjection systemClause :=
  systemMapping.statement .duty "军队后勤（联勤）机关财务部门和地方社会保险经办机构"
    (decode := systemMapping.decodeExact
      "建立健全军人保险经办管理制度"
      "军队后勤（联勤）机关财务部门和地方社会保险经办机构应当建立健全军人保险经办管理制度")
    (wrongActors := ["地方社会保险行政部门"])

@[legal_model] def paymentClause : LegalModel (List HandlingDuty) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 38) "2"
       "军队后勤（联勤）机关财务部门应当按时足额支付军人保险金。"
     methods := [.literal]
     conclusion := "军队后勤（联勤）机关财务部门应按时足额支付军人保险金。"
     scopeNote := "应付事项、时点和金额外核，不据此计算给付金额。" },
    [.payment]⟩

@[legal_model] def paymentMapping : LegalModel.EnumerationMapping paymentClause :=
  paymentClause.mapSingleExplicit
    "军队后勤（联勤）机关财务部门应当按时足额支付军人保险金" [.payment]

@[norm_projection] def paymentProjection :
    LegalModel.EnumerationProjection paymentClause :=
  paymentMapping.statement .duty "军队后勤（联勤）机关财务部门"
    (decode := paymentMapping.decodeExact
      "按时足额支付军人保险金"
      "军队后勤（联勤）机关财务部门应当按时足额支付军人保险金")
    (quantityConstraint := some "足额")
    (proceduralTiming := some "按时")
    (wrongActors := ["地方社会保险经办机构"])

@[legal_model] def continuityClause : LegalModel (List HandlingDuty) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 38) "3"
       "军队后勤（联勤）机关财务部门和地方社会保险经办机构应当及时办理军人保险和社会保险关系转移接续手续。"
     methods := [.literal]
     conclusion := "军地两类经办主体应及时办理所涉保险关系转移接续手续。"
     scopeNote := "结合第5条第3款按各自职责判断，转移条件和具体时限另核。" },
    [.continuity]⟩

@[legal_model] def continuityMapping : LegalModel.EnumerationMapping continuityClause :=
  continuityClause.mapSingleExplicit
    "军队后勤（联勤）机关财务部门和地方社会保险经办机构应当及时办理军人保险和社会保险关系转移接续手续" [.continuity]

@[norm_projection] def continuityProjection :
    LegalModel.EnumerationProjection continuityClause :=
  continuityMapping.statement .duty "军队后勤（联勤）机关财务部门和地方社会保险经办机构"
    (decode := continuityMapping.decodeExact
      "及时办理军人保险和社会保险关系转移接续手续"
      "军队后勤（联勤）机关财务部门和地方社会保险经办机构应当及时办理军人保险和社会保险关系转移接续手续")
    (proceduralTiming := some "及时")
    (wrongActors := ["地方社会保险行政部门"])

@[legal_model] def recordClause : LegalModel (List HandlingDuty) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 39) "1"
       "军队后勤（联勤）机关财务部门应当为军人及随军未就业的军人配偶建立保险档案，及时、完整、准确地记录其个人缴费和国家补助，以及享受军人保险待遇等个人权益记录，并定期将个人权益记录单送达本人。"
     methods := [.literal]
     conclusion := "军队财务部门应建档，及时、完整、准确记录个人权益并定期将记录单送达本人。"
     scopeNote := "军人及随军未就业的军人配偶分别适用，具体周期及送达事实外核。" },
    [.record]⟩

@[legal_model] def recordMapping : LegalModel.EnumerationMapping recordClause :=
  recordClause.mapSingleExplicit
    "军队后勤（联勤）机关财务部门应当为军人及随军未就业的军人配偶建立保险档案，及时、完整、准确地记录其个人缴费和国家补助，以及享受军人保险待遇等个人权益记录，并定期将个人权益记录单送达本人" [.record]

@[norm_projection] def recordProjection :
    LegalModel.EnumerationProjection recordClause :=
  recordMapping.statement .duty "军队后勤（联勤）机关财务部门"
    (decode := recordMapping.decodeExact
      "为军人及随军未就业的军人配偶建立保险档案，及时、完整、准确地记录其个人缴费和国家补助，以及享受军人保险待遇等个人权益记录，并定期将个人权益记录单送达本人"
      "军队后勤（联勤）机关财务部门应当为军人及随军未就业的军人配偶建立保险档案，及时、完整、准确地记录其个人缴费和国家补助，以及享受军人保险待遇等个人权益记录，并定期将个人权益记录单送达本人")
    (proceduralTiming := some "定期")
    (wrongActors := ["地方社会保险经办机构"])

@[legal_model] def adviceClause : LegalModel (List HandlingDuty) :=
  ⟨{ source := .inEdition ⟨"cn_06_021", "2012-04-27"⟩ (ArticleId.ordinary 39) "2"
       "军队后勤（联勤）机关财务部门和地方社会保险经办机构应当为军人及随军未就业的军人配偶提供军人保险和社会保险咨询等相关服务。"
     methods := [.literal]
     conclusion := "军地两类经办主体均应提供军人保险和社会保险咨询等相关服务。"
     scopeNote := "核对所涉服务事项，不将提供咨询等同于待遇给付。" },
    [.advice]⟩

@[legal_model] def adviceMapping : LegalModel.EnumerationMapping adviceClause :=
  adviceClause.mapSingleExplicit
    "军队后勤（联勤）机关财务部门和地方社会保险经办机构应当为军人及随军未就业的军人配偶提供军人保险和社会保险咨询等相关服务" [.advice]

@[norm_projection] def adviceProjection :
    LegalModel.EnumerationProjection adviceClause :=
  adviceMapping.statement .duty "军队后勤（联勤）机关财务部门和地方社会保险经办机构"
    (decode := adviceMapping.decodeExact
      "为军人及随军未就业的军人配偶提供军人保险和社会保险咨询等相关服务"
      "军队后勤（联勤）机关财务部门和地方社会保险经办机构应当为军人及随军未就业的军人配偶提供军人保险和社会保险咨询等相关服务")
    (wrongActors := ["地方社会保险行政部门"])

example :
    [systemClause.expected, paymentClause.expected, continuityClause.expected,
     recordClause.expected, adviceClause.expected].flatten =
     [.system, .payment, .continuity, .record, .advice] := rfl

/-! ## 第38条 制度、支付与接续 -/

/-- 两类主体各自受检。另一方是否已建立制度不改变本次核查。 -/
@[legal_model] def systemGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := systemClause.reading.source
     methods := [.literal]
     conclusion := "所核经办主体未建立健全军人保险经办管理制度。"
     scopeNote := "按主体分别核对。地方社会保险行政部门的监督职责另查。"
     externalFacts := ["受检者是否军队财务部门、是否地方社会保险经办机构。",
       "该主体是否已建立健全军人保险经办管理制度。"] },
    fun military localAgency sound => (military.or localAgency).and sound.not⟩

theorem system_gap_iff (m l s : FactStatus) :
    systemGap.expected m l s = .established ↔
      (m = .established ∨ l = .established) ∧ s = .negated := by
  simp only [systemGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem system_gap_excluded (m l s : FactStatus) :
    systemGap.expected m l s = .negated ↔
      (m = .negated ∧ l = .negated) ∨ s = .established := by
  simp only [systemGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

@[legal_model] def paymentGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := paymentClause.reading.source
     methods := [.literal]
     conclusion := "军队财务部门对已到期的应付军人保险金未按时足额支付。"
     scopeNote := "对照同一笔应付款。具体待遇资格、到期时间和应付金额外核。"
     externalFacts := ["是否军队财务部门，该笔军人保险金是否已到应由其支付之时。",
       "是否按时支付，是否足额支付。到期未付不能记为按时或足额。"] },
    fun military due onTime full => (military.and due).and (onTime.and full).not⟩

theorem payment_gap_iff (m d t f : FactStatus) :
    paymentGap.expected m d t f = .established ↔
      (m = .established ∧ d = .established) ∧ (t = .negated ∨ f = .negated) := by
  simp only [paymentGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem payment_gap_excluded (m d t f : FactStatus) :
    paymentGap.expected m d t f = .negated ↔
      (m = .negated ∨ d = .negated) ∨ (t = .established ∧ f = .established) := by
  simp only [paymentGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem late_or_short :
    paymentGap.expected .established .established .negated .established = .established ∧
    paymentGap.expected .established .established .established .negated = .established ∧
    paymentGap.expected .established .established .established .undetermined = .undetermined ∧
    paymentGap.expected .established .negated .negated .negated = .negated := by decide

@[legal_model] def transferGap :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := continuityClause.reading.source
     methods := [.literal, .systematic]
     conclusion := "受检主体未及时办理应由其办理的军人保险和社会保险关系转移接续手续。"
     scopeNote := "按第5条第3款核对各自职责。某一环节延误不能推定另一主体也有延误。"
     externalFacts := ["是否军队财务部门、是否地方社会保险经办机构。",
       "是否已具备转移接续条件且该环节应由其办理，是否已及时办理该环节的手续。"] },
    fun military localAgency assigned timely =>
      ((military.or localAgency).and assigned).and timely.not⟩

theorem transfer_gap_iff (m l a t : FactStatus) :
    transferGap.expected m l a t = .established ↔
      ((m = .established ∨ l = .established) ∧ a = .established) ∧ t = .negated := by
  simp only [transferGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem transfer_gap_excluded (m l a t : FactStatus) :
    transferGap.expected m l a t = .negated ↔
      ((m = .negated ∧ l = .negated) ∨ a = .negated) ∨ t = .established := by
  simp only [transferGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem local_agency_can_miss_transfer :
    systemGap.expected .negated .established .negated = .established ∧
    paymentGap.expected .negated .established .negated .negated = .negated ∧
    transferGap.expected .negated .established .established .negated = .established ∧
    transferGap.expected .negated .established .undetermined .negated = .undetermined ∧
    transferGap.expected .negated .established .negated .negated = .negated := by decide

/-! ## 第39条 服务对象与记录义务 -/

@[legal_model] structure PersonFacts where
  member : FactStatus
  militarySpouse : FactStatus
  accompanying : FactStatus
  notEmployed : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def coveredPerson : LegalModel (PersonFacts → FactStatus) :=
  ⟨{ source := recordClause.reading.source
     methods := [.literal]
     conclusion := "属于本条列明的军人或随军未就业的军人配偶。"
     scopeNote := "逐人判断。随军及未就业只限定配偶路径，第2款使用同一对象范围。"
     externalFacts := ["所核人员是否具备本法所涉军人身份。",
       "是否军人配偶，是否随军，是否未就业。身份状态按受检时点核实。"] },
    fun p => p.member.or (p.militarySpouse.and (p.accompanying.and p.notEmployed))⟩

theorem covered_person_iff (p : PersonFacts) :
    coveredPerson.expected p = .established ↔
      p.member = .established ∨ (p.militarySpouse = .established ∧
        p.accompanying = .established ∧ p.notEmployed = .established) := by
  simp only [coveredPerson, FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]

theorem covered_person_excluded (p : PersonFacts) :
    coveredPerson.expected p = .negated ↔
      p.member = .negated ∧ (p.militarySpouse = .negated ∨
        p.accompanying = .negated ∨ p.notEmployed = .negated) := by
  simp only [coveredPerson, FactStatus.or_eq_negated_iff, FactStatus.and_eq_negated_iff]

theorem spouse_needs_both_conditions :
    coveredPerson.expected ⟨.negated, .established, .established, .established⟩ = .established ∧
    coveredPerson.expected ⟨.negated, .established, .negated, .established⟩ = .negated ∧
    coveredPerson.expected ⟨.negated, .established, .established, .negated⟩ = .negated ∧
    coveredPerson.expected ⟨.negated, .established, .established, .undetermined⟩ = .undetermined ∧
    coveredPerson.expected ⟨.established, .negated, .negated, .negated⟩ = .established := by decide

/-- 完整性逐类核对全部应记内容。没有应记项目与尚未查清分开。 -/
@[legal_model] structure EntryFacts where
  fileCreated : FactStatus
  personalContributionsComplete : FactStatus
  stateSubsidiesComplete : FactStatus
  benefitsComplete : FactStatus
  otherEntriesComplete : FactStatus
  timely : FactStatus
  accurate : FactStatus
  deriving Repr, DecidableEq

@[legal_model] def entryGap :
    LegalModel (FactStatus → PersonFacts → EntryFacts → FactStatus) :=
  ⟨{ source := recordClause.reading.source
     methods := [.literal]
     conclusion := "军队财务部门在建立保险档案或及时、完整、准确记录个人权益方面有缺口。"
     scopeNote := "各类完整性指应记事项均无遗漏，不要求发生缴费、补助或待遇才能建档。记录单送达另核。"
     externalFacts := ["是否军队财务部门，个人是否属于本款对象，是否已为其建立保险档案。",
       "个人缴费、国家补助、享受军人保险待遇和其他应记事项分别是否完整。",
       "所核个人权益记录是否及时、准确。"] },
    fun military p x => (military.and (coveredPerson.expected p)).and
      ((x.fileCreated.and ((x.personalContributionsComplete.and x.stateSubsidiesComplete).and
        (x.benefitsComplete.and x.otherEntriesComplete))).and (x.timely.and x.accurate)).not⟩

theorem entry_gap_iff (m : FactStatus) (p : PersonFacts) (x : EntryFacts) :
    entryGap.expected m p x = .established ↔
      (m = .established ∧ coveredPerson.expected p = .established) ∧
      ((x.fileCreated = .negated ∨
       ((x.personalContributionsComplete = .negated ∨ x.stateSubsidiesComplete = .negated) ∨
        (x.benefitsComplete = .negated ∨ x.otherEntriesComplete = .negated))) ∨
       (x.timely = .negated ∨ x.accurate = .negated)) := by
  simp only [entryGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem entry_gap_excluded (m : FactStatus) (p : PersonFacts) (x : EntryFacts) :
    entryGap.expected m p x = .negated ↔
      (m = .negated ∨ coveredPerson.expected p = .negated) ∨
      ((x.fileCreated = .established ∧
       ((x.personalContributionsComplete = .established ∧ x.stateSubsidiesComplete = .established) ∧
        (x.benefitsComplete = .established ∧ x.otherEntriesComplete = .established))) ∧
       (x.timely = .established ∧ x.accurate = .established)) := by
  simp only [entryGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

@[legal_model] def deliveryGap :
    LegalModel (FactStatus → PersonFacts → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := recordClause.reading.source
     methods := [.literal]
     conclusion := "军队财务部门未定期将个人权益记录单送达本人。"
     scopeNote := "核对应送达的期间及对象。本人可查询记录不能替代送达。"
     externalFacts := ["是否军队财务部门，个人是否属于本款对象。",
       "记录单是否按期送达，是否送达本人。具体期间及方式依适用规定核实。"] },
    fun military p regular toPerson =>
      (military.and (coveredPerson.expected p)).and (regular.and toPerson).not⟩

theorem delivery_gap_iff (m : FactStatus) (p : PersonFacts) (r u : FactStatus) :
    deliveryGap.expected m p r u = .established ↔
      (m = .established ∧ coveredPerson.expected p = .established) ∧
      (r = .negated ∨ u = .negated) := by
  simp only [deliveryGap, FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]

theorem delivery_gap_excluded (m : FactStatus) (p : PersonFacts) (r u : FactStatus) :
    deliveryGap.expected m p r u = .negated ↔
      (m = .negated ∨ coveredPerson.expected p = .negated) ∨
      (r = .established ∧ u = .established) := by
  simp only [deliveryGap, FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]

theorem accurate_file_and_missing_statement :
    let p : PersonFacts := ⟨.negated, .established, .established, .established⟩
    let x : EntryFacts :=
      ⟨.established, .established, .established, .established, .established, .established, .established⟩
    entryGap.expected .established p x = .negated ∧
    entryGap.expected .established p { x with stateSubsidiesComplete := .negated } = .established ∧
    entryGap.expected .established p { x with accurate := .undetermined } = .undetermined ∧
    deliveryGap.expected .established p .established .negated = .established ∧
    deliveryGap.expected .established p .negated .established = .established := by decide

@[legal_model] def adviceGap :
    LegalModel (FactStatus → FactStatus → PersonFacts → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := adviceClause.reading.source
     methods := [.literal]
     conclusion := "受检经办主体未为本款所列对象提供应提供的军人保险和社会保险咨询等相关服务。"
     scopeNote := "以一项相关服务为单位。第1款的档案与记录单职责不由第2款扩大主体。"
     externalFacts := ["是否军队财务部门、是否地方社会保险经办机构，服务对象是否符合本款规定。",
       "所核军人保险或社会保险咨询等相关服务是否应提供，是否实际提供。"] },
    fun military localAgency p inScope provided =>
      ((military.or localAgency).and (coveredPerson.expected p)).and (inScope.and provided.not)⟩

theorem advice_gap_iff (m l : FactStatus) (p : PersonFacts) (s v : FactStatus) :
    adviceGap.expected m l p s v = .established ↔
      ((m = .established ∨ l = .established) ∧ coveredPerson.expected p = .established) ∧
      (s = .established ∧ v = .negated) := by
  simp only [adviceGap, FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff,
    FactStatus.not_eq_established_iff]

theorem advice_gap_excluded (m l : FactStatus) (p : PersonFacts) (s v : FactStatus) :
    adviceGap.expected m l p s v = .negated ↔
      ((m = .negated ∧ l = .negated) ∨ coveredPerson.expected p = .negated) ∨
      (s = .negated ∨ v = .established) := by
  simp only [adviceGap, FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_negated_iff]

theorem local_advice_without_delivery_duty :
    let p : PersonFacts := ⟨.negated, .established, .established, .established⟩
    deliveryGap.expected .negated p .negated .negated = .negated ∧
    adviceGap.expected .negated .established p .established .negated = .established ∧
    adviceGap.expected .negated .established p .established .undetermined = .undetermined ∧
    adviceGap.expected .negated .negated p .established .negated = .negated := by decide

theorem administration_sources :
    let ref (n : Nat) (p : String) : LawSource.Provision :=
      ⟨.registered "cn_06_021", "2012-04-27", ArticleId.ordinary n, p⟩
    [systemClause.reading, paymentClause.reading, continuityClause.reading,
     recordClause.reading, adviceClause.reading].map (·.source.provision) =
      [ref 38 "1", ref 38 "2", ref 38 "3", ref 39 "1", ref 39 "2"] := rfl

end CnLaw.Semantics.Social.MilitaryInsurance.Administration
