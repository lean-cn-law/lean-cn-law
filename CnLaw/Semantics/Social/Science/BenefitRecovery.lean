import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国科学技术普及法》第49、50、55、57条：科普优惠与利益追回

2024年12月25日修订施行（现行文本，施行日定位）。
官方来源：国家法律法规数据库 https://flk.npc.gov.cn/（核对日期 2026-12-15）。

依次核验：
- 第49条第2款与第50条：科普优惠包括捐赠财产用于科普事业、投资建设科普
  场馆设施两类优惠，以及依法实行税收优惠；
- 第55条：对骗取科普优惠政策支持的行为，主管部门责令限期退还相关款物，
  对责任人员给予处分；情节严重的，禁止一定期限内申请科普优惠政策支持；
- 第57条：骗取表彰、奖励的，撤销荣誉、收回奖章证书、追回奖金等物质奖励
  并依法处分，作为对照条款。

建模边界：
- 任务提供的第55、57条骨架文本仅列责任后果句，未含触发前述各款的具体
  违法情形列举；模型以“依法认定骗取科普优惠政策支持/表彰奖励”为外部
  核定事实，不补造缺失的条文文字。
- “相关款物”的范围存在多种候选解释：仅已取得款物、扩张计入骗取的税收
  减免、或进一步覆盖资格与用地等非款物优惠。三项候选均标 `unverified`，
  不进入现行规则集，不擅自认定立法瑕疵、解释空白或有意留白。
- “情节严重”与“一定期限”保持外部核定，不自行设置金额、期限阈值。
-/

namespace CnLaw.Semantics.ScienceBenefitRecovery
open CnLaw CnLaw.Organization

@[legal_source] def art49p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_017", "2024-12-25", 49, "2"⟩
  quotation := "对捐赠财产用于科普事业或者投资建设科普场馆、设施的，依法给予优惠。"

@[legal_source] def art50p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_017", "2024-12-25", 50, "1"⟩
  quotation := "国家依法对科普事业实行税收优惠。"

@[legal_source] def art55p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_017", "2024-12-25", 55, "1"⟩
  quotation := "由有关主管部门责令限期退还相关款物"

@[legal_source] def art55p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_017", "2024-12-25", 55, "2"⟩
  quotation := "对负有责任的领导人员和直接责任人员依法给予处分"

@[legal_source] def art55p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_017", "2024-12-25", 55, "3"⟩
  quotation := "情节严重的，禁止一定期限内申请科普优惠政策支持。"

@[legal_source] def art57p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_017", "2024-12-25", 57, "1"⟩
  quotation := "由授予表彰、奖励的部门或者单位撤销其所获荣誉，收回奖章、证书，追回其所获奖金等物质奖励"

@[legal_source] def art57p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_06_017", "2024-12-25", 57, "2"⟩
  quotation := "并由其所在单位或者有关部门依法给予处分。"

/-- 第49条第2款、第50条“优惠”所对应的三类法定情形。 -/
@[legal_model] structure PreferenceFacts where
  donationToScience : Bool
  venueInvestment : Bool
  taxRelief : Bool

@[legal_model] def preferenceSupport (p : PreferenceFacts) : Bool :=
  p.donationToScience || p.venueInvestment || p.taxRelief

@[legal_model] def preferenceModel : LegalModel (PreferenceFacts → Bool) :=
  LegalModel.mk
    { source := art49p2
      methods := [.literal, .systematic]
      supporting := [⟨art50p1, .relatedProvision, "第50条另规定对科普事业依法实行税收优惠，与第49条第2款两类优惠并列构成科普优惠政策支持。"⟩]
      conclusion := "捐赠财产用于科普事业、投资建设科普场馆设施和依法税收优惠三类情形均落入科普优惠政策支持外延。"
      scopeNote := "仅判断是否属于第49条第2款、第50条优惠类型，不判断具体优惠幅度、审批或个案适用。"
      externalFacts := ["是否实际向科普事业捐赠财产、投资建设科普场馆设施，以及是否依法享受税收优惠。"] }
    preferenceSupport

/-- 防误报；不作为缺陷入库；待法学复核。
三类优惠任一成立即属于科普优惠政策支持，三类互不排斥。 -/
theorem preferenceSupport_iff (p : PreferenceFacts) :
    preferenceSupport p = true ↔
      p.donationToScience = true ∨ p.venueInvestment = true ∨ p.taxRelief = true := by
  simp [preferenceSupport, or_assoc]

/-- 第55条骗取科普优惠政策支持的事实与严重程度。 -/
@[legal_model] structure Fraud55 where
  obtainedByFraud : FactStatus
  serious : FactStatus
  cashFen : Nat
  goods : Bool
  taxSavingFen : Nat
  qualificationOrLand : Bool

/-- 第55条三类后果分别列明，退还、处分与严重时的禁申不合并为单一处罚。 -/
@[legal_model] structure Response55 where
  returnOrder : FactStatus
  discipline : FactStatus
  banApplication : FactStatus

@[legal_model] def violation55 (f : Fraud55) : FactStatus :=
  f.obtainedByFraud

@[legal_model] def response55 (f : Fraud55) : Response55 :=
  let v := violation55 f
  { returnOrder := v
    discipline := v
    banApplication := v.and f.serious }

@[legal_model] def recovery55Model : LegalModel (Fraud55 → Response55) :=
  LegalModel.mk
    { source := art55p1
      methods := [.literal, .systematic]
      supporting := [⟨art55p2, .relatedProvision, "同条第二款对负有责任的领导人员和直接责任人员规定处分。"⟩,
        ⟨art55p3, .relatedProvision, "同条第三款规定情节严重的禁止一定期限内申请科普优惠政策支持。"⟩]
      conclusion := "骗取科普优惠政策支持时，责令限期退还相关款物与处分同时触发；情节严重时另触发一定期限内禁止申请科普优惠政策支持。"
      scopeNote := "仅核对第55条法定后果的触发条件；不决定“一定期限”长度，不判断是否已退还或已处分，也不将未列明的撤销资格直接补入本条。"
      assumptions := ["第55条触发前提以依法认定骗取科普优惠政策支持为外部事实；不补造任务文本未列明的违法情形。"]
      externalFacts := ["骗取科普优惠政策支持行为的成立与情节严重程度。"] }
    response55

/-- 防误报；不作为缺陷入库；待法学复核。
退还、处分与严重程度下的禁申分别核对；情节严重不改变退还或处分本身。 -/
theorem response55_spec (f : Fraud55) :
    (response55 f).returnOrder = .established ↔ f.obtainedByFraud = .established := by
  simp [response55, violation55]

/-- 防误报；不作为缺陷入库；待法学复核。
禁申后果恰好要求行为成立且情节严重。 -/
theorem response55_ban_iff (f : Fraud55) :
    (response55 f).banApplication = .established ↔
      f.obtainedByFraud = .established ∧ f.serious = .established := by
  simp [response55, violation55, FactStatus.and_eq_established_iff]

/-- 按字面“相关款物”能指认的退还对象：现金或实物，不含税收减免与
资格、用地等非款物优惠。 -/
@[legal_model] def locatableReturnObject (f : Fraud55) : Bool :=
  f.goods || decide (0 < f.cashFen)

@[legal_model] def literalReturnObjectModel : LegalModel (Fraud55 → Bool) :=
  LegalModel.mk
    { source := art55p1
      methods := [.literal]
      conclusion := "第55条只写“退还相关款物”，字面可指认对象为已取得的现金和实物。"
      scopeNote := "仅刻画字面可指认对象，不判断税收减免额、撤销资格或用地支持能否由其他规范追回。"
      externalFacts := ["实际取得的现金数额、实物以及是否另有税收减免或资格用地支持。"] }
    locatableReturnObject

/-- 防误报；不作为缺陷入库；待法学复核。
即使骗取行为成立且仅取得非款物型优惠，字面退还对象仍可能为空。 -/
theorem literal_order_without_cash_goods (f : Fraud55)
    (h : f.obtainedByFraud = .established) (hcash : f.cashFen = 0)
    (hgoods : f.goods = false) :
    (response55 f).returnOrder = .established ∧ locatableReturnObject f = false := by
  constructor
  · simp [response55, violation55, h]
  · simp [locatableReturnObject, hcash, hgoods]

/-- 防误报；不作为缺陷入库；待法学复核。
严重程度只改变禁申后果，不改变退还与处分。 -/
theorem severity_only_affects_ban (f : Fraud55) (s : FactStatus) :
    let g := { f with serious := s }
    (response55 g).returnOrder = (response55 f).returnOrder ∧
    (response55 g).discipline = (response55 f).discipline ∧
    ((response55 g).banApplication = .established ↔
      (response55 f).returnOrder = .established ∧ s = .established) := by
  simp [response55, violation55, FactStatus.and_eq_established_iff]

/-- 第57条已获表彰、奖励的具体内容。荣誉本身与奖章、证书等非金钱利益分开。 -/
@[legal_model] structure AwardItems where
  honor : Bool
  medal : Bool
  certificate : Bool
  bonus : Bool
  otherMaterial : Bool

@[legal_model] structure AwardRecovery where
  revokeHonor : FactStatus
  reclaimMedal : FactStatus
  reclaimCertificate : FactStatus
  recoverBonus : FactStatus
  recoverOtherMaterial : FactStatus
  discipline : FactStatus

@[legal_model] def awardRecovery57 (violation : FactStatus) (items : AwardItems) :
    AwardRecovery :=
  { revokeHonor := violation.and (FactStatus.ofBool items.honor)
    reclaimMedal := violation.and (FactStatus.ofBool items.medal)
    reclaimCertificate := violation.and (FactStatus.ofBool items.certificate)
    recoverBonus := violation.and (FactStatus.ofBool items.bonus)
    recoverOtherMaterial := violation.and (FactStatus.ofBool items.otherMaterial)
    discipline := violation }

@[legal_model] def awardRecoveryModel :
    LegalModel (FactStatus → AwardItems → AwardRecovery) :=
  LegalModel.mk
    { source := art57p1
      methods := [.literal, .systematic]
      supporting := [⟨art57p2, .relatedProvision, "同条第二款规定所在单位或者有关部门依法给予处分。"⟩]
      conclusion := "骗取表彰、奖励时，按实际所获内容撤销荣誉、收回奖章证书、追回奖金等物质奖励，并依法处分。"
      scopeNote := "仅核对表彰奖励骗取情形，不判断表彰奖励是否已被实际授予或撤销权归属争议。"
      externalFacts := ["骗取表彰、奖励行为成立及实际获得的荣誉、奖章、证书、奖金和其他物质奖励。"] }
    awardRecovery57

/-- 防误报；不作为缺陷入库；待法学复核。
第57条对荣誉、奖章、证书等非金钱对象亦设明确的撤销与收回后果。 -/
theorem award57_spec (items : AwardItems) :
    let r := awardRecovery57 .established items
    r.revokeHonor = FactStatus.ofBool items.honor ∧
    r.reclaimMedal = FactStatus.ofBool items.medal ∧
    r.reclaimCertificate = FactStatus.ofBool items.certificate ∧
    r.recoverBonus = FactStatus.ofBool items.bonus ∧
    r.recoverOtherMaterial = FactStatus.ofBool items.otherMaterial ∧
    r.discipline = .established := by
  simp [awardRecovery57, FactStatus.established_and]

/-- 候选解释比较用的简化利益构成与解释代码，不进入现行规则集。 -/
@[legal_auxiliary "仅用于并列解释候选的合成比较，不进入现行规则集"]
structure RecoveryCase where
  cashFen : Nat
  goods : Bool
  taxSavingFen : Nat
  qualificationOrLand : Bool
  deriving DecidableEq, Repr

@[legal_auxiliary "候选解释代码，不进入现行规则集"]
inductive RecoveryReading where
  | transferredOnly
  | includeTax
  | includeAllNonMonetary
  deriving DecidableEq, Repr

@[legal_auxiliary "候选解释比较谓词：判断“相关款物”可覆盖的利益范围"]
def coveredByReturn (r : RecoveryReading) (c : RecoveryCase) : Bool :=
  match r with
  | .transferredOnly => c.goods || decide (0 < c.cashFen)
  | .includeTax => c.goods || decide (0 < c.cashFen) || decide (0 < c.taxSavingFen)
  | .includeAllNonMonetary =>
    c.goods || decide (0 < c.cashFen) || decide (0 < c.taxSavingFen) || c.qualificationOrLand

@[legal_auxiliary "合成比较用例：仅有税收减免利益"]
def taxOnlyCase : RecoveryCase :=
  { cashFen := 0, goods := false, taxSavingFen := 1, qualificationOrLand := false }

@[legal_auxiliary "合成比较用例：仅有资格或用地等非款物优惠"]
def qualificationOnlyCase : RecoveryCase :=
  { cashFen := 0, goods := false, taxSavingFen := 0, qualificationOrLand := true }

@[legal_model] def transferredOnlyCandidate : Interpretation.Candidate RecoveryCase where
  id := "science55-transferred-cash-goods-only"
  provisionId := "cn_06_017:2024-12-25:55.1"
  methods := [.literal]
  basis := { kind := .statutoryText
             sourceTitle := "《中华人民共和国科学技术普及法》第55条"
             scopeNote := "按“相关款物”字面限于已收取的金钱和实物；待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => coveredByReturn .transferredOnly c = true

@[legal_model] def includeTaxCandidate : Interpretation.Candidate RecoveryCase where
  id := "science55-include-tax-saving"
  provisionId := "cn_06_017:2024-12-25:55.1"
  methods := [.literal, .systematic]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "第49、50、55条衔接的扩张假设"
             scopeNote := "假设骗取的税收减免额可解释为应退还的相关款物；仍待法学复核。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => coveredByReturn .includeTax c = true

@[legal_model] def includeAllNonMonetaryCandidate : Interpretation.Candidate RecoveryCase where
  id := "science55-include-qualification-land"
  provisionId := "cn_06_017:2024-12-25:55.1"
  methods := [.systematic, .purposive]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "覆盖全部非款物优惠的限缩救济假设"
             scopeNote := "假设第55条可一并撤销资格或收回用地等非款物优惠；条文未明列，仅作候选。" }
  status := .unverified
  applies := fun _ => True
  holds := fun c => coveredByReturn .includeAllNonMonetary c = true

@[legal_model] def recoveryReadings (_ : RecoveryCase) :
    List (Interpretation.Candidate RecoveryCase) :=
  [transferredOnlyCandidate, includeTaxCandidate, includeAllNonMonetaryCandidate]

@[legal_model] def recoveryReadingsModel :
    LegalModel (RecoveryCase → List (Interpretation.Candidate RecoveryCase)) :=
  LegalModel.mk
    { source := art55p1
      methods := [.literal, .systematic]
      supporting := [⟨art49p2, .relatedProvision, "第49条第2款不仅规定捐赠优惠，还规定投资建设科普场馆设施优惠。"⟩,
        ⟨art50p1, .relatedProvision, "第50条规定科普事业税收优惠，可能产生非款物型减免利益。"⟩]
      conclusion := "“相关款物”对税收减免和资格、用地等非款物优惠的覆盖范围存在三项并列候选解释，均待法学复核。"
      scopeNote := "三项候选均为未核验解释，均不进入现行规则集；本模型不选择任一作为现行结论，不认定规范空白或缺陷。"
      externalFacts := ["具体骗取的科普优惠类型及其经济利益是否可换算为款物。"] }
    recoveryReadings

/-- 防误报；不作为缺陷入库；待法学复核。
税收优惠与资格、用地优惠分别触发不同候选解释的分歧；全部候选未核验。 -/
theorem recoveryCandidates_disagree_and_pending :
    recoveryReadingsModel.expected taxOnlyCase =
      [transferredOnlyCandidate, includeTaxCandidate, includeAllNonMonetaryCandidate] ∧
    Interpretation.DisagreeOn (fun c => c = taxOnlyCase)
      transferredOnlyCandidate.holds includeTaxCandidate.holds ∧
    Interpretation.DisagreeOn (fun c => c = qualificationOnlyCase)
      includeTaxCandidate.holds includeAllNonMonetaryCandidate.holds ∧
    transferredOnlyCandidate.isCurrent = false ∧
    includeTaxCandidate.isCurrent = false ∧
    includeAllNonMonetaryCandidate.isCurrent = false := by
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl⟩
  · refine ⟨taxOnlyCase, rfl, Or.inr ⟨?_, ?_⟩⟩
    · simp [includeTaxCandidate, coveredByReturn, taxOnlyCase]
    · intro h
      simp [transferredOnlyCandidate, coveredByReturn, taxOnlyCase] at h
  · refine ⟨qualificationOnlyCase, rfl, Or.inr ⟨?_, ?_⟩⟩
    · simp [includeAllNonMonetaryCandidate, coveredByReturn, qualificationOnlyCase]
    · intro h
      simp [includeTaxCandidate, coveredByReturn, qualificationOnlyCase] at h

end CnLaw.Semantics.ScienceBenefitRecovery
