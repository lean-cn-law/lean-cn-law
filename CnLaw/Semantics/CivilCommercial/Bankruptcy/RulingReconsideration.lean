import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业破产法》第六十六条：对法院裁定的复议申请

现行《中华人民共和国企业破产法》（`cn_03_020`，2006-08-27 通过，2007-06-01 施行）第六十六条：

债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。

第65条第一款裁定不设债权额门槛，第二款裁定须达半数。两类债权人都须对裁定不服，
并在法定十五日内向作出裁定的人民法院申请。另查复议期间不停止执行的效果。
-/

namespace CnLaw.Semantics.Bankruptcy.RulingReconsideration

open CnLaw CnLaw.Organization

inductive RulingKind where
  | paragraphOne
  | paragraphTwo
  | other
  | unclassified
  deriving DecidableEq, Repr

@[legal_model] structure RulingReconsiderationFacts where
  /-- 第65条第一款、第二款、其他裁定，或种类待核。 -/
  kind : RulingKind
  /-- 申请人债权额与无财产担保债权总额，按分计。金额待核用 none。 -/
  amounts : Option (Nat × Nat)
  /-- 申请人系债权人。 -/
  isCreditor : FactStatus
  /-- 申请人对该裁定不服。 -/
  objectsToRuling : FactStatus
  /-- 自裁定宣布之日或收到通知之日起，依法折算的天数。 -/
  applicationDays : Nat
  deriving DecidableEq, Repr

@[legal_model] def art66RulingThreshold :
    LegalModel (RulingReconsiderationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_020", "2007-06-01"⟩ 66 "1"
       "债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。"
     methods := [.literal]
     conclusion := "第65条第一款裁定直接通过本项，第二款裁定要求债权额达到无财产担保债权总额的二分之一。"
     scopeNote := "本项只核裁定种类和适用的金额门槛。分母为零时比例无法计算，留待核实。"
     externalFacts := ["裁定种类、债权额和无财产担保债权总额。"] },
   fun f =>
     match f.kind with
     | .paragraphOne => .established
     | .paragraphTwo =>
       match f.amounts with
       | some (claim, total + 1) => .ofBool (decide (2 * claim ≥ total + 1))
       | _ => .undetermined
     | .other => .negated
     | .unclassified => .undetermined⟩

theorem art66_ruling_threshold_iff (f : RulingReconsiderationFacts) :
    art66RulingThreshold.expected f = .established ↔
      f.kind = .paragraphOne ∨ (f.kind = .paragraphTwo ∧
        ∃ c t, f.amounts = some (c, t + 1) ∧ 2 * c ≥ t + 1) := by
  rcases f with ⟨kind, amounts, _, _, _⟩
  cases kind <;> simp [art66RulingThreshold]
  rcases amounts with _ | ⟨c, _ | t⟩ <;> simp [FactStatus.ofBool_eq_established_iff, and_assoc]

theorem art66_ruling_threshold_negated_iff (f : RulingReconsiderationFacts) :
    art66RulingThreshold.expected f = .negated ↔
      f.kind = .other ∨ (f.kind = .paragraphTwo ∧
        ∃ c t, f.amounts = some (c, t + 1) ∧ 2 * c < t + 1) := by
  rcases f with ⟨kind, amounts, _, _, _⟩
  cases kind <;> simp [art66RulingThreshold]
  rcases amounts with _ | ⟨c, _ | t⟩ <;> simp [FactStatus.ofBool_eq_negated_iff, and_assoc]

theorem art66_ruling_threshold_edges :
    art66RulingThreshold.expected ⟨.paragraphOne, (some (100, 1000)), .established, .established, 10⟩ = .established ∧
    art66RulingThreshold.expected ⟨.paragraphTwo, (some (100, 1000)), .established, .established, 10⟩ = .negated ∧
    art66RulingThreshold.expected ⟨.paragraphOne, none, .established, .established, 15⟩ = .established ∧
    art66RulingThreshold.expected ⟨.paragraphOne, (some (499, 1000)), .established, .established, 16⟩ = .established ∧
    art66RulingThreshold.expected ⟨.paragraphTwo, (some (499, 1000)), .established, .established, 15⟩ = .negated ∧
    art66RulingThreshold.expected ⟨.paragraphTwo, (some (500, 1000)), .established, .established, 15⟩ = .established ∧
    art66RulingThreshold.expected ⟨.paragraphTwo, (some (500, 1000)), .established, .established, 16⟩ = .established ∧
    art66RulingThreshold.expected ⟨.paragraphTwo, (some (501, 1000)), .established, .established, 14⟩ = .established ∧
    art66RulingThreshold.expected ⟨.paragraphTwo, (some (500, 1001)), .established, .established, 10⟩ = .negated ∧
    art66RulingThreshold.expected ⟨.paragraphTwo, (some (501, 1001)), .established, .established, 10⟩ = .established ∧
    art66RulingThreshold.expected ⟨.paragraphTwo, (some (0, 0)), .established, .established, 10⟩ = .undetermined ∧
    art66RulingThreshold.expected ⟨.paragraphTwo, none, .established, .established, 10⟩ = .undetermined ∧
    art66RulingThreshold.expected ⟨.other, (some (500, 1000)), .established, .established, 15⟩ = .negated ∧
    art66RulingThreshold.expected ⟨.unclassified, (some (500, 1000)), .established, .established, 15⟩ = .undetermined := by decide

@[legal_model] def art66RulingReconsideration :
    LegalModel (RulingReconsiderationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_020", "2007-06-01"⟩ 66 "1"
       "债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。"
     methods := [.literal]
     conclusion := "符合相应裁定条件的债权人对裁定不服，在十五日内可以向作出裁定的人民法院申请复议。"
     scopeNote := "核验向该法院提出申请的权利，不判断是否已经申请。起算事件、期间计算和顺延由外部核实。"
     externalFacts := ["裁定种类、相关金额、债权人身份、不服事实和依法折算的天数。"] },
   fun f => (art66RulingThreshold.expected f).and
     (f.isCreditor.and (f.objectsToRuling.and
       (.ofBool (decide (f.applicationDays ≤ 15)))))⟩

theorem art66_ruling_reconsideration_iff (f : RulingReconsiderationFacts) :
    art66RulingReconsideration.expected f = .established ↔
      art66RulingThreshold.expected f = .established ∧ f.isCreditor = .established ∧
      f.objectsToRuling = .established ∧ f.applicationDays ≤ 15 := by
  simp [art66RulingReconsideration, FactStatus.and_eq_established_iff,
    FactStatus.ofBool_eq_established_iff]

theorem art66_ruling_reconsideration_negated_iff (f : RulingReconsiderationFacts) :
    art66RulingReconsideration.expected f = .negated ↔
      art66RulingThreshold.expected f = .negated ∨ f.isCreditor = .negated ∨
      f.objectsToRuling = .negated ∨ 15 < f.applicationDays := by
  simp [art66RulingReconsideration, FactStatus.and_eq_negated_iff,
    FactStatus.ofBool_eq_negated_iff]

theorem art66_first_ignores_amounts (f : RulingReconsiderationFacts) (a : Option (Nat × Nat)) :
    art66RulingReconsideration.expected {f with kind := .paragraphOne, amounts := a} =
      art66RulingReconsideration.expected {f with kind := .paragraphOne} := rfl

theorem art66_ruling_reconsideration_edges :
    art66RulingReconsideration.expected ⟨.paragraphOne, (some (100, 1000)), .established, .established, 10⟩ = .established ∧
    art66RulingReconsideration.expected ⟨.paragraphTwo, (some (100, 1000)), .established, .established, 10⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.paragraphOne, none, .established, .established, 15⟩ = .established ∧
    art66RulingReconsideration.expected ⟨.paragraphOne, (some (499, 1000)), .established, .established, 16⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.paragraphTwo, (some (499, 1000)), .established, .established, 15⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.paragraphTwo, (some (500, 1000)), .established, .established, 15⟩ = .established ∧
    art66RulingReconsideration.expected ⟨.paragraphTwo, (some (500, 1000)), .established, .established, 16⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.paragraphTwo, (some (501, 1000)), .established, .established, 14⟩ = .established ∧
    art66RulingReconsideration.expected ⟨.paragraphTwo, (some (500, 1001)), .established, .established, 10⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.paragraphTwo, (some (501, 1001)), .established, .established, 10⟩ = .established ∧
    art66RulingReconsideration.expected ⟨.paragraphTwo, (some (0, 0)), .established, .established, 10⟩ = .undetermined ∧
    art66RulingReconsideration.expected ⟨.paragraphTwo, none, .established, .established, 10⟩ = .undetermined ∧
    art66RulingReconsideration.expected ⟨.other, (some (500, 1000)), .established, .established, 15⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.unclassified, (some (500, 1000)), .established, .established, 15⟩ = .undetermined ∧
    art66RulingReconsideration.expected ⟨.paragraphOne, (some (100, 1000)), .established, .negated, 10⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.paragraphOne, (some (100, 1000)), .negated, .established, 10⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.paragraphOne, (some (100, 1000)), .undetermined, .established, 10⟩ = .undetermined ∧
    art66RulingReconsideration.expected ⟨.paragraphOne, (some (100, 1000)), .established, .undetermined, 10⟩ = .undetermined := by decide

@[legal_model] structure ReconsiderationPeriod where
  /-- 本条复议期间已经开始。 -/
  began : FactStatus
  /-- 该复议期间已经结束。 -/
  ended : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66NoAutomaticStay :
    LegalModel (ReconsiderationPeriod → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_020", "2007-06-01"⟩ 66 "1"
       "债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。"
     methods := [.literal]
     conclusion := "复议期间，裁定的执行不因本条复议而停止。"
     scopeNote := "独立判断本条复议的效果。不核定其他停止执行事由或实际执行进展。"
     externalFacts := ["复议期间是否已开始、是否已结束。"] },
   fun f => f.began.and (f.ended.not)⟩

theorem art66_no_automatic_stay_iff (f : ReconsiderationPeriod) :
    art66NoAutomaticStay.expected f = .established ↔
      f.began = .established ∧
      f.ended = .negated := by
  unfold art66NoAutomaticStay
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art66_no_automatic_stay_negated_iff (f : ReconsiderationPeriod) :
    art66NoAutomaticStay.expected f = .negated ↔
      f.began = .negated ∨
      f.ended = .established := by
  unfold art66NoAutomaticStay
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art66_no_automatic_stay_edges :
    art66NoAutomaticStay.expected ⟨.established, .negated⟩ = .established ∧
    art66NoAutomaticStay.expected ⟨.established, .established⟩ = .negated ∧
    art66NoAutomaticStay.expected ⟨.negated, .negated⟩ = .negated ∧
    art66NoAutomaticStay.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art66NoAutomaticStay.expected ⟨.established, .undetermined⟩ = .undetermined := by decide

example :
    [art66RulingThreshold.reading.source,
     art66RulingReconsideration.reading.source,
     art66NoAutomaticStay.reading.source].map
      (fun r => (r.provision.article.base, r.provision.paragraph)) =
    [(66, "1"), (66, "1"), (66, "1")] := rfl

end CnLaw.Semantics.Bankruptcy.RulingReconsideration
