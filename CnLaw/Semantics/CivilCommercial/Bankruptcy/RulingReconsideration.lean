import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业破产法》第六十六条：对法院裁定的复议申请

现行《中华人民共和国企业破产法》（`cn_03_020`，2006-08-27 通过，2007-06-01 施行）第六十六条：

债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。

本模块核验第66条：符合主体条件且所代表无财产担保债权额占无财产担保债权总额二分之一以上（2×代表额 ≥ 总额，且总额 > 0）的债权人对第65条裁定不服 ∧ 自裁定宣布之日或收到通知之日起十五日内（申请天数 ≤ 15）向该人民法院申请复议 ∧ 复议期间不停止裁定执行 → 第66条要求成立。
主体分支、期限与复议效果的认定，不在本模型。

本模块不认定立法缺陷。上述概念的认定，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Bankruptcy.RulingReconsideration

open CnLaw CnLaw.Organization

@[legal_model] structure RulingReconsiderationFacts where
  /-- 债权人（一般债权人对第65条第1款裁定／占无财产担保债权总额二分之一以上债权人对第65条第2款裁定）对相关裁定不服。 -/
  creditorDissatisfiedWithArticle65Ruling : FactStatus
  /-- 所代表无财产担保债权额（单位：分）。 -/
  representedUnsecuredClaimsFen : Nat
  /-- 无财产担保债权总额（单位：分）。 -/
  totalUnsecuredClaimsFen : Nat
  /-- 自裁定宣布之日或者收到通知之日起的申请天数。 -/
  applicationDays : Nat
  /-- 复议期间不停止裁定的执行。 -/
  reconsiderationDoesNotSuspendExecution : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art66RulingReconsideration :
    LegalModel (RulingReconsiderationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_020", "2007-06-01"⟩ 66 "1"
       "债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。"
     methods := [.literal]
     conclusion := "符合主体条件的债权人对第65条裁定不服 ∧ 无财产担保债权总额大于零且所代表债权额两倍达总额以上 ∧ 申请天数不超过十五日 ∧ 复议期间不停止裁定执行的，第66条要求成立；任一要件不成立的不成立。"
     scopeNote := "只核第66条三要件：主体资格、债权比例（2×代表额 ≥ 总额 且 总额>0，以分计）与十五日申请期限（申请天数≤15）及复议不停止执行的认定由外部事实或有权解释核定。"
     externalFacts := ["是否债权人对第65条第1款裁定不服或占无财产担保债权总额二分之一以上债权人对第65条第2款裁定不服，所代表与总额债权额（分），申请天数，是否复议期间不停止裁定执行。"] },
   fun f =>
     ((f.creditorDissatisfiedWithArticle65Ruling.and
        (.ofBool (decide (0 < f.totalUnsecuredClaimsFen ∧
          2 * f.representedUnsecuredClaimsFen ≥ f.totalUnsecuredClaimsFen)))).and
        (.ofBool (decide (f.applicationDays ≤ 15)))).and
        f.reconsiderationDoesNotSuspendExecution⟩

theorem art66_ruling_reconsideration_iff (f : RulingReconsiderationFacts) :
    art66RulingReconsideration.expected f = .established ↔
      (f.creditorDissatisfiedWithArticle65Ruling = .established ∧
        0 < f.totalUnsecuredClaimsFen ∧
        2 * f.representedUnsecuredClaimsFen ≥ f.totalUnsecuredClaimsFen ∧
        f.applicationDays ≤ 15 ∧
        f.reconsiderationDoesNotSuspendExecution = .established) := by
  have hb (b : Bool) : FactStatus.ofBool b = .established ↔ b = true := by
    cases b <;> decide
  have hd : (decide (0 < f.totalUnsecuredClaimsFen ∧
      2 * f.representedUnsecuredClaimsFen ≥ f.totalUnsecuredClaimsFen) = true) ↔
      (0 < f.totalUnsecuredClaimsFen ∧
        2 * f.representedUnsecuredClaimsFen ≥ f.totalUnsecuredClaimsFen) := by
    simp
  have ht : (decide (f.applicationDays ≤ 15) = true) ↔ f.applicationDays ≤ 15 := by
    simp
  simp only [art66RulingReconsideration, FactStatus.and_eq_established_iff, hb, hd, ht, and_assoc]

theorem art66_ruling_reconsideration_negated_iff (f : RulingReconsiderationFacts) :
    art66RulingReconsideration.expected f = .negated ↔
      (f.creditorDissatisfiedWithArticle65Ruling = .negated ∨
        ¬(0 < f.totalUnsecuredClaimsFen ∧
          2 * f.representedUnsecuredClaimsFen ≥ f.totalUnsecuredClaimsFen) ∨
        15 < f.applicationDays ∨
        f.reconsiderationDoesNotSuspendExecution = .negated) := by
  have hbn (b : Bool) : FactStatus.ofBool b = .negated ↔ b = false := by
    cases b <;> decide
  have hd : (decide (0 < f.totalUnsecuredClaimsFen ∧
      2 * f.representedUnsecuredClaimsFen ≥ f.totalUnsecuredClaimsFen) = false) ↔
      ¬(0 < f.totalUnsecuredClaimsFen ∧
        2 * f.representedUnsecuredClaimsFen ≥ f.totalUnsecuredClaimsFen) := by
    simp
  have ht : (decide (f.applicationDays ≤ 15) = false) ↔ 15 < f.applicationDays := by
    simp
  simp only [art66RulingReconsideration, FactStatus.and_eq_negated_iff, hbn, hd, ht, or_assoc]

theorem art66_ruling_reconsideration_edges :
    art66RulingReconsideration.expected ⟨.established, 500, 1000, 15, .established⟩ = .established ∧
    art66RulingReconsideration.expected ⟨.established, 499, 1000, 15, .established⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.established, 500, 0, 15, .established⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.established, 500, 1000, 16, .established⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.negated, 500, 1000, 15, .established⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.established, 500, 1000, 15, .negated⟩ = .negated ∧
    art66RulingReconsideration.expected ⟨.undetermined, 500, 1000, 15, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art66RulingReconsideration.reading.source.provision.article.base,
        art66RulingReconsideration.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(66, "1")] := rfl

end CnLaw.Semantics.Bankruptcy.RulingReconsideration
