import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第三十八条：管制的期限、禁止令与社区矫正

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第三十八条：

管制的期限，为三个月以上二年以下。

判处管制，可以根据犯罪情况，同时禁止犯罪分子在执行期间从事特定活动，进入特定区域、场所，接触特定的人。

对判处管制的犯罪分子，依法实行社区矫正。

违反第二款规定的禁止令的，由公安机关依照《中华人民共和国治安管理处罚法》的规定处罚。

本模块按「期限幅度 → 禁止令 → 社区矫正 → 违反禁止令的处罚」核验第38条：
管制期限依第99条“以上、以下”包括本数核定（三个月以上二年以下 = 3 至 24 个月）；
禁止令为“判处管制 ∧ 根据犯罪情况”的裁量措施；
社区矫正与违反禁止令的处罚分别以“对判处管制的犯罪分子”“违反第二款规定的禁止令”为条件。

本模块不认定立法缺陷。“根据犯罪情况”“从事特定活动，进入特定区域、场所，接触特定的人”“违反第二款规定的禁止令”的认定，
执行机关的分工，与治安管理处罚法的具体衔接，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPublicSurveillanceOrder

open CnLaw CnLaw.Organization

/-! ## 一、第38条第一款：管制期限 3–24 个月 -/

@[legal_model] structure PublicSurveillanceTermFacts where
  /-- 管制期限月数（1 年 = 12 个月）。 -/
  termMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art38TermBounds :
    LegalModel (PublicSurveillanceTermFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 38 "1"
       "管制的期限，为三个月以上二年以下。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以上、以下”包括本数，故三个月以上二年以下为闭区间 3 至 24 个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第38条管制期限须在 3 至 24 个月之间（含本数）。"
     scopeNote := "只核第38条第一款管制期限的闭区间（第99条以上以下包括本数）。"
     assumptions := ["一年按12个月折算，管制期限以整月表示。"]
     externalFacts := ["拟判处的管制期限月数。"] },
   fun f => FactStatus.ofBool (decide (3 ≤ f.termMonths ∧ f.termMonths ≤ 2 * 12))⟩

theorem art38_term_bounds_iff (f : PublicSurveillanceTermFacts) :
    art38TermBounds.expected f = .established ↔
      3 ≤ f.termMonths ∧ f.termMonths ≤ 2 * 12 := by
  unfold art38TermBounds
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art38_term_bounds_negated_iff (f : PublicSurveillanceTermFacts) :
    art38TermBounds.expected f = .negated ↔
      f.termMonths < 3 ∨ 2 * 12 < f.termMonths := by
  unfold art38TermBounds
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art38_term_bounds_edges :
    art38TermBounds.expected ⟨2⟩ = .negated ∧
    art38TermBounds.expected ⟨3⟩ = .established ∧
    art38TermBounds.expected ⟨24⟩ = .established ∧
    art38TermBounds.expected ⟨25⟩ = .negated := by
  decide

/-! ## 二、第38条第二款：禁止令 -/

@[legal_model] structure ProhibitionOrderFacts where
  /-- 判处管制。 -/
  sentencedToPublicSurveillance : FactStatus
  /-- 根据犯罪情况。 -/
  basedOnCrimeCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38ProhibitionOrder :
    LegalModel (ProhibitionOrderFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 38 "2"
       "判处管制，可以根据犯罪情况，同时禁止犯罪分子在执行期间从事特定活动，进入特定区域、场所，接触特定的人。"
     methods := [.literal]
     conclusion := "判处管制 ∧ 根据犯罪情况的，第38条第二款可以同时禁止犯罪分子在执行期间从事特定活动，进入特定区域、场所，接触特定的人；二要件之一不成立的不适用本款。"
     scopeNote := "只核第38条第二款禁止令的要件（“可以”的裁量）：判处管制、根据犯罪情况的认定，禁止内容的范围与期限由外部事实或有权解释核定。"
     externalFacts := ["是否判处管制，是否根据犯罪情况适用禁止令。"] },
   fun f => f.sentencedToPublicSurveillance.and f.basedOnCrimeCircumstances⟩

theorem art38_prohibition_order_iff (f : ProhibitionOrderFacts) :
    art38ProhibitionOrder.expected f = .established ↔
      f.sentencedToPublicSurveillance = .established ∧
        f.basedOnCrimeCircumstances = .established := by
  unfold art38ProhibitionOrder
  simp only [FactStatus.and_eq_established_iff]

theorem art38_prohibition_order_negated_iff (f : ProhibitionOrderFacts) :
    art38ProhibitionOrder.expected f = .negated ↔
      f.sentencedToPublicSurveillance = .negated ∨
        f.basedOnCrimeCircumstances = .negated := by
  unfold art38ProhibitionOrder
  simp only [FactStatus.and_eq_negated_iff]

theorem art38_prohibition_order_edges :
    art38ProhibitionOrder.expected ⟨.established, .established⟩ = .established ∧
    art38ProhibitionOrder.expected ⟨.negated, .established⟩ = .negated ∧
    art38ProhibitionOrder.expected ⟨.established, .negated⟩ = .negated ∧
    art38ProhibitionOrder.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第38条第三款：社区矫正 -/

@[legal_model] structure CommunityCorrectionFacts where
  /-- 对判处管制的犯罪分子。 -/
  sentencedToPublicSurveillance : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38CommunityCorrection :
    LegalModel (CommunityCorrectionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 38 "3"
       "对判处管制的犯罪分子，依法实行社区矫正。"
     methods := [.literal]
     conclusion := "对判处管制的犯罪分子的，第38条第三款依法实行社区矫正的适用条件成立；否则不适用。"
     scopeNote := "只核第38条第三款社区矫正的适用对象：“判处管制的犯罪分子”的认定与社区矫正的具体实施由外部事实或有权解释核定。"
     externalFacts := ["是否判处管制的犯罪分子。"] },
   fun f => f.sentencedToPublicSurveillance⟩

theorem art38_community_correction_iff (f : CommunityCorrectionFacts) :
    art38CommunityCorrection.expected f = .established ↔
      f.sentencedToPublicSurveillance = .established := by
  unfold art38CommunityCorrection
  rfl

theorem art38_community_correction_negated_iff (f : CommunityCorrectionFacts) :
    art38CommunityCorrection.expected f = .negated ↔
      f.sentencedToPublicSurveillance = .negated := by
  unfold art38CommunityCorrection
  rfl

theorem art38_community_correction_edges :
    art38CommunityCorrection.expected ⟨.established⟩ = .established ∧
    art38CommunityCorrection.expected ⟨.negated⟩ = .negated ∧
    art38CommunityCorrection.expected ⟨.undetermined⟩ = .undetermined := by
  decide

/-! ## 四、第38条第四款：违反禁止令的处罚 -/

@[legal_model] structure ProhibitionViolationFacts where
  /-- 违反第二款规定的禁止令。 -/
  violatesProhibitionOrder : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art38ProhibitionViolationPenalty :
    LegalModel (ProhibitionViolationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 38 "4"
       "违反第二款规定的禁止令的，由公安机关依照《中华人民共和国治安管理处罚法》的规定处罚。"
     methods := [.literal]
     conclusion := "违反第二款规定的禁止令的，第38条第四款由公安机关依照《中华人民共和国治安管理处罚法》的规定处罚的适用条件成立；否则不适用。"
     scopeNote := "只核第38条第四款“违反第二款规定的禁止令的”这一适用条件：违反禁止令的认定、公安机关于治安管理处罚法下的具体处罚由外部事实或有权解释核定。"
     externalFacts := ["是否违反第二款规定的禁止令。"] },
   fun f => f.violatesProhibitionOrder⟩

theorem art38_prohibition_violation_penalty_iff (f : ProhibitionViolationFacts) :
    art38ProhibitionViolationPenalty.expected f = .established ↔
      f.violatesProhibitionOrder = .established := by
  unfold art38ProhibitionViolationPenalty
  rfl

theorem art38_prohibition_violation_penalty_negated_iff (f : ProhibitionViolationFacts) :
    art38ProhibitionViolationPenalty.expected f = .negated ↔
      f.violatesProhibitionOrder = .negated := by
  unfold art38ProhibitionViolationPenalty
  rfl

theorem art38_prohibition_violation_penalty_edges :
    art38ProhibitionViolationPenalty.expected ⟨.established⟩ = .established ∧
    art38ProhibitionViolationPenalty.expected ⟨.negated⟩ = .negated ∧
    art38ProhibitionViolationPenalty.expected ⟨.undetermined⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art38TermBounds.reading.source.provision.article.base,
        art38TermBounds.reading.source.provision.paragraph),
      (art38ProhibitionOrder.reading.source.provision.article.base,
        art38ProhibitionOrder.reading.source.provision.paragraph),
      (art38CommunityCorrection.reading.source.provision.article.base,
        art38CommunityCorrection.reading.source.provision.paragraph),
      (art38ProhibitionViolationPenalty.reading.source.provision.article.base,
        art38ProhibitionViolationPenalty.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(38, "1"), (38, "2"), (38, "3"), (38, "4")] := rfl

-- 核对辅助法源条号（第99条），防止辅助法源条文错位。
example : art38TermBounds.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalPublicSurveillanceOrder
