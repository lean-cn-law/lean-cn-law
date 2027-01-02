import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第一百条：前科报告义务

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第一百条：

第一款：依法受过刑事处罚的人，在入伍、就业的时候，应当如实向有关单位报告自己曾受过刑事处罚，不得隐瞒。

第二款：犯罪的时候不满十八周岁被判处五年有期徒刑以下刑罚的人，免除前款规定的报告义务。

本模块按「前科报告义务 → 免除报告义务的数值阈值」核验第100条：
第一款义务要件为“依法受过刑事处罚 ∧ 在入伍、就业的时候”；
第二款免除要件为“犯罪的时候不满十八周岁 ∧ 被判处五年有期徒刑以下刑罚”；
并数值化“不满十八周岁”（年龄 < 18）与“五年有期徒刑以下”（有期徒刑月数 ≤ 60，第99条“以下”包括本数）。
“如实报告”“不得隐瞒”“入伍、就业”“有关单位”的认定与违反义务的后果不在本模型。

本模块不认定立法缺陷。“依法受过刑事处罚”“入伍、就业”“不满十八周岁”“五年有期徒刑以下刑罚”的认定，
均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalPriorConvictionReport

open CnLaw CnLaw.Organization

/-! ## 一、第100条第一款：前科报告义务 -/

@[legal_model] structure PriorConvictionReportFacts where
  /-- 依法受过刑事处罚。 -/
  hasSufferedCriminalPunishment : FactStatus
  /-- 在入伍、就业的时候。 -/
  duringEnlistmentOrEmployment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art100ReportObligation :
    LegalModel (PriorConvictionReportFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 100 "1"
       "依法受过刑事处罚的人，在入伍、就业的时候，应当如实向有关单位报告自己曾受过刑事处罚，不得隐瞒。"
     methods := [.literal]
     conclusion := "依法受过刑事处罚 ∧ 在入伍、就业的时候的，第100条第一款前科报告义务成立；二要件之一不成立的不成立。"
     scopeNote := "只核第100条第一款前科报告义务的构成要件：“依法受过刑事处罚”“入伍、就业”的认定由外部事实或有权解释核定；“如实报告”“不得隐瞒”及违反义务的后果不在本模型。"
     externalFacts := ["是否依法受过刑事处罚，是否在入伍、就业的时候。"] },
   fun f => f.hasSufferedCriminalPunishment.and f.duringEnlistmentOrEmployment⟩

theorem art100_report_obligation_iff (f : PriorConvictionReportFacts) :
    art100ReportObligation.expected f = .established ↔
      f.hasSufferedCriminalPunishment = .established ∧
        f.duringEnlistmentOrEmployment = .established := by
  unfold art100ReportObligation
  simp only [FactStatus.and_eq_established_iff]

theorem art100_report_obligation_negated_iff (f : PriorConvictionReportFacts) :
    art100ReportObligation.expected f = .negated ↔
      f.hasSufferedCriminalPunishment = .negated ∨
        f.duringEnlistmentOrEmployment = .negated := by
  unfold art100ReportObligation
  simp only [FactStatus.and_eq_negated_iff]

theorem art100_report_obligation_edges :
    art100ReportObligation.expected ⟨.established, .established⟩ = .established ∧
    art100ReportObligation.expected ⟨.negated, .established⟩ = .negated ∧
    art100ReportObligation.expected ⟨.established, .negated⟩ = .negated ∧
    art100ReportObligation.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 二、第100条第二款：免除报告义务的构成要件 -/

@[legal_model] structure PriorConvictionExemptionFacts where
  /-- 犯罪的时候不满十八周岁。 -/
  committedCrimeUnder18 : FactStatus
  /-- 被判处五年有期徒刑以下刑罚。 -/
  sentencedUpToFiveYears : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art100ReportExemption :
    LegalModel (PriorConvictionExemptionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 100 "2"
       "犯罪的时候不满十八周岁被判处五年有期徒刑以下刑罚的人，免除前款规定的报告义务。"
     methods := [.literal]
     conclusion := "犯罪的时候不满十八周岁 ∧ 被判处五年有期徒刑以下刑罚的，第100条第二款免除前款规定的报告义务成立；二要件之一不成立的不成立。"
     scopeNote := "只核第100条第二款免除报告义务的构成要件：“犯罪的时候不满十八周岁”“五年有期徒刑以下刑罚”的认定由外部事实或有权解释核定。"
     externalFacts := ["犯罪的时候是否不满十八周岁，是否被判处五年有期徒刑以下刑罚。"] },
   fun f => f.committedCrimeUnder18.and f.sentencedUpToFiveYears⟩

theorem art100_report_exemption_iff (f : PriorConvictionExemptionFacts) :
    art100ReportExemption.expected f = .established ↔
      f.committedCrimeUnder18 = .established ∧
        f.sentencedUpToFiveYears = .established := by
  unfold art100ReportExemption
  simp only [FactStatus.and_eq_established_iff]

theorem art100_report_exemption_negated_iff (f : PriorConvictionExemptionFacts) :
    art100ReportExemption.expected f = .negated ↔
      f.committedCrimeUnder18 = .negated ∨
        f.sentencedUpToFiveYears = .negated := by
  unfold art100ReportExemption
  simp only [FactStatus.and_eq_negated_iff]

theorem art100_report_exemption_edges :
    art100ReportExemption.expected ⟨.established, .established⟩ = .established ∧
    art100ReportExemption.expected ⟨.negated, .established⟩ = .negated ∧
    art100ReportExemption.expected ⟨.established, .negated⟩ = .negated ∧
    art100ReportExemption.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第100条第二款数值阈值：不满十八周岁与五年有期徒刑以下 -/

@[legal_model] structure PriorConvictionAgeFacts where
  /-- 犯罪时的年龄（周岁）。 -/
  ageAtCrimeYears : Nat
  deriving DecidableEq, Repr

@[legal_model] def art100AgeThreshold :
    LegalModel (PriorConvictionAgeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 100 "2"
       "犯罪的时候不满十八周岁"
     methods := [.literal]
     conclusion := "犯罪时年龄不满 18 周岁的，属于第100条第二款“犯罪的时候不满十八周岁”；年龄已满 18 周岁的不属于。"
     scopeNote := "只核第100条第二款“不满十八周岁”的年龄阈值（<18 周岁）。"
     externalFacts := ["犯罪时年龄（周岁）。"] },
   fun f => FactStatus.ofBool (decide (f.ageAtCrimeYears < 18))⟩

theorem art100_age_threshold_iff (f : PriorConvictionAgeFacts) :
    art100AgeThreshold.expected f = .established ↔ f.ageAtCrimeYears < 18 := by
  unfold art100AgeThreshold
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art100_age_threshold_negated_iff (f : PriorConvictionAgeFacts) :
    art100AgeThreshold.expected f = .negated ↔ 18 ≤ f.ageAtCrimeYears := by
  unfold art100AgeThreshold
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art100_age_threshold_edges :
    art100AgeThreshold.expected ⟨17⟩ = .established ∧
    art100AgeThreshold.expected ⟨18⟩ = .negated := by
  decide

@[legal_model] structure PriorConvictionSentenceFacts where
  /-- 被判处有期徒刑的刑期（月，1 年 = 12 个月）。 -/
  sentencedMonths : Nat
  deriving DecidableEq, Repr

@[legal_model] def art100SentenceThreshold :
    LegalModel (PriorConvictionSentenceFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 100 "2"
       "被判处五年有期徒刑以下刑罚"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 99 "1"
         "本法所称以上、以下、以内，包括本数。",
         .relatedProvision,
         "第99条明定“以下”包括本数，故五年有期徒刑以下以60个月为上界且包括60个月。"⟩]
     methods := [.literal, .systematic]
     conclusion := "被判处有期徒刑月数 ≤ 60（五年以下，含本数）的，属于第100条第二款“被判处五年有期徒刑以下刑罚”；超过 60 个月的不属于。"
     scopeNote := "只核第100条第二款“五年有期徒刑以下”的有期徒刑月数上界（≤60 个月，第99条“以下”包括本数）；其他刑种不在本模型的数值域内。"
     assumptions := ["一年按12个月折算，有期徒刑以整月表示。"]
     externalFacts := ["被判处有期徒刑的刑期月数。"] },
   fun f => FactStatus.ofBool (decide (f.sentencedMonths ≤ 60))⟩

theorem art100_sentence_threshold_iff (f : PriorConvictionSentenceFacts) :
    art100SentenceThreshold.expected f = .established ↔ f.sentencedMonths ≤ 60 := by
  unfold art100SentenceThreshold
  simp only [FactStatus.ofBool_eq_established_iff, decide_eq_true_eq]

theorem art100_sentence_threshold_negated_iff (f : PriorConvictionSentenceFacts) :
    art100SentenceThreshold.expected f = .negated ↔ 60 < f.sentencedMonths := by
  unfold art100SentenceThreshold
  simp only [FactStatus.ofBool_eq_negated_iff, decide_eq_false_iff_not]
  omega

theorem art100_sentence_threshold_edges :
    art100SentenceThreshold.expected ⟨59⟩ = .established ∧
    art100SentenceThreshold.expected ⟨60⟩ = .established ∧
    art100SentenceThreshold.expected ⟨61⟩ = .negated := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art100ReportObligation.reading.source.provision.article.base,
        art100ReportObligation.reading.source.provision.paragraph),
      (art100ReportExemption.reading.source.provision.article.base,
        art100ReportExemption.reading.source.provision.paragraph),
      (art100AgeThreshold.reading.source.provision.article.base,
        art100AgeThreshold.reading.source.provision.paragraph),
      (art100SentenceThreshold.reading.source.provision.article.base,
        art100SentenceThreshold.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(100, "1"), (100, "2"), (100, "2"), (100, "2")] := rfl

-- 核对辅助法源条号（第99条）。
example : art100SentenceThreshold.supporting.map
    (fun s => s.provision.article.base) = [99] := rfl

end CnLaw.Semantics.CriminalPriorConvictionReport
