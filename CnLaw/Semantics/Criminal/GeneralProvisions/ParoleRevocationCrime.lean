import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第八十六条：假释撤销

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第八十六条：

第一款：被假释的犯罪分子，在假释考验期限内犯新罪，应当撤销假释，依照本法第七十一条的规定实行数罪并罚。

第二款：在假释考验期限内，发现被假释的犯罪分子在判决宣告以前还有其他罪没有判决的，应当撤销假释，依照本法第七十条的规定实行数罪并罚。

第三款：被假释的犯罪分子，在假释考验期限内，有违反法律、行政法规或者国务院有关部门关于假释的监督管理规定的行为，尚未构成新的犯罪的，应当依照法定程序撤销假释，收监执行未执行完毕的刑罚。

本模块按「撤销假释事由 → 撤销后处理档次」核验第86条：
第一、二款事由为“假释考验期限内犯新罪 ∨ 发现判决宣告以前还有其他罪没有判决”（撤销假释并依第71条或第70条数罪并罚）；
第三款事由为“违反假释监督管理规定的行为 ∧ 尚未构成新的犯罪”（依照法定程序撤销假释，收监执行未执行完毕的刑罚）；
撤销假释后的处理分两档（两档互斥）：数罪并罚档与收监执行未执行完毕刑罚档。
第70条、第71条数罪并罚的具体规则、第85条考验期满的处理不在本模型。

本模块不认定立法缺陷。“假释考验期限内”“犯新罪”“发现判决宣告以前还有其他罪没有判决”“违反假释监督管理规定”“尚未构成新的犯罪”
的认定、数罪并罚与刑期计算，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalParoleRevocation

open CnLaw CnLaw.Organization

/-! ## 一、第86条第一、二款：犯新罪或者发现漏罪的事由 -/

@[legal_model] structure ParoleRevocationNewCrimeFacts where
  /-- 假释考验期限内犯新罪。 -/
  commitsNewCrimeDuringParolePeriod : FactStatus
  /-- 发现判决宣告以前还有其他罪没有判决。 -/
  discoversUndisclosedPriorCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art86NewCrimeGrounds :
    LegalModel (ParoleRevocationNewCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 86 "1"
       "被假释的犯罪分子，在假释考验期限内犯新罪，应当撤销假释，依照本法第七十一条的规定实行数罪并罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 86 "2"
         "在假释考验期限内，发现被假释的犯罪分子在判决宣告以前还有其他罪没有判决的，应当撤销假释，依照本法第七十条的规定实行数罪并罚。",
         .relatedProvision,
         "第86条第二款与第一款同为应当撤销假释并数罪并罚的事由（分别依第70条、第71条）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "假释考验期限内犯新罪 ∨ 发现判决宣告以前还有其他罪没有判决的，第86条第一、二款应当撤销假释的事由成立；二者均不成立的不成立。"
     scopeNote := "只核第86条第一、二款应当撤销假释的事由（第一、二款分别依第71条、第70条数罪并罚）；“假释考验期限内”“犯新罪”“发现漏罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["假释考验期限内是否犯新罪，是否发现判决宣告以前还有其他罪没有判决。"] },
   fun f =>
     f.commitsNewCrimeDuringParolePeriod.or f.discoversUndisclosedPriorCrime⟩

theorem art86_new_crime_grounds_iff (f : ParoleRevocationNewCrimeFacts) :
    art86NewCrimeGrounds.expected f = .established ↔
      (f.commitsNewCrimeDuringParolePeriod = .established ∨
        f.discoversUndisclosedPriorCrime = .established) := by
  unfold art86NewCrimeGrounds
  simp only [FactStatus.or_eq_established_iff]

theorem art86_new_crime_grounds_negated_iff (f : ParoleRevocationNewCrimeFacts) :
    art86NewCrimeGrounds.expected f = .negated ↔
      (f.commitsNewCrimeDuringParolePeriod = .negated ∧
        f.discoversUndisclosedPriorCrime = .negated) := by
  unfold art86NewCrimeGrounds
  simp only [FactStatus.or_eq_negated_iff]

theorem art86_new_crime_grounds_edges :
    art86NewCrimeGrounds.expected ⟨.established, .negated⟩ = .established ∧
    art86NewCrimeGrounds.expected ⟨.negated, .established⟩ = .established ∧
    art86NewCrimeGrounds.expected ⟨.negated, .negated⟩ = .negated ∧
    art86NewCrimeGrounds.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art86NewCrimeGrounds.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第86条第三款：违反假释监督管理规定且尚未构成新罪的事由 -/

@[legal_model] structure ParoleRevocationViolationFacts where
  /-- 有违反法律、行政法规或者国务院有关部门关于假释的监督管理规定的行为。 -/
  violatesParoleSupervisionRules : FactStatus
  /-- 尚未构成新的犯罪。 -/
  doesNotConstituteNewCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art86ViolationGrounds :
    LegalModel (ParoleRevocationViolationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 86 "3"
       "被假释的犯罪分子，在假释考验期限内，有违反法律、行政法规或者国务院有关部门关于假释的监督管理规定的行为，尚未构成新的犯罪的，应当依照法定程序撤销假释，收监执行未执行完毕的刑罚。"
     methods := [.literal]
     conclusion := "有违反假释监督管理规定的行为 ∧ 尚未构成新的犯罪的，第86条第三款应当依照法定程序撤销假释的事由成立；二要件之一不成立的不成立。"
     scopeNote := "只核第86条第三款应当撤销假释的事由：“违反假释监督管理规定”“尚未构成新的犯罪”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否有违反假释监督管理规定的行为，是否尚未构成新的犯罪。"] },
   fun f => f.violatesParoleSupervisionRules.and f.doesNotConstituteNewCrime⟩

theorem art86_violation_grounds_iff (f : ParoleRevocationViolationFacts) :
    art86ViolationGrounds.expected f = .established ↔
      f.violatesParoleSupervisionRules = .established ∧
        f.doesNotConstituteNewCrime = .established := by
  unfold art86ViolationGrounds
  simp only [FactStatus.and_eq_established_iff]

theorem art86_violation_grounds_negated_iff (f : ParoleRevocationViolationFacts) :
    art86ViolationGrounds.expected f = .negated ↔
      f.violatesParoleSupervisionRules = .negated ∨
        f.doesNotConstituteNewCrime = .negated := by
  unfold art86ViolationGrounds
  simp only [FactStatus.and_eq_negated_iff]

theorem art86_violation_grounds_edges :
    art86ViolationGrounds.expected ⟨.established, .established⟩ = .established ∧
    art86ViolationGrounds.expected ⟨.negated, .established⟩ = .negated ∧
    art86ViolationGrounds.expected ⟨.established, .negated⟩ = .negated ∧
    art86ViolationGrounds.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

/-! ## 三、第86条撤销假释后的处理档次：数罪并罚档与收监执行剩余刑期档 -/

@[legal_model] structure ParoleRevocationConsequenceFacts where
  /-- 应当撤销假释的事由成立。 -/
  revocationGroundsEstablished : FactStatus
  /-- 因犯新罪或者发现漏罪撤销假释。 -/
  forNewCrimeOrUndisclosedPriorCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第86条撤销假释后两档处理分量：第一分量为“依照第71条或者第70条实行数罪并罚”；
第二分量为“依照法定程序撤销假释，收监执行未执行完毕的刑罚”（两档互斥）。 -/
@[legal_model] def art86ConsequenceTiers :
    LegalModel (ParoleRevocationConsequenceFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 86 "1"
       "应当撤销假释，依照本法第七十一条的规定实行数罪并罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 86 "3"
         "应当依照法定程序撤销假释，收监执行未执行完毕的刑罚。",
         .relatedProvision,
         "第86条第三款规定因违反假释监督管理规定且尚未构成新罪而撤销假释的，收监执行未执行完毕的刑罚；第一、二款规定因新罪或漏罪撤销假释的，依照第71条或第70条实行数罪并罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "撤销假释事由成立且因犯新罪或者发现漏罪撤销的，依照第71条或者第70条实行数罪并罚；撤销假释事由成立且非因新罪或漏罪撤销的，收监执行未执行完毕的刑罚。"
     scopeNote := "只核第86条撤销假释后数罪并罚档与收监执行剩余刑期档的选择；第70条、第71条具体规则、第85条考验期满的处理由外部规定核定。"
     externalFacts := ["应当撤销假释的事由是否成立，是否因犯新罪或者发现漏罪撤销假释。"] },
   fun f =>
     (f.revocationGroundsEstablished.and f.forNewCrimeOrUndisclosedPriorCrime,
      f.revocationGroundsEstablished.and f.forNewCrimeOrUndisclosedPriorCrime.not)⟩

theorem art86_consequence_tiers_iff (f : ParoleRevocationConsequenceFacts) :
    ((art86ConsequenceTiers.expected f).1 = .established ↔
      f.revocationGroundsEstablished = .established ∧
        f.forNewCrimeOrUndisclosedPriorCrime = .established) ∧
    ((art86ConsequenceTiers.expected f).2 = .established ↔
      f.revocationGroundsEstablished = .established ∧
        f.forNewCrimeOrUndisclosedPriorCrime = .negated) := by
  unfold art86ConsequenceTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art86_consequence_tiers_negated_iff (f : ParoleRevocationConsequenceFacts) :
    ((art86ConsequenceTiers.expected f).1 = .negated ↔
      f.revocationGroundsEstablished = .negated ∨
        f.forNewCrimeOrUndisclosedPriorCrime = .negated) ∧
    ((art86ConsequenceTiers.expected f).2 = .negated ↔
      f.revocationGroundsEstablished = .negated ∨
        f.forNewCrimeOrUndisclosedPriorCrime = .established) := by
  unfold art86ConsequenceTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art86_consequence_tiers_exclusive (f : ParoleRevocationConsequenceFacts) :
    ¬ ((art86ConsequenceTiers.expected f).1 = .established ∧
        (art86ConsequenceTiers.expected f).2 = .established) := by
  cases f with
  | mk g b => cases g <;> cases b <;> decide

theorem art86_consequence_tiers_edges :
    (art86ConsequenceTiers.expected ⟨.established, .established⟩).1 = .established ∧
    (art86ConsequenceTiers.expected ⟨.established, .established⟩).2 = .negated ∧
    (art86ConsequenceTiers.expected ⟨.established, .negated⟩).1 = .negated ∧
    (art86ConsequenceTiers.expected ⟨.established, .negated⟩).2 = .established ∧
    (art86ConsequenceTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art86ConsequenceTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art86ConsequenceTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art86ConsequenceTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art86NewCrimeGrounds.reading.source.provision.article.base,
        art86NewCrimeGrounds.reading.source.provision.paragraph),
      (art86ViolationGrounds.reading.source.provision.article.base,
        art86ViolationGrounds.reading.source.provision.paragraph),
      (art86ConsequenceTiers.reading.source.provision.article.base,
        art86ConsequenceTiers.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(86, "1"), (86, "3"), (86, "1")] := rfl

-- 核对模型内的辅助法源（同条第二款、第三款）。
example : art86NewCrimeGrounds.supporting.map
    (fun s => s.provision.article.base) = [86] := rfl
example : art86ConsequenceTiers.supporting.map
    (fun s => s.provision.article.base) = [86] := rfl

end CnLaw.Semantics.CriminalParoleRevocation
