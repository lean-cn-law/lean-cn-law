import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国刑法》第七十七条：缓刑撤销

现行《中华人民共和国刑法》（`cn_08_001`，2023-12-29 修正，2024-03-01 施行）总则第七十七条：

第一款：被宣告缓刑的犯罪分子，在缓刑考验期限内犯新罪或者发现判决宣告以前还有其他罪没有判决的，应当撤销缓刑，对新犯的罪或者新发现的罪作出判决，把前罪和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。

第二款：被宣告缓刑的犯罪分子，在缓刑考验期限内，违反法律、行政法规或者国务院有关部门关于缓刑的监督管理规定，或者违反人民法院判决中的禁止令，情节严重的，应当撤销缓刑，执行原判刑罚。

本模块按「撤销缓刑事由 → 撤销后处理档次」核验第77条：
第一款事由为“缓刑考验期限内犯新罪 ∨ 发现判决宣告以前还有其他罪没有判决”；
第二款事由为“（违反缓刑监督管理规定 ∨ 违反禁止令） ∧ 情节严重”；
撤销缓刑后的处理分两档（两档互斥）：因第一款事由撤销的，对新罪或新发现的罪作出判决，依照第69条决定执行的刑罚；
因第二款事由撤销的，执行原判刑罚。
第69条数罪并罚的具体规则、第76条考验期满的处理不在本模型。

本模块不认定立法缺陷。“缓刑考验期限内”“犯新罪”“发现判决宣告以前还有其他罪没有判决”“情节严重”
的认定、数罪并罚与宣告刑裁量，均由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.CriminalProbationRevocation

open CnLaw CnLaw.Organization

/-! ## 一、第77条第一款：发现新罪或者漏罪的事由 -/

@[legal_model] structure ProbationRevocationNewCrimeFacts where
  /-- 缓刑考验期限内犯新罪。 -/
  commitsNewCrimeDuringProbation : FactStatus
  /-- 发现判决宣告以前还有其他罪没有判决。 -/
  discoversUndisclosedPriorCrime : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art77NewCrimeGrounds :
    LegalModel (ProbationRevocationNewCrimeFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 77 "1"
       "被宣告缓刑的犯罪分子，在缓刑考验期限内犯新罪或者发现判决宣告以前还有其他罪没有判决的，应当撤销缓刑，对新犯的罪或者新发现的罪作出判决，把前罪和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。"
     methods := [.literal]
     conclusion := "缓刑考验期限内犯新罪 ∨ 发现判决宣告以前还有其他罪没有判决的，第77条第一款应当撤销缓刑的事由成立；二者均不成立的不成立。"
     scopeNote := "只核第77条第一款应当撤销缓刑的事由；“缓刑考验期限内”“犯新罪”“发现判决宣告以前还有其他罪没有判决”的认定由外部事实或有权解释核定。"
     externalFacts := ["缓刑考验期限内是否犯新罪，是否发现判决宣告以前还有其他罪没有判决。"] },
   fun f =>
     f.commitsNewCrimeDuringProbation.or f.discoversUndisclosedPriorCrime⟩

theorem art77_new_crime_grounds_iff (f : ProbationRevocationNewCrimeFacts) :
    art77NewCrimeGrounds.expected f = .established ↔
      (f.commitsNewCrimeDuringProbation = .established ∨
        f.discoversUndisclosedPriorCrime = .established) := by
  unfold art77NewCrimeGrounds
  simp only [FactStatus.or_eq_established_iff]

theorem art77_new_crime_grounds_negated_iff (f : ProbationRevocationNewCrimeFacts) :
    art77NewCrimeGrounds.expected f = .negated ↔
      (f.commitsNewCrimeDuringProbation = .negated ∧
        f.discoversUndisclosedPriorCrime = .negated) := by
  unfold art77NewCrimeGrounds
  simp only [FactStatus.or_eq_negated_iff]

theorem art77_new_crime_grounds_edges :
    art77NewCrimeGrounds.expected ⟨.established, .negated⟩ = .established ∧
    art77NewCrimeGrounds.expected ⟨.negated, .established⟩ = .established ∧
    art77NewCrimeGrounds.expected ⟨.negated, .negated⟩ = .negated ∧
    art77NewCrimeGrounds.expected ⟨.undetermined, .negated⟩ = .undetermined ∧
    art77NewCrimeGrounds.expected ⟨.undetermined, .established⟩ = .established := by
  decide

/-! ## 二、第77条第二款：违反监督管理规定或禁止令且情节严重的事由 -/

@[legal_model] structure ProbationRevocationViolationFacts where
  /-- 违反法律、行政法规或者国务院有关部门关于缓刑的监督管理规定。 -/
  violatesProbationSupervisionRules : FactStatus
  /-- 违反人民法院判决中的禁止令。 -/
  violatesProhibitionOrder : FactStatus
  /-- 情节严重。 -/
  seriousCircumstances : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art77ViolationGrounds :
    LegalModel (ProbationRevocationViolationFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 77 "2"
       "被宣告缓刑的犯罪分子，在缓刑考验期限内，违反法律、行政法规或者国务院有关部门关于缓刑的监督管理规定，或者违反人民法院判决中的禁止令，情节严重的，应当撤销缓刑，执行原判刑罚。"
     methods := [.literal]
     conclusion := "（违反缓刑监督管理规定 ∨ 违反禁止令） ∧ 情节严重的，第77条第二款应当撤销缓刑的事由成立；不满足任一要件的不成立。"
     scopeNote := "只核第77条第二款应当撤销缓刑的事由：“违反缓刑监督管理规定”“违反禁止令”“情节严重”的认定由外部事实或有权解释核定。"
     externalFacts := ["是否违反缓刑监督管理规定或禁止令，是否情节严重。"] },
   fun f =>
     (f.violatesProbationSupervisionRules.or f.violatesProhibitionOrder).and
       f.seriousCircumstances⟩

theorem art77_violation_grounds_iff (f : ProbationRevocationViolationFacts) :
    art77ViolationGrounds.expected f = .established ↔
      ((f.violatesProbationSupervisionRules = .established ∨
          f.violatesProhibitionOrder = .established) ∧
        f.seriousCircumstances = .established) := by
  unfold art77ViolationGrounds
  simp only [FactStatus.and_eq_established_iff, FactStatus.or_eq_established_iff]

theorem art77_violation_grounds_negated_iff (f : ProbationRevocationViolationFacts) :
    art77ViolationGrounds.expected f = .negated ↔
      ((f.violatesProbationSupervisionRules = .negated ∧
          f.violatesProhibitionOrder = .negated) ∨
        f.seriousCircumstances = .negated) := by
  unfold art77ViolationGrounds
  simp only [FactStatus.and_eq_negated_iff, FactStatus.or_eq_negated_iff]

theorem art77_violation_grounds_edges :
    art77ViolationGrounds.expected ⟨.established, .negated, .established⟩ = .established ∧
    art77ViolationGrounds.expected ⟨.negated, .established, .established⟩ = .established ∧
    art77ViolationGrounds.expected ⟨.negated, .negated, .established⟩ = .negated ∧
    art77ViolationGrounds.expected ⟨.established, .negated, .negated⟩ = .negated ∧
    art77ViolationGrounds.expected ⟨.established, .negated, .undetermined⟩ = .undetermined ∧
    art77ViolationGrounds.expected ⟨.undetermined, .negated, .established⟩ = .undetermined := by
  decide

/-! ## 三、第77条撤销缓刑后的处理档次：数罪并罚档与执行原判刑罚档 -/

@[legal_model] structure ProbationRevocationConsequenceFacts where
  /-- 应当撤销缓刑的事由成立。 -/
  revocationGroundsEstablished : FactStatus
  /-- 因第一款事由（犯新罪或者发现漏罪）撤销缓刑。 -/
  byNewCrimeOrUndisclosedPriorCrime : FactStatus
  deriving DecidableEq, Repr

/-- 第77条撤销缓刑后两档处理分量：第一分量为“对新罪或新发现的罪作出判决，依照第69条决定执行的刑罚”；
第二分量为“执行原判刑罚”（两档互斥）。 -/
@[legal_model] def art77ConsequenceTiers :
    LegalModel (ProbationRevocationConsequenceFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 77 "1"
       "应当撤销缓刑，对新犯的罪或者新发现的罪作出判决，把前罪和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。"
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 77 "2"
         "应当撤销缓刑，执行原判刑罚。",
         .relatedProvision,
         "第77条第二款规定因违反监督管理规定或禁止令而撤销缓刑的，执行原判刑罚；第一款规定因新罪或漏罪撤销缓刑的，依照第69条决定执行的刑罚。"⟩]
     methods := [.literal, .systematic]
     conclusion := "撤销缓刑事由成立且因犯新罪或者发现漏罪撤销的，对新罪或新发现的罪作出判决，依照第69条决定执行的刑罚；撤销缓刑事由成立且非因新罪或漏罪撤销的，执行原判刑罚。"
     scopeNote := "只核第77条撤销缓刑后数罪并罚档与执行原判刑罚档的选择；第69条具体规则、第76条考验期满的处理由外部规定核定。"
     externalFacts := ["应当撤销缓刑的事由是否成立，是否因犯新罪或者发现漏罪撤销缓刑。"] },
   fun f =>
     (f.revocationGroundsEstablished.and f.byNewCrimeOrUndisclosedPriorCrime,
      f.revocationGroundsEstablished.and f.byNewCrimeOrUndisclosedPriorCrime.not)⟩

theorem art77_consequence_tiers_iff (f : ProbationRevocationConsequenceFacts) :
    ((art77ConsequenceTiers.expected f).1 = .established ↔
      f.revocationGroundsEstablished = .established ∧
        f.byNewCrimeOrUndisclosedPriorCrime = .established) ∧
    ((art77ConsequenceTiers.expected f).2 = .established ↔
      f.revocationGroundsEstablished = .established ∧
        f.byNewCrimeOrUndisclosedPriorCrime = .negated) := by
  unfold art77ConsequenceTiers
  simp only [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  grind

theorem art77_consequence_tiers_negated_iff (f : ProbationRevocationConsequenceFacts) :
    ((art77ConsequenceTiers.expected f).1 = .negated ↔
      f.revocationGroundsEstablished = .negated ∨
        f.byNewCrimeOrUndisclosedPriorCrime = .negated) ∧
    ((art77ConsequenceTiers.expected f).2 = .negated ↔
      f.revocationGroundsEstablished = .negated ∨
        f.byNewCrimeOrUndisclosedPriorCrime = .established) := by
  unfold art77ConsequenceTiers
  simp only [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  grind

theorem art77_consequence_tiers_exclusive (f : ProbationRevocationConsequenceFacts) :
    ¬ ((art77ConsequenceTiers.expected f).1 = .established ∧
        (art77ConsequenceTiers.expected f).2 = .established) := by
  cases f with
  | mk g b => cases g <;> cases b <;> decide

theorem art77_consequence_tiers_edges :
    (art77ConsequenceTiers.expected ⟨.established, .established⟩).1 = .established ∧
    (art77ConsequenceTiers.expected ⟨.established, .established⟩).2 = .negated ∧
    (art77ConsequenceTiers.expected ⟨.established, .negated⟩).1 = .negated ∧
    (art77ConsequenceTiers.expected ⟨.established, .negated⟩).2 = .established ∧
    (art77ConsequenceTiers.expected ⟨.negated, .established⟩).1 = .negated ∧
    (art77ConsequenceTiers.expected ⟨.negated, .established⟩).2 = .negated ∧
    (art77ConsequenceTiers.expected ⟨.established, .undetermined⟩).1 = .undetermined ∧
    (art77ConsequenceTiers.expected ⟨.established, .undetermined⟩).2 = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art77NewCrimeGrounds.reading.source.provision.article.base,
        art77NewCrimeGrounds.reading.source.provision.paragraph),
      (art77ViolationGrounds.reading.source.provision.article.base,
        art77ViolationGrounds.reading.source.provision.paragraph),
      (art77ConsequenceTiers.reading.source.provision.article.base,
        art77ConsequenceTiers.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(77, "1"), (77, "2"), (77, "1")] := rfl

-- 核对档次模型内的辅助法源（同条第二款执行原判刑罚）。
example : art77ConsequenceTiers.supporting.map
    (fun s => s.provision.article.base) = [77] := rfl

end CnLaw.Semantics.CriminalProbationRevocation
