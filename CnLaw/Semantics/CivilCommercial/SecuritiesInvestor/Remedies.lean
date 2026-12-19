import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》投资者保护与救济
2019-12-28 修订，2020-03-01 施行。第88、89、90、92、94、95条选款。
依次查拒绝交易、举证、征集损害、债券受托、调解及代表诉讼。
每项首参 scope 核验主体与适用场景，范围外填否，主体未核或同项证据冲突填未定。
主体之外的独立条件按 externalFacts 顺序，否定仅指本项条件不成立，不能推出免责。
-/

namespace CnLaw.Semantics.SecuritiesInvestor.Remedies
open CnLaw CnLaw.Organization

@[legal_model] def informationRefusal : LegalModel
    (FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 88 "2"
       "拒绝提供或者未按照要求提供信息的，证券公司应当告知其后果，并按照规定拒绝向其销售证券、提供服务。"
     methods := [.literal]
     conclusion := "拒绝与未按要求提供任一成立，同时触发告知后果和按规定拒绝交易两项义务。"
     scopeNote := "购买或接受服务场景下证券公司及明示要求已核。只查共同触发，不判断履行。"
     externalFacts := ["适用场景、拒绝提供、其他未按要求提供信息的情形"] },
   fun scope refused deficient =>
     if scope = .established then
       refused.or deficient
     else .undetermined⟩

/-- 拒绝提供足以触发两项义务，无需先认定其他不合要求之处。 -/
theorem securities_information_response (r d : FactStatus) :
    (informationRefusal.expected .established r d = .established ↔
      r = .established ∨ d = .established) ∧
    (informationRefusal.expected .established r d = .negated ↔
      r = .negated ∧ d = .negated) := by
  cases r <;> cases d <;> decide

@[legal_model] def proofFailure : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 89 "2"
       "普通投资者与证券公司发生纠纷的，证券公司应当证明其行为符合法律、行政法规以及国务院证券监督管理机构的规定，不存在误导、欺诈等情形。证券公司不能证明的，应当承担相应的赔偿责任。"
     methods := [.literal]
     conclusion := "普通投资者发生纠纷即触发举证义务。合规与无误导欺诈等情形均须证明，任一确定不能证明才就此触发赔偿。"
     scopeNote := "仅判断该款举证及赔偿依据，不核赔偿范围。"
     externalFacts := ["证券公司与投资者争议场景、普通身份、发生纠纷、合规证明、排除误导欺诈等的证明。否定证明能力指已确定不能证明。"] },
   fun scope ordinary dispute lawful clean =>
     if scope = .established then
       let duty := ordinary.and dispute
       (duty, duty.and (lawful.and clean).not)
     else (.undetermined, .undetermined)⟩

/-- 举证义务与举证不能的赔偿后果分别刻画。 -/
theorem securities_proof_burden (o d l c : FactStatus) :
    let result := proofFailure.expected .established o d l c
    (result.1 = .established ↔ o = .established ∧ d = .established) ∧
    (result.1 = .negated ↔ o = .negated ∨ d = .negated) ∧
    (result.2 = .established ↔ o = .established ∧ d = .established ∧
      (l = .negated ∨ c = .negated)) ∧
    (result.2 = .negated ↔ o = .negated ∨ d = .negated ∨
      (l = .established ∧ c = .established)) := by
  cases o <;> cases d <;> cases l <;> cases c <;> decide

theorem securities_unfinished_proof (l : FactStatus) (h : l ≠ .negated) :
    proofFailure.expected .established .established .established l .undetermined =
      (.established, .undetermined) := by
  cases l <;> first | rfl | contradiction

@[legal_model] def paidSolicitation : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 90 "3"
       "禁止以有偿或者变相有偿的方式公开征集股东权利。"
     methods := [.literal]
     conclusion := "直接有偿和变相有偿各自足以落入禁令，无需造成损失。"
     scopeNote := "只核公开征集的对价方式。"
     externalFacts := ["公开征集股东权利的主体及场景、直接有偿、变相有偿"] },
   fun scope paid disguised =>
     if scope = .established then paid.or disguised else .undetermined⟩

@[legal_model] def solicitationLoss : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 90 "4"
       "公开征集股东权利违反法律、行政法规或者国务院证券监督管理机构有关规定，导致上市公司或者其股东遭受损失的，应当依法承担赔偿责任。"
     methods := [.literal]
     conclusion := "违法公开征集须导致上市公司或其股东至少一方受损。"
     scopeNote := "仅查本款赔偿触发，不推断征集资格。"
     externalFacts := ["征集主体及公开征集股东权利场景、违反有关规定、该违法行为对公司和股东各自造成的损失"] },
   fun scope breach company shareholder =>
     if scope = .established then
       breach.and (company.or shareholder)
     else .undetermined⟩

/-- 违法征集造成任一方损失即可，不能把双方同时受损设为前提。 -/
theorem securities_solicitation_damage (v c s : FactStatus) :
    let result := solicitationLoss.expected .established v c s
    (result = .established ↔ v = .established ∧ (c = .established ∨ s = .established)) ∧
    (result = .negated ↔ v = .negated ∨ (c = .negated ∧ s = .negated)) := by
  cases v <;> cases c <;> cases s <;> decide

/-- 即使已违反禁令，双方均未受损时仍缺少本款赔偿要件。 -/
theorem securities_paid_without_damage (p d : FactStatus) :
    (paidSolicitation.expected .established p d = .established ↔
      p = .established ∨ d = .established) ∧
    (paidSolicitation.expected .established p d = .negated ↔
      p = .negated ∧ d = .negated) ∧
    solicitationLoss.expected .established .established .negated .negated = .negated := by
  cases p <;> cases d <;> decide

@[legal_model] def trusteeStanding : LegalModel
    (FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 92 "3"
       "债券发行人未能按期兑付债券本息的，债券受托管理人可以接受全部或者部分债券持有人的委托，以自己名义代表债券持有人提起、参加民事诉讼或者清算程序。"
     methods := [.literal]
     conclusion := "逾期未兑付时可受托，实际以自己名义代表持有人还须有委托，部分持有人委托即可。"
     scopeNote := "仅查受托管理人接受委托及代表委托人参与法定程序的依据，不推定全体授权。"
     externalFacts := ["本债券受托管理人身份、按期兑付本息义务未履行、是否已获至少部分持有人有效委托"] },
   fun scope defaulted mandate =>
     if scope = .established then
       (defaulted, defaulted.and mandate)
     else (.undetermined, .undetermined)⟩

theorem securities_bond_representation (d m : FactStatus) :
    let result := trusteeStanding.expected .established d m
    result.1 = d ∧
    (result.2 = .established ↔ d = .established ∧ m = .established) ∧
    (result.2 = .negated ↔ d = .negated ∨ m = .negated) := by
  cases d <;> cases m <;> decide

@[legal_model] def mandatoryMediation : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 94 "1"
       "普通投资者与证券公司发生证券业务纠纷，普通投资者提出调解请求的，证券公司不得拒绝。"
     methods := [.literal]
     conclusion := "普通身份和证券业务纠纷及其本人提出调解请求缺一不可。"
     scopeNote := "只查证券公司不得拒绝的条件，不推断可否自愿调解。"
     externalFacts := ["投资者和证券公司场景、普通身份、发生纠纷、争议事项属于证券业务、该投资者提出调解请求"] },
   fun scope ordinary dispute business request =>
     if scope = .established then
       (ordinary.and dispute).and (business.and request)
     else .undetermined⟩

theorem securities_mediation_conditions (o d b r : FactStatus) :
    let result := mandatoryMediation.expected .established o d b r
    (result = .established ↔ o = .established ∧ d = .established ∧
      b = .established ∧ r = .established) ∧
    (result = .negated ↔ o = .negated ∨ d = .negated ∨
      b = .negated ∨ r = .negated) := by
  cases o <;> cases d <;> cases b <;> cases r <;> decide

/-- 同一纠纷中，不得拒绝调解必有举证义务；未请求时仍可能负有举证义务。 -/
theorem securities_mediation_and_burden (o d b r l c : FactStatus) :
    (mandatoryMediation.expected .established o d b r = .established →
      (proofFailure.expected .established o d l c).1 = .established) ∧
    (proofFailure.expected .established .established .established l c).1 = .established ∧
    mandatoryMediation.expected .established .established .established b .negated =
      .negated := by
  change ((o.and d).and (b.and r) = .established → o.and d = .established) ∧ _
  refine ⟨fun h => ((FactStatus.and_eq_established_iff _ _).mp h).1, rfl, ?_⟩
  cases b <;> rfl

@[legal_model] def initialMandates : LegalModel
    (FactStatus → Option Nat → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 95 "3"
       "投资者保护机构受五十名以上投资者委托，可以作为代表人参加诉讼，并为经证券登记结算机构确认的权利人依照前款规定向人民法院登记，但投资者明确表示不愿意参加该诉讼的除外。"
     methods := [.literal]
     conclusion := "以上包括本数。初次授权人数条件与个别权利人的登记条件分别判断。"
     scopeNote := "人数只核初次受托，不在诉中重新计算。登记仅查本款条件，不判法院实际登记。"
     externalFacts := ["投资者保护机构及适用程序、初次有效委托人数、登记结算机构确认、个别投资者有效明示退出"] },
   fun scope count confirmed optedOut =>
     if scope = .established then
       let enough := match count with
         | none => FactStatus.undetermined
         | some n => FactStatus.ofBool (decide (50 ≤ n))
       (enough, enough.and (confirmed.and optedOut.not))
     else (.undetermined, .undetermined)⟩

/-- 人数仅针对初次委托。个人退出不会改变这项历史事实。 -/
theorem securities_initial_registration (n : Nat) (c x : FactStatus) :
    let result := initialMandates.expected .established (some n) c x
    result.1 = (if n < 50 then .negated else .established) ∧
    (result.2 = .established ↔ n ≥ 50 ∧ c = .established ∧ x = .negated) ∧
    (result.2 = .negated ↔ n < 50 ∨ c = .negated ∨ x = .established) := by
  by_cases h : 50 ≤ n
  · simp only [initialMandates, h, Nat.not_lt.mpr h, decide_true, ite_true, ite_false]
    cases c <;> cases x <;> decide
  · simp only [initialMandates, h, Nat.lt_of_not_ge h, decide_false, ite_true]
    cases c <;> cases x <;> decide

theorem securities_delegation_boundary (c x : FactStatus) :
    initialMandates.expected .established (some 49) c x = (.negated, .negated) ∧
    initialMandates.expected .established (some 50) c x = (.established, c.and x.not) ∧
    initialMandates.expected .established (some 51) c x = (.established, c.and x.not) := by
  cases c <;> cases x <;> decide

theorem securities_missing_count (c x : FactStatus) :
    initialMandates.expected .established none c x =
      (.undetermined, if c = .negated ∨ x = .established then .negated else .undetermined) := by
  cases c <;> cases x <;> decide

theorem securities_remedy_scope (s a b c d : FactStatus) (n : Option Nat)
    (h : s ≠ .established) :
    informationRefusal.expected s a b = .undetermined ∧
    proofFailure.expected s a b c d = (.undetermined, .undetermined) ∧
    paidSolicitation.expected s a b = .undetermined ∧
    solicitationLoss.expected s a b c = .undetermined ∧
    trusteeStanding.expected s a b = (.undetermined, .undetermined) ∧
    mandatoryMediation.expected s a b c d = .undetermined ∧
    initialMandates.expected s n a b = (.undetermined, .undetermined) := by
  cases s <;> first | contradiction | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example : initialMandates.expected .established (some 50) .established .established =
    (.established, .negated) := rfl

-- 分别固定主引位置和全部辅引位置。
example :
    [informationRefusal.reading, proofFailure.reading, paidSolicitation.reading,
     solicitationLoss.reading,
     trusteeStanding.reading, mandatoryMediation.reading, initialMandates.reading].map
      (fun r => ((r.source.provision.article, r.source.provision.paragraph),
        r.supporting.map (fun e => (e.source.provision.article, e.source.provision.paragraph)))) =
    [((88, "2"), []), ((89, "2"), []), ((90, "3"), []), ((90, "4"), []),
     ((92, "3"), []), ((94, "1"), []), ((95, "3"), [])] := rfl

end CnLaw.Semantics.SecuritiesInvestor.Remedies
