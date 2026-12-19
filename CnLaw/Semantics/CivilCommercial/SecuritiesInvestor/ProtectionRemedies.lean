import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》投资者保护与纠纷救济
2019-12-28 修订公布，2020-03-01 施行。核对证监会福建监管局第六章。
第88、89条核对拒售与举证，第90条核对征集禁令，第92条核对债券受托权限，
第94、95条核对调解与特别代表人诉讼。每次输入针对同一事项。
主体不符或资料矛盾时退回核实。否定仅表示本项条件不成立，不推断免责。
-/

namespace CnLaw.Semantics.SecuritiesInvestor.ProtectionRemedies
open CnLaw CnLaw.Organization

/-- 首参核对主体和材料一致性。仅对适用且一致的记录作出判断。 -/
@[legal_model] def withinCase (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 第88条第2款。只核告知后果和按规定拒售、拒绝服务的共同触发条件。 -/
@[legal_model] def refuseSale : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 88 "2"
       "投资者在购买证券或者接受服务时，应当按照证券公司明示的要求提供前款所列真实信息。拒绝提供或者未按照要求提供信息的，证券公司应当告知其后果，并按照规定拒绝向其销售证券、提供服务。"
     methods := [.literal]
     conclusion := "拒绝提供与未按要求提供任一成立即同时触发两项义务。"
     scopeNote := "限证券公司与购买证券或接受服务的投资者，不判断实际履行。"
     externalFacts := ["交易主体与资料一致性、拒绝提供、未按明示要求提供。"] },
   fun scope refusal failure => withinCase scope (refusal.or failure)⟩

theorem investor_refusal_duties (s r f : FactStatus) :
    refuseSale.expected s r f =
      if s ≠ .established then .undetermined
      else if r = .established ∨ f = .established then .established
      else if r = .negated ∧ f = .negated then .negated else .undetermined := by
  cases s <;> cases r <;> cases f <;> rfl

/-- 第89条与第94条共用同一对当事人、同一纠纷。身份分类按适用标准外核。 -/
@[legal_model] structure Dispute where
  /-- 投资者与证券公司身份及材料一致性。 -/
  parties : FactStatus
  ordinary : FactStatus
  occurred : FactStatus

/-- 举证义务与不能证明时的赔偿责任。两项证明均按举证结果核定，待审不算失败。 -/
@[legal_model] def burden : LegalModel
    (Dispute → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 89 "2"
       "普通投资者与证券公司发生纠纷的，证券公司应当证明其行为符合法律、行政法规以及国务院证券监督管理机构的规定，不存在误导、欺诈等情形。证券公司不能证明的，应当承担相应的赔偿责任。"
     methods := [.literal]
     conclusion := "举证义务先由普通投资者纠纷触发。任一证明事项确定不能证明才构成本款举证失败。"
     scopeNote := "普通投资者身份未确认或不符时不评价该主体。赔偿数额另核。"
     externalFacts := ["纠纷事实、合规证明结果、无误导欺诈等情形的证明结果。"] },
   fun d compliance fair =>
     let duty := withinCase (d.parties.and d.ordinary) d.occurred
     (duty, withinCase (d.parties.and d.ordinary) (duty.and (compliance.and fair).not))⟩

theorem investor_burden_scope (d : Dispute) (c f : FactStatus)
    (h : d.parties ≠ .established ∨ d.ordinary ≠ .established) :
    burden.expected d c f = (.undetermined, .undetermined) := by
  have hn : d.parties.and d.ordinary ≠ .established := by
    rw [Ne, FactStatus.and_eq_established_iff]
    exact fun p => h.elim (· p.1) (· p.2)
  simp only [burden, withinCase, ite_eq_right hn]

theorem investor_proof_failure (x c f : FactStatus) :
    burden.expected ⟨.established, .established, x⟩ c f =
      (x, if x = .negated ∨ (c = .established ∧ f = .established) then .negated
          else if x = .established ∧ (c = .negated ∨ f = .negated) then .established
          else .undetermined) := by
  cases x <;> cases c <;> cases f <;> rfl

/-- 第90条第3款的两类对价。逐项核对是否存在，不要求两种方式并用。 -/
@[legal_model, legal_non_action] inductive Payment where
  | direct | disguised
  deriving DecidableEq

@[legal_model] def payments : LegalModel (List Payment) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 90 "3"
       "禁止以有偿或者变相有偿的方式公开征集股东权利。"
     methods := [.literal]
     conclusion := "变相有偿也单独列入禁止方式。"
     scopeNote := "仅列本款的对价类型。" },
   [.direct, .disguised]⟩

@[legal_model] def paymentTerms : LegalModel.EnumerationMapping payments :=
  { entries := [("有偿", [.direct]), ("变相有偿", [.disguised])] }

@[legal_model] def paidSolicitation : LegalModel
    (FactStatus → (Payment → FactStatus) → FactStatus) :=
  ⟨{ source := payments.reading.source
     methods := [.literal]
     conclusion := "公开征集股东权利且存在任一种对价即命中禁令。"
     scopeNote := "不以有征集资格为禁止前提，不推断损害。"
     externalFacts := ["是否公开征集股东权利、各类对价是否存在。"] },
   fun solicitation paid => solicitation.and
     ((payments.expected.map paid).foldl FactStatus.or .negated)⟩

theorem investor_solicitation_ban (s : FactStatus) (p : Payment → FactStatus) :
    paidSolicitation.expected s p =
      if s = .negated ∨ (p .direct = .negated ∧ p .disguised = .negated) then .negated
      else if s = .established ∧ (p .direct = .established ∨ p .disguised = .established)
        then .established else .undetermined := by
  change s.and ((FactStatus.negated.or (p .direct)).or (p .disguised)) = _
  cases s <;> cases p .direct <;> cases p .disguised <;> rfl

/-- 第92条第3款。每次针对拟提起或参加的具体程序核对委托范围。 -/
@[legal_model, legal_non_action] inductive Proceeding where
  | civil | liquidation
  deriving DecidableEq

@[legal_model] def proceedings : LegalModel (List Proceeding) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 92 "3"
       "债券发行人未能按期兑付债券本息的，债券受托管理人可以接受全部或者部分债券持有人的委托，以自己名义代表债券持有人提起、参加民事诉讼或者清算程序。"
     methods := [.literal]
     conclusion := "民事诉讼和清算分别核对。"
     scopeNote := "只列本款程序。" },
   [.civil, .liquidation]⟩

@[legal_model] def proceedingTerms : LegalModel.EnumerationMapping proceedings :=
  { entries := [("民事诉讼", [.civil]), ("清算程序", [.liquidation])] }

@[legal_model] def trustee : LegalModel
    (FactStatus → FactStatus → (Proceeding → FactStatus) → Proceeding →
      FactStatus × FactStatus) :=
  ⟨{ source := proceedings.reading.source
     methods := [.literal]
     conclusion := "逾期可接受委托。以自己名义代表持有人还须已受覆盖该事项的委托，部分持有人即可。"
     scopeNote := "不判断裁判结果或对未委托人的效力。"
     externalFacts := ["本债券受托管理人身份与材料一致性、本息未按期兑付、全部或部分持有人对所查事项的有效委托。"] },
   fun scope overdue mandate proc =>
     (withinCase scope overdue, withinCase scope (overdue.and (mandate proc)))⟩

theorem investor_trustee_authority (s d : FactStatus) (m : Proceeding → FactStatus)
    (p : Proceeding) :
    trustee.expected s d m p =
      if s ≠ .established then (.undetermined, .undetermined)
      else (d, if d = .negated ∨ m p = .negated then .negated
               else if d = .established ∧ m p = .established then .established
               else .undetermined) := by
  change (withinCase s d, withinCase s (d.and (m p))) = _
  cases s <;> cases d <;> cases m p <;> rfl

theorem investor_partial_mandate (m : Proceeding → FactStatus)
    (hc : m .civil = .established) (hl : m .liquidation = .negated) :
    proceedings.expected.map (trustee.expected .established .established m) =
      [(.established, .established), (.established, .negated)] := by
  change [trustee.expected .established .established m .civil,
    trustee.expected .established .established m .liquidation] = _
  rw [investor_trustee_authority, investor_trustee_authority, hc, hl]
  decide

/-- 第94条第1款后句。业务性质与请求分别核定，不把一般申请权当成不得拒绝。 -/
@[legal_model] def mustMediate : LegalModel
    (Dispute → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 94 "1"
       "普通投资者与证券公司发生证券业务纠纷，普通投资者提出调解请求的，证券公司不得拒绝。"
     methods := [.literal]
     conclusion := "普通投资者纠纷还须涉及证券业务且本人已请求调解，才触发不得拒绝。"
     scopeNote := "只判断不得拒绝，不要求达成协议。"
     externalFacts := ["主体及材料一致性、纠纷发生、所涉事项属证券业务、普通投资者已提出请求。"] },
   fun d business request => withinCase (d.parties.and d.ordinary)
     (d.occurred.and (business.and request))⟩

theorem investor_mediation_scope (d : Dispute) (b r : FactStatus)
    (h : d.parties ≠ .established ∨ d.ordinary ≠ .established) :
    mustMediate.expected d b r = .undetermined := by
  have hn : d.parties.and d.ordinary ≠ .established := by
    rw [Ne, FactStatus.and_eq_established_iff]
    exact fun p => h.elim (· p.1) (· p.2)
  simp only [mustMediate, withinCase, ite_eq_right hn]

theorem investor_mediation_request (x b r : FactStatus) :
    mustMediate.expected ⟨.established, .established, x⟩ b r =
      if x = .negated ∨ b = .negated ∨ r = .negated then .negated
      else if x = .established ∧ b = .established ∧ r = .established then .established
      else .undetermined := by
  cases x <;> cases b <;> cases r <;> rfl

/-- 同一证券业务纠纷，调解请求不改变举证义务。 -/
theorem investor_dispute_routes (c f r : FactStatus) :
    let d : Dispute := ⟨.established, .established, .established⟩
    (burden.expected d c f).1 = .established ∧
    mustMediate.expected d .established r = r := by
  cases r <;> exact ⟨rfl, rfl⟩

/-- 第95条第3款。人数只取启动时已核定的有效委托人数，缺失与零分开。 -/
@[legal_model] def initialMandates : LegalModel (Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 95 "3"
       "投资者保护机构受五十名以上投资者委托，可以作为代表人参加诉讼"
     methods := [.literal]
     conclusion := "以上包括五十。按委托的投资者人数计，不按文件份数计。"
     scopeNote := "只查启动人数条件。诉中退出不据此重算资格。"
     externalFacts := ["公告期间特别授权的权利人去重总数，未核清时不传人数。"] },
   fun count => match count with
     | none => .undetermined
     | some n => if 50 ≤ n then .established else .negated⟩

/-- 本款启动条件和单个权利人登记条件。第二项针对按此路径启动后的登记范围。 -/
@[legal_model] def representative : LegalModel
    (FactStatus → Option Nat → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 95 "3"
       "投资者保护机构受五十名以上投资者委托，可以作为代表人参加诉讼，并为经证券登记结算机构确认的权利人依照前款规定向人民法院登记，但投资者明确表示不愿意参加该诉讼的除外。"
     methods := [.literal]
     conclusion := "启动人数达标后，个人登记还须权利人获确认且未明确退出。退出仅排除此人。"
     scopeNote := "仅核本款路径，不推断已实际参诉、已登记或法院已裁判。"
     externalFacts := ["投资者保护机构身份、公告程序适用与材料一致性，启动人数，登记结算机构确认，有效退出。"] },
   fun scope count confirmed optOut =>
     let start := initialMandates.expected count
     (withinCase scope start, withinCase scope (start.and (confirmed.and optOut.not)))⟩

theorem investor_initial_cutoff (n : Nat) :
    initialMandates.expected (some n) =
      if n < 50 then .negated else .established := by
  change (if 50 ≤ n then FactStatus.established else .negated) = _
  split <;> split <;> first | rfl | omega

theorem investor_representative_scope (s : FactStatus) (n : Option Nat) (c o : FactStatus)
    (h : s ≠ .established) :
    representative.expected s n c o = (.undetermined, .undetermined) := by
  simp only [representative, withinCase, ite_eq_right h]

theorem investor_unknown_count (c o : FactStatus) :
    representative.expected .established none c o =
      (.undetermined, if c = .negated ∨ o = .established then .negated
                      else .undetermined) := by
  cases c <;> cases o <;> rfl

theorem investor_registration_limits (n : Nat) (c o : FactStatus) :
    representative.expected .established (some n) c o =
      if n < 50 then (.negated, .negated)
      else (.established, if c = .negated ∨ o = .established then .negated
                          else if c = .established ∧ o = .negated then .established
                          else .undetermined) := by
  change (withinCase .established (initialMandates.expected (some n)),
    withinCase .established ((initialMandates.expected (some n)).and (c.and o.not))) = _
  rw [investor_initial_cutoff]
  by_cases h : n < 50
  · simp only [ite_eq_left h]
    rfl
  · simp only [ite_eq_right h]
    cases c <;> cases o <;> rfl

theorem investor_fifty_boundary (o : FactStatus) :
    representative.expected .established (some 49) .established o = (.negated, .negated) ∧
    representative.expected .established (some 50) .established o = (.established, o.not) ∧
    representative.expected .established (some 51) .established o = (.established, o.not) := by
  cases o <;> exact ⟨rfl, rfl, rfl⟩

example : burden.expected ⟨.established, .established, .established⟩ .established .undetermined =
    (.established, .undetermined) := rfl

example : paidSolicitation.expected .established
    (fun p => if p = .disguised then .established else .negated) = .established := rfl

-- 依原文顺序锁定主引及所有辅引。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [refuseSale.reading, burden.reading, payments.reading, paidSolicitation.reading,
     proceedings.reading, trustee.reading, mustMediate.reading, initialMandates.reading,
     representative.reading].map positions =
      [[(88,"2")], [(89,"2")], [(90,"3")], [(90,"3")], [(92,"3")], [(92,"3")],
       [(94,"1")], [(95,"3")], [(95,"3")]] := rfl

end CnLaw.Semantics.SecuritiesInvestor.ProtectionRemedies
