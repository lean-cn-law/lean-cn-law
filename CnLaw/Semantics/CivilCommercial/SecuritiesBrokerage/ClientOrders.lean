import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国证券法》经纪业务中的客户委托与记录
2019-12-28 修订公布，2020-03-01 施行。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_725883cb6dda4fdf965a3d14358e279f.html

第132、133条区分作记录、保存和成交后交付。第134至136条分别查公司和
从业人员的禁行行为。第137条核对保存方案的年限。每次只核同一委托或行为。
主体、场景及证据一致性须先核实。否定仅排除所查条件，不判断责任。
-/

namespace CnLaw.Semantics.SecuritiesBrokerage.ClientOrders
open CnLaw CnLaw.Organization

@[legal_auxiliary "输入适用性未经确认时，统一返回三值中的未定"]
private def scopedResult (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 经纪业务中，置备委托书与对本次其他方式委托作记录分别判断。 -/
@[legal_model] def orderForm : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 132 "1"
       "证券公司办理经纪业务，应当置备统一制定的证券买卖委托书，供委托人使用。采取其他委托方式的，必须作出委托记录。"
     methods := [.literal]
     conclusion := "置备义务随经纪业务发生，其他方式只限定后句的作记录义务。"
     scopeNote := "后句不触发不排除其他记录依据。"
     externalFacts := ["证券公司办理经纪业务、本次是否采取其他委托方式。"] },
   fun broker other => (scopedResult broker .established, scopedResult broker other)⟩

theorem brokerage_form_and_record (b o : FactStatus) :
    orderForm.expected b o =
      if b = .established then (.established, o) else (.undetermined, .undetermined) := by
  cases b <;> rfl

/-- 在证券公司接受的同一客户买卖委托中，查保存义务及是否未按要求保存。
第二项输入指是否已按规定期限保存在该公司。 -/
@[legal_model] def keepOrder : LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 132 "2"
       "客户的证券买卖委托，不论是否成交，其委托记录应当按照规定的期限，保存于证券公司。"
     methods := [.literal]
     conclusion := "保存不以成交为条件，是否已经履行另核。"
     scopeNote := "取公司已接受的委托作比较，不从公司未接受推出无保存义务。"
     externalFacts := ["公司及客户委托场景、保存地点和期限是否合规。"] },
   fun scope kept => (scopedResult scope .established, scopedResult scope kept.not)⟩

theorem brokerage_retention_failure (s k : FactStatus) :
    ((keepOrder.expected s k).2 = .established ↔ s = .established ∧ k = .negated) ∧
    ((keepOrder.expected s k).2 = .negated ↔ s = .established ∧ k = .established) := by
  cases s <;> cases k <;> decide

/-- 对已接受的同一笔委托，依次输出保存义务、按规定制单交付义务、
已触发但未完成制单交付。明确未成交却有对应制单或交付证据时，报告两项退回核实。 -/
@[legal_model] def tradeReport :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 133 "1"
       "买卖成交后，应当按照规定制作买卖成交报告单交付客户。"
     supporting := [⟨keepOrder.reading.source, .relatedProvision, "比较同一委托的记录保存义务。"⟩]
     methods := [.literal, .systematic]
     conclusion := "成交只控制报告义务。按规定制作和交付客户缺一，均未完整履行。"
     scopeNote := "仅查成交后手续，不判代理交易是否合规或履行是否迟延。"
     assumptions := ["制单指按规定制作，交付指已送交客户，送交不保证制作合规。未成交与肯定的报告证据并存时暂缓报告判断。"]
     externalFacts := ["证券公司已接受客户买卖委托、成交、制单、交付。"] },
   fun scope filled made sent =>
     let reportScope := if filled = .negated ∧ (made = .established ∨ sent = .established)
       then FactStatus.undetermined else scope
     ((keepOrder.expected scope .undetermined).1, scopedResult reportScope filled,
      scopedResult reportScope (filled.and (made.and sent).not))⟩

theorem brokerage_fill_split (s f m d : FactStatus) :
    ((tradeReport.expected s f m d).1, (tradeReport.expected s f m d).2.1) =
      if s = .established then
        (.established, if f = .negated ∧ (m = .established ∨ d = .established)
          then .undetermined else f)
      else (.undetermined, .undetermined) := by
  cases s <;> cases f <;> cases m <;> cases d <;> decide

theorem brokerage_report_incomplete (s f m d : FactStatus) :
    (tradeReport.expected s f m d).2.2 = .established ↔
      s = .established ∧ f = .established ∧ (m = .negated ∨ d = .negated) := by
  cases s <;> cases f <;> cases m <;> cases d <;> decide

theorem brokerage_report_no_shortfall (s f m d : FactStatus) :
    (tradeReport.expected s f m d).2.2 = .negated ↔
      s = .established ∧
        ((f = .negated ∧ m ≠ .established ∧ d ≠ .established) ∨
         (f ≠ .negated ∧ m = .established ∧ d = .established)) := by
  cases s <;> cases f <;> cases m <;> cases d <;> decide

/-- 查公司是否允许他人以公司名义直接参与证券集中交易。 -/
@[legal_model] def nameAccess :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 134 "2"
       "证券公司不得允许他人以证券公司的名义直接参与证券的集中交易。"
     methods := [.literal]
     conclusion := "以公司名义和直接参与集中交易均限定所允许的行为，无须等到成交。"
     scopeNote := "不判断他人擅自冒用时的其他责任。"
     externalFacts := ["证券公司身份、对他人的允许、所涉名义与直接参与集中交易的内容。"] },
   fun firm allowed inName direct => scopedResult firm (allowed.and (inName.and direct))⟩

theorem brokerage_name_access_bounds (s a n d : FactStatus) :
    (nameAccess.expected s a n d = .established ↔
      s = .established ∧ a = .established ∧ n = .established ∧ d = .established) ∧
    (nameAccess.expected s a n d = .negated ↔
      s = .established ∧ (a = .negated ∨ n = .negated ∨ d = .negated)) := by
  cases s <;> cases a <;> cases n <;> cases d <;> decide

/-- 承诺的内容，可同时涉及收益和赔损。 -/
@[legal_model, legal_non_action] inductive PromiseSubject where
  | returns | compensation
  deriving DecidableEq

@[legal_model] def promiseSubjects : LegalModel (List PromiseSubject) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 135 "1"
       "证券公司不得对客户证券买卖的收益或者赔偿证券买卖的损失作出承诺。"
     methods := [.literal]
     conclusion := "或者连接两类各自足够的承诺内容。"
     scopeNote := "限客户证券买卖。" }, [.returns, .compensation]⟩

@[legal_model] def promiseMapping : LegalModel.EnumerationMapping promiseSubjects where
  entries := [("收益", [.returns]), ("赔偿证券买卖的损失", [.compensation])]

@[legal_model] def clientPromise :
    LegalModel (FactStatus → (PromiseSubject → FactStatus) → FactStatus) :=
  ⟨{ source := promiseSubjects.reading.source
     methods := [.literal]
     conclusion := "对任一所列事项作出承诺即命中，不要求两项并存。"
     scopeNote := "不以实际盈亏或事后赔付替代承诺。"
     externalFacts := ["证券公司及客户证券买卖场景、各项承诺事实。"] },
   fun scope evidence => scopedResult scope
     (promiseSubjects.expected.foldr (fun k acc => (evidence k).or acc) .negated)⟩

theorem brokerage_promise_alternatives (s : FactStatus) (e : PromiseSubject → FactStatus) :
    (clientPromise.expected s e = .established ↔ s = .established ∧
      (e .returns = .established ∨ e .compensation = .established)) ∧
    (clientPromise.expected s e = .negated ↔ s = .established ∧
      e .returns = .negated ∧ e .compensation = .negated) := by
  simp only [clientPromise, promiseSubjects, List.foldr]
  cases s <;> cases e .returns <;> cases e .compensation <;> decide

/-- 从业人员是否私下接受客户委托，独立于公司是否允许他人使用其名义。 -/
@[legal_model] def privateOrder : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 136 "2"
       "证券公司的从业人员不得私下接受客户委托买卖证券。"
     methods := [.literal]
     conclusion := "私下性和接受客户买卖证券委托须同时具备，不以执行为条件。"
     scopeNote := "不推断所属公司承担全部责任。"
     externalFacts := ["证券公司从业人员身份、私下性、接受客户证券买卖委托。"] },
   fun staff privately accepted => scopedResult staff (privately.and accepted)⟩

theorem brokerage_staff_acceptance (s p a : FactStatus) :
    (privateOrder.expected s p a = .established ↔
      s = .established ∧ p = .established ∧ a = .established) ∧
    (privateOrder.expected s p a = .negated ↔
      s = .established ∧ (p = .negated ∨ a = .negated)) := by
  cases s <;> cases p <;> cases a <;> decide

theorem brokerage_separate_actors (n d : FactStatus) :
    nameAccess.expected .established .negated n d = .negated ∧
    privateOrder.expected .established .established .established = .established := by
  cases n <;> cases d <;> decide

/-- 第137条第2款的保存对象。后两类分别对应内部管理、业务经营相关信息。 -/
@[legal_model, legal_non_action] inductive FileKind where
  | opening | order | transaction | management | operations
  deriving DecidableEq

@[legal_model] def preservedFiles : LegalModel (List FileKind) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 137 "2"
       "证券公司应当妥善保存客户开户资料、委托记录、交易记录和与内部管理、业务经营有关的各项信息"
     methods := [.literal]
     conclusion := "把内部管理和业务经营两个关联领域分列，同一材料可分别核查。"
     scopeNote := "只列保存对象，查询范围另核。" },
   [.opening, .order, .transaction, .management, .operations]⟩

@[legal_model] def fileMapping : LegalModel.EnumerationMapping preservedFiles where
  entries := [("客户开户资料", [.opening]), ("委托记录", [.order]), ("交易记录", [.transaction]),
              ("与内部管理、业务经营有关的各项信息", [.management, .operations])]

/-- 核对证券公司就指定材料拟定的期限是否达到最低要求。按完整公历年输入，
不从年数推断起算事件、届满日期、实际保管情况或销毁权限。 -/
@[legal_model] def retentionFloor : LegalModel (FactStatus → FileKind → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_03_013", "2020-03-01"⟩ 137 "2"
       "上述信息的保存期限不得少于二十年。"
     supporting := [⟨preservedFiles.reading.source, .relatedProvision, "上述信息回指同款列明的保存对象。"⟩]
     methods := [.literal, .systematic]
     conclusion := "不得少于包含恰好二十年，适用于各类列明信息。"
     scopeNote := "只判断法定下限，不排除更长的期限要求。"
     externalFacts := ["证券公司及材料归类已核实、拟定期限所含完整公历年数。"] },
   fun scope kind years => scopedResult scope
     (if kind ∈ preservedFiles.expected then
        match years with
        | none => .undetermined
        | some n => FactStatus.ofBool (decide (20 ≤ n))
      else .undetermined)⟩

theorem brokerage_retention_years (s : FactStatus) (k : FileKind) (n : Nat) :
    (retentionFloor.expected s k (some n) = .established ↔ s = .established ∧ 19 < n) ∧
    (retentionFloor.expected s k (some n) = .negated ↔ s = .established ∧ n < 20) := by
  by_cases h : 20 ≤ n
  · have h₁ : 19 < n := by omega
    have h₂ : ¬ n < 20 := by omega
    cases s <;> cases k <;> simp [retentionFloor, preservedFiles, scopedResult, h, h₁, h₂, FactStatus.ofBool]
  · have h₁ : ¬ 19 < n := by omega
    have h₂ : n < 20 := by omega
    cases s <;> cases k <;> simp [retentionFloor, preservedFiles, scopedResult, h, h₁, h₂, FactStatus.ofBool]

theorem brokerage_retention_unknown (s : FactStatus) (k : FileKind) :
    retentionFloor.expected s k none = .undetermined := by
  cases s <;> cases k <;> rfl

theorem brokerage_twenty_year_boundary (k : FileKind) :
    retentionFloor.expected .established k (some 19) = .negated ∧
    retentionFloor.expected .established k (some 20) = .established ∧
    retentionFloor.expected .established k (some 21) = .established := by
  cases k <;> decide

/-- 即使未成交，委托记录仍须保存，短于二十年的方案不满足本款。 -/
theorem brokerage_unfilled_order (n : Nat) (h : n < 20) :
    tradeReport.expected .established .negated .negated .negated =
      (.established, .negated, .negated) ∧
    retentionFloor.expected .established .order (some n) = .negated := by
  exact ⟨rfl, (brokerage_retention_years _ _ _).2.mpr ⟨rfl, h⟩⟩

example : tradeReport.expected .established .negated .undetermined .established =
    (.established, .undetermined, .undetermined) := rfl

example : tradeReport.expected .established .established .established .negated =
    (.established, .established, .established) := rfl

example : clientPromise.expected .established
    (fun k => if k = .compensation then .established else .undetermined) = .established := rfl

-- 逐一锁定主引及辅引的条款位置。
example :
    let pos := fun (t : LawSource.SourceText) => (t.provision.article, t.provision.paragraph)
    let refs := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (pos r.source, r.supporting.map (fun x => pos x.source))
    [refs orderForm.reading, refs keepOrder.reading, refs tradeReport.reading,
     refs nameAccess.reading, refs promiseSubjects.reading, refs clientPromise.reading,
     refs privateOrder.reading, refs preservedFiles.reading, refs retentionFloor.reading] =
    [((132, "1"), []), ((132, "2"), []), ((133, "1"), [(132, "2")]),
     ((134, "2"), []), ((135, "1"), []), ((135, "1"), []),
     ((136, "2"), []), ((137, "2"), []), ((137, "2"), [(137, "2")])] := rfl

end CnLaw.Semantics.SecuritiesBrokerage.ClientOrders
