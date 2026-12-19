import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国预算法》预算收缴、拨付与退库
2018-12-29 第二次修正并施行。
https://sjj.beijing.gov.cn/zwxx/zcwj/xflfg/202611/t20261103_4930559.html

第55、57条查征收与拨付的履行，第56条查专户，第59条查库款支配，
第60条分开退付要求与支出禁令，第63条查应缴收入的动用。
每问只看同一笔资金。同一事实证据冲突时填未定。及时性依适用规定外核。
-/

namespace CnLaw.Semantics.Budget.TreasuryExecution
open CnLaw CnLaw.Organization

@[legal_auxiliary "通用三值投影，只有已确认作用域才返回内部结果"]
def scopedResult (scope result : FactStatus) : FactStatus :=
  if scope = .established then result else .undetermined

/-- 对应征收入，依次输入征收主体资格、依法、及时、足额。 -/
@[legal_model] def collection :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 55 "1"
       "预算收入征收部门和单位，必须依照法律、行政法规的规定，及时、足额征收应征的预算收入。"
     methods := [.literal]
     conclusion := "征收依据、及时性和足额性都是必要条件，足额不能弥补迟延。"
     scopeNote := "仅核第一句的履行，不评价收入指标或征收后的保管。"
     externalFacts := ["征收主体、适用法律及行政法规的遵守情况、及时性、足额性。"] },
   fun collector lawful timely full => scopedResult collector (lawful.and (timely.and full))⟩

theorem budget_collection_test (c l t f : FactStatus) :
    (collection.expected c l t f = .established ↔
      c = .established ∧ l = .established ∧ t = .established ∧ f = .established) ∧
    (collection.expected c l t f = .negated ↔
      c = .established ∧ (l = .negated ∨ t = .negated ∨ f = .negated)) := by
  cases c <;> cases l <;> cases t <;> cases f <;> decide

/-- 按顺序核特定专用资金、法律明确规定、国务院批准、设立方式符合国务院规定。 -/
@[legal_model] def specialAccount :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 56 "2"
       "对于法律有明确规定或者经国务院批准的特定专用资金，可以依照国务院的规定设立财政专户。"
     methods := [.literal]
     conclusion := "两种依据择一即可，但均须是特定专用资金且设立方式合规。"
     scopeNote := "仅核本款许可条件，不推定已经开户或免缴。"
     externalFacts := ["资金性质、针对该资金的法律明文或国务院批准、设立方式合规性。"] },
   fun specific law approved procedure =>
     specific.and ((law.or approved).and procedure)⟩

theorem budget_account_conditions (s l a p : FactStatus) :
    (specialAccount.expected s l a p = .established ↔
      s = .established ∧ (l = .established ∨ a = .established) ∧ p = .established) ∧
    (specialAccount.expected s l a p = .negated ↔
      s = .negated ∨ (l = .negated ∧ a = .negated) ∨ p = .negated) := by
  cases s <;> cases l <;> cases a <;> cases p <;> decide

theorem budget_account_alternatives (p : FactStatus) :
    specialAccount.expected .established .undetermined .established p = p ∧
    specialAccount.expected .established .established .undetermined p = p := by
  cases p <;> decide

/-- 对应拨预算支出资金，分别输入财政部门身份、三类依据的遵守情况、及时和足额。 -/
@[legal_model] def disbursement :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 57 "1"
       "各级政府财政部门必须依照法律、行政法规和国务院财政部门的规定，及时、足额地拨付预算支出资金"
     methods := [.literal]
     conclusion := "除法律、行政法规外，还须核国务院财政部门规定。及时和足额分别审查。"
     scopeNote := "只核拨付要求，不推断管理监督和绩效评价已经完成。"
     externalFacts := ["财政部门身份、法律与行政法规合规性、国务院财政部门规定合规性、及时性、足额性。"] },
   fun finance lawful ministry timely full =>
     scopedResult finance ((lawful.and ministry).and (timely.and full))⟩

theorem budget_disbursement_test (l m t f : FactStatus) :
    (disbursement.expected .established l m t f = .established ↔
      l = .established ∧ m = .established ∧ t = .established ∧ f = .established) ∧
    (disbursement.expected .established l m t f = .negated ↔
      l = .negated ∨ m = .negated ∨ t = .negated ∨ f = .negated) := by
  cases l <;> cases m <;> cases t <;> cases f <;> decide

theorem budget_disbursement_scope (actor l m t f : FactStatus) (h : actor ≠ .established) :
    disbursement.expected actor l m t f = .undetermined := by
  cases actor <;> first | rfl | contradiction

/-- 针对拟支配的款项，问能否据本句认定无权。 -/
@[legal_model] def treasuryBar :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 59 "4"
       "除法律、行政法规另有规定外，未经本级政府财政部门同意，任何部门、单位和个人都无权冻结、动用国库库款或者以其他方式支配已入国库的库款。"
     methods := [.literal]
     conclusion := "支配已入库库款，须同时缺少本级财政同意和两类另行规定，才能据此认定无权。"
     scopeNote := "对任何主体核共同限制。否定该限制不授予支配权，专户余额不当然属于库款。"
     externalFacts := ["是否已入库、本级财政部门同意、法律另有规定、行政法规另有规定。"] },
   fun deposited consent statute regulation =>
     deposited.and (consent.or (statute.or regulation)).not⟩

theorem budget_control_bar (d c l r : FactStatus) :
    (treasuryBar.expected d c l r = .established ↔
      d = .established ∧ c = .negated ∧ l = .negated ∧ r = .negated) ∧
    (treasuryBar.expected d c l r = .negated ↔
      d = .negated ∨ c = .established ∨ l = .established ∨ r = .established) := by
  cases d <;> cases c <;> cases l <;> cases r <;> decide

theorem budget_control_pending (c : FactStatus) :
    treasuryBar.expected .established c .negated .undetermined = .undetermined ↔
      c ≠ .established := by
  cases c <;> decide

/-- 已入库且有规范要求退付。三类依据分别针对同一笔款的退付必要性。 -/
@[legal_model] def refundTrigger :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 60 "1"
       "已经缴入国库的资金，依照法律、行政法规的规定或者国务院的决定需要退付的，各级政府财政部门或者其授权的机构应当及时办理退付。"
     methods := [.literal]
     conclusion := "入库是共同条件，法律、行政法规、国务院决定任一要求退付即满足依据条件。"
     scopeNote := "仅核首句触发条件。办理主体和第二句禁止另核。"
     externalFacts := ["已入库、法律要求退付、行政法规要求退付、国务院决定要求退付。"] },
   fun deposited law regulation decision =>
     deposited.and (law.or (regulation.or decision))⟩

theorem budget_refund_sources (d l r c : FactStatus) :
    (refundTrigger.expected d l r c = .established ↔
      d = .established ∧ (l = .established ∨ r = .established ∨ c = .established)) ∧
    (refundTrigger.expected d l r c = .negated ↔
      d = .negated ∨ (l = .negated ∧ r = .negated ∧ c = .negated)) := by
  cases d <;> cases l <;> cases r <;> cases c <;> decide

/-- 分开返回支出禁令和对指定办理者的及时退付要求。 -/
@[legal_model] def refundHandling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 60 "1"
       "按照规定应当由财政支出安排的事项，不得用退库处理。"
     supporting := [⟨refundTrigger.reading.source, .relatedProvision, "同款首句确定办理主体与退付要求。"⟩]
     methods := [.literal, .systematic]
     conclusion := "支出禁令独立。首句条件与禁令并存时保留禁令，具体办理要求留待核实。"
     scopeNote := "针对拟承办者核及时办理要求，不认定具体分工，不推定两类主体重复办理。"
     externalFacts := ["首句触发结果、应由财政支出安排、承办者为主管财政部门或其授权机构的各自证据。"] },
   fun trigger expenditure finance authorized =>
     (expenditure, scopedResult (finance.or authorized)
       (if expenditure = .negated then trigger
        else if trigger = .negated then .negated else .undetermined))⟩

theorem budget_refund_handler (t e f a : FactStatus) :
    (refundHandling.expected t e f a).1 = e ∧
    ((refundHandling.expected t e f a).2 = .established ↔
      t = .established ∧ e = .negated ∧ (f = .established ∨ a = .established)) ∧
    ((refundHandling.expected t e f a).2 = .negated ↔
      t = .negated ∧ (f = .established ∨ a = .established)) := by
  cases t <;> cases e <;> cases f <;> cases a <;> decide

-- 合成反例：即使国务院决定要求退付，也不得静默抹掉支出禁令。
theorem budget_refund_collision (l r f a : FactStatus) :
    refundHandling.expected (refundTrigger.expected .established l r .established)
      .established f a = (.established, .undetermined) := by
  cases l <;> cases r <;> cases f <;> cases a <;> decide

theorem budget_refund_delegate (l r : FactStatus) :
    refundHandling.expected (refundTrigger.expected .established l r .established)
      .negated .negated .established = (.negated, .established) := by
  cases l <;> cases r <;> decide

/-- 部门或单位截留、动用预算收入，任一即可命中禁止。 -/
@[legal_model] def useOfRevenue :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_05_019", "2018-12-29"⟩ 63 "1"
       "各部门、各单位应当加强对预算收入和支出的管理，不得截留或者动用应当上缴的预算收入"
     methods := [.literal]
     conclusion := "截留和动用均受应缴条件限定，行为之一成立即可。"
     scopeNote := "只查应缴收入，不判断擅改支出用途或责任。"
     externalFacts := ["部门或单位身份、收入应当上缴、实际截留、实际动用。"] },
   fun actor due retained used => scopedResult actor (due.and (retained.or used))⟩

theorem budget_revenue_use (a d i u : FactStatus) :
    (useOfRevenue.expected a d i u = .established ↔
      a = .established ∧ d = .established ∧ (i = .established ∨ u = .established)) ∧
    (useOfRevenue.expected a d i u = .negated ↔
      a = .established ∧ (d = .negated ∨ (i = .negated ∧ u = .negated))) := by
  cases a <;> cases d <;> cases i <;> cases u <;> decide

-- 征收时符合要求，不能抵消随后动用应缴收入的禁止。
theorem budget_collection_then_use (u : FactStatus) :
    collection.expected .established .established .established .established = .established ∧
    useOfRevenue.expected .established .established .negated u = u := by
  cases u <;> decide

example :
    let citations := [collection.reading.source, specialAccount.reading.source,
      disbursement.reading.source, treasuryBar.reading.source, refundTrigger.reading.source,
      refundHandling.reading.source] ++ refundHandling.reading.supporting.map (·.source) ++
      [useOfRevenue.reading.source]
    citations.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(55, "1"), (56, "2"), (57, "1"), (59, "4"), (60, "1"), (60, "1"),
       (60, "1"), (63, "1")] := rfl

end CnLaw.Semantics.Budget.TreasuryExecution
