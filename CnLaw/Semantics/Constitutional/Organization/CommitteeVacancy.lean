import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国全国人民代表大会组织法》第三十四条、第三十六条专门委员会补位与主持

2021 年 3 月 12 日施行的现行文本（`cn_02_006`），官方来源国家法律法规数据库
https://flk.npc.gov.cn/ （核对日期 2026-12-15）。
依次核验第三十四条主任委员、副主任委员、委员的任免范围，以及第三十六条主任委员
主持、副主任委员协助的职权配置。第二十四条关于常务委员会委员长缺位代理的明文
作为体系对照，不直接移用于专门委员会。未建模边界：第三十四条各专门委员会名称
清单和第三十六条顾问条款仅作背景，不纳入本模块的职权判断。闭会期间主任委员空缺
时的主持与补位仅以并列候选解释记录，全部标为 `unverified`，不进入现行规则集，
不擅自定性为立法瑕疵、解释空白或有意留白。
-/
namespace CnLaw.Semantics.CommitteeVacancy

open CnLaw CnLaw.Organization

/-! ## 第三十四条：大会与闭会期间的任免权限 -/

/-- 专门委员会席位类别。三类席位互斥，正确适用的具体席位由外部事实核定；
以单一枚举表示，避免多个独立布尔字段同时为真产生非法输入。 -/
@[legal_model, legal_non_action] inductive AppointmentSeat where
  | chair
  | viceChair
  | member
  deriving DecidableEq, Repr

/-- 全国人民代表大会会议期间，主任委员、副主任委员和委员均由主席团在代表中
提名并会议表决通过。合法席位类别均可进入该程序。 -/
@[legal_model] def plenaryElectable (_ : AppointmentSeat) : FactStatus :=
  .established

/-- 第34条第3款完整款文：第一句规定大会期间三类席位人选由主席团提名、大会表决；
第二句规定闭会期间常务委员会可任免副主任委员和委员。两处均在同一款内。 -/
@[legal_source] def art34p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-12", ArticleId.ordinary 34, "3"⟩
  quotation := "各专门委员会的主任委员、副主任委员和委员的人选由主席团在代表中提名，全国人民代表大会会议表决通过。在大会闭会期间，全国人民代表大会常务委员会可以任免专门委员会的副主任委员和委员，由委员长会议提名，常务委员会会议表决通过。"

@[legal_model] def appointmentSeats : LegalModel (List AppointmentSeat) :=
  ⟨{ source := art34p3
     methods := [.literal]
     conclusion := "专门委员会席位分主任委员、副主任委员和委员三类，用于限定大会期间与闭会期间的任免权限。"
     scopeNote := "仅列明本款提到的三类席位；不判断具体人选资格或其他委员会职务。"
     externalFacts := ["拟任席位是否属于主任委员、副主任委员或委员。"] },
   [.chair, .viceChair, .member]⟩

@[legal_model] def appointmentSeatsMapping : LegalModel.EnumerationMapping appointmentSeats where
  entries := [("主任委员", [.chair]), ("副主任委员", [.viceChair]), ("委员", [.member])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def plenaryElectableModel : LegalModel (AppointmentSeat → FactStatus) :=
  ⟨{ source := art34p3
     methods := [.literal]
     conclusion := "大会期间三类席位均由主席团提名、全国人民代表大会会议表决通过。"
     scopeNote := "只说明本款第一句列明的提名与表决程序适用于三类席位，不判断具体人选是否适格；本款第二句的闭会期间任免范围另见 recessAppointableModel。"
     externalFacts := ["拟任席位是否属于主任委员、副主任委员或委员，以及是否已由主席团提名并经大会表决。"] },
   plenaryElectable⟩

/-- 大会闭会期间，常务委员会只能任免专门委员会的副主任委员和委员；
主任委员不在本句授权范围内。 -/
@[legal_model] def recessAppointable (s : AppointmentSeat) : FactStatus :=
  match s with
  | .chair => .negated
  | .viceChair => .established
  | .member => .established

@[legal_model] def recessAppointableModel : LegalModel (AppointmentSeat → FactStatus) :=
  ⟨{ source := art34p3
     methods := [.literal, .systematic]
     conclusion := "闭会期间常务委员会的任免范围明示限于副主任委员和委员；主任委员不在其中，故单就本款第二句权限应作否定判断。"
     scopeNote := "不判断主任委员能否由其他程序补选，也不把一个席位的权限结论扩张到其他席位；第三十六条主持权归属另见专门模型。"
     externalFacts := ["拟任免席位类别以及是否处于全国人民代表大会闭会期间。"] },
   recessAppointable⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem plenaryElectable_iff (s : AppointmentSeat) :
    plenaryElectableModel.expected s = .established ↔
      s = .chair ∨ s = .viceChair ∨ s = .member := by
  cases s <;> simp [plenaryElectableModel, plenaryElectable]

/-- 防误报；不作为缺陷入库；待法学复核。闭会期间可任免的席位恰好是副主任委员和委员。 -/
theorem recessAppointable_iff (s : AppointmentSeat) :
    recessAppointableModel.expected s = .established ↔
      s = .viceChair ∨ s = .member := by
  cases s <;> simp [recessAppointableModel, recessAppointable]

/-- 防误报；不作为缺陷入库；待法学复核。主任委员席位在大会可经表决产生，
在闭会期间则处于常务委员会任免权限之外。 -/
theorem chair_open_in_recess :
    plenaryElectableModel.expected .chair = .established ∧
      recessAppointableModel.expected .chair = .negated := by
  simp [plenaryElectableModel, recessAppointableModel, plenaryElectable, recessAppointable]

/-! ## 第三十六条：主任委员主持、副主任委员协助 -/

/-- 会议主持与补位所需的事实输入。`chairInOffice` 指主任委员在任，
`chairAble` 指其能够履职；`chairVacant` 指主任委员席位空缺；
`viceChairAvailable` 指副主任委员可到会；`plenaryNomination` 指主席团在代表中提名；
`plenaryVotePassed` 指大会补选表决已通过（尚未通过为 `.negated`，尚未核定为 `.undetermined`）；
该字段只表示表决结果，不表示具体人选已经产生或就任。 -/
@[legal_model] structure CommitteeSituation where
  inPlenarySession : Bool
  chairInOffice : FactStatus
  chairAble : FactStatus
  chairVacant : FactStatus
  viceChairAvailable : FactStatus
  plenaryNomination : FactStatus
  plenaryVotePassed : FactStatus

/-- 第三十六条主任委员主持委员会会议和委员会的工作。副主任委员仅协助，
条文未设委托代行或代理主任委员的授权。外部核定的主任委员在任且能履职时成立。 -/
@[legal_model] def authorizedPresider (f : CommitteeSituation) : FactStatus :=
  f.chairInOffice.and f.chairAble

/-- 第36条第1款完整款文：第一句规定主任委员主持委员会会议和工作，
第二句规定副主任委员协助主任委员工作。 -/
@[legal_source] def art36p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-12", ArticleId.ordinary 36, "1"⟩
  quotation := "各专门委员会主任委员主持委员会会议和委员会的工作。副主任委员协助主任委员工作。"

/-- 第二十四条常务委员会委员长缺位时明文规定在副委员长中推选一人代理；
作为体系对照，不能无文义依据直接移植到专门委员会。 -/
@[legal_source] def art24ChairVacancy : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-12", ArticleId.ordinary 24, "2"⟩
  quotation := "委员长因为健康情况不能工作或者缺位的时候，由常务委员会在副委员长中推选一人代理委员长的职务，直到委员长恢复健康或者全国人民代表大会选出新的委员长为止。"

@[legal_model] def authorizedPresiderModel : LegalModel (CommitteeSituation → FactStatus) :=
  ⟨{ source := art36p1
     methods := [.literal, .systematic]
     supporting := [⟨art24ChairVacancy, .relatedProvision, "同法第二十四条为委员长缺位另设明示代理机制，供体系对照，不当然适用于专门委员会。"⟩]
     conclusion := "专门委员会会议由主任委员主持、工作由主任委员主持；副主任委员只协助。主任委员不在任时，单依本款第二句没有其他法定主持人。"
     scopeNote := "仅判断法定主持权的归属，不推定副主任委员事实上能否临时维持会议；也不排除其他法律、规则或有权解释另行授权。"
     externalFacts := ["主任委员是否在任、能否履职，以及副主任委员是否实际到会。"] },
   authorizedPresider⟩

/-- 主任委员席位空缺的补位路径。大会闭会期间常务委员会的任免范围不含主任委员，
故空缺成立时没有本条可依据的补位路径；大会期间须由主席团在代表中提名并经会议表决通过
（`plenaryVotePassed = .established`）。空缺是否成立不明时补位状态保持未定。
本判断只表示本模型下是否存在法定补位路径，不表示具体人选已经产生或就任；
表决未通过时补位不能成立。 -/
@[legal_model] def chairCanBeFilled (f : CommitteeSituation) : FactStatus :=
  if f.chairVacant = .established then
    if f.inPlenarySession then f.plenaryNomination.and f.plenaryVotePassed else .negated
  else if f.chairVacant = .undetermined then .undetermined
  else .negated

@[legal_model] def chairFillModel : LegalModel (CommitteeSituation → FactStatus) :=
  ⟨{ source := art34p3
     methods := [.literal, .systematic]
     supporting := [⟨art36p1, .relatedProvision, "主持权专属于主任委员，补位空缺关系会议能否依法进行。"⟩]
     conclusion := "闭会期间常务委员会不能任免主任委员，故该期间不存在依第三十四条补位主任委员的路径；大会期间须由主席团在代表中提名并经大会表决通过。该结论只判断法定补位路径是否存在，不推定具体人选已经产生或就任。"
     scopeNote := "只核对本模块已建模的两条路径对主任委员空缺的处理，不判断是否存在其他法定补选或临时主持机制；空缺事实未定时补位状态保持未定；表决未通过时补位不能成立。"
     externalFacts := ["是否处于大会闭会期间、主任委员席位是否空缺、主席团是否提名以及大会补选表决是否已通过。"] },
   chairCanBeFilled⟩

/-- 防误报；不作为缺陷入库；待法学复核。闭会期间主任委员席位空缺时，
本模型下不存在补位路径。 -/
theorem recess_no_fill (f : CommitteeSituation) (h : f.inPlenarySession = false)
    (hv : f.chairVacant = .established) :
    chairFillModel.expected f = .negated := by
  simp [chairFillModel, chairCanBeFilled, h, hv]

/-- 防误报；不作为缺陷入库；待法学复核。补位入口对任意记录的完整三态返回值：
成立恰为大会期间、空缺已核、主席团提名与补选表决通过四者俱备；否定为闭会已核空缺、
或已核空缺且大会期间提名或表决任一项被否、或空缺已否；未定为空缺未核、或大会期间
已核空缺且提名与表决均未被否但至少一项未定。本条覆盖空缺优先分支，并把合取中
一项否、另一项未的情形归入否定而非未定。 -/
theorem chairCanBeFilled_iff (f : CommitteeSituation) :
    (chairFillModel.expected f = .established ↔
      f.inPlenarySession = true ∧ f.chairVacant = .established ∧
        f.plenaryNomination = .established ∧ f.plenaryVotePassed = .established) ∧
    (chairFillModel.expected f = .negated ↔
      f.chairVacant = .negated ∨
        (f.chairVacant = .established ∧ f.inPlenarySession = false) ∨
        (f.chairVacant = .established ∧ f.inPlenarySession = true ∧
          (f.plenaryNomination = .negated ∨ f.plenaryVotePassed = .negated))) ∧
    (chairFillModel.expected f = .undetermined ↔
      f.chairVacant = .undetermined ∨
        (f.chairVacant = .established ∧ f.inPlenarySession = true ∧
          f.plenaryNomination ≠ .negated ∧ f.plenaryVotePassed ≠ .negated ∧
            (f.plenaryNomination = .undetermined ∨ f.plenaryVotePassed = .undetermined))) := by
  cases hv : f.chairVacant <;> cases hp : f.inPlenarySession <;>
    cases hn : f.plenaryNomination <;> cases hvt : f.plenaryVotePassed <;>
    simp [chairFillModel, chairCanBeFilled, FactStatus.and, hv, hp, hn, hvt] <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。大会期间的补位须同时有空缺事实、
主席团提名与补选表决通过。 -/
theorem plenary_fill_iff (f : CommitteeSituation) :
    chairFillModel.expected f = .established ↔
      f.inPlenarySession = true ∧ f.chairVacant = .established ∧
        f.plenaryNomination = .established ∧ f.plenaryVotePassed = .established :=
  (chairCanBeFilled_iff f).1

/-- 防误报；不作为缺陷入库；待法学复核。空缺未核时补位状态优先保持未定，
不受会期、提名与表决输入影响。 -/
theorem chair_fill_undetermined_vacancy_priority (f : CommitteeSituation)
    (h : f.chairVacant = .undetermined) :
    chairFillModel.expected f = .undetermined := by
  simp [chairFillModel, chairCanBeFilled, h]

/-- 防误报；不作为缺陷入库；待法学复核。已核空缺且大会期间，提名或表决任一项被否时，
即使另一项未定，补位仍为否定（强 Kleene 合取中否定优先）。 -/
theorem plenary_fill_negated_of_one_negated (f : CommitteeSituation)
    (hv : f.chairVacant = .established) (hp : f.inPlenarySession = true)
    (h : (f.plenaryNomination = .negated ∧ f.plenaryVotePassed = .undetermined) ∨
      (f.plenaryNomination = .undetermined ∧ f.plenaryVotePassed = .negated)) :
    chairFillModel.expected f = .negated := by
  rcases h with ⟨hn, hvt⟩ | ⟨hn, hvt⟩ <;>
    simp [chairFillModel, chairCanBeFilled, FactStatus.and, hv, hp, hn, hvt]

/-- 防误报；不作为缺陷入库；待法学复核。补位路径成立只表示本条程序条件具备，
不表示具体人选已经产生或就任；表决未通过时补位不能成立。 -/
theorem chair_fill_established_requires_vote_passed (f : CommitteeSituation)
    (h : chairFillModel.expected f = .established) :
    f.plenaryVotePassed = .established :=
  ((chairCanBeFilled_iff f).1.mp h).2.2.2

/-- 防误报；不作为缺陷入库；待法学复核。补选表决未通过时不存在成立的本条补位路径。 -/
theorem chair_fill_not_established_of_vote_not_passed (f : CommitteeSituation)
    (h : f.plenaryVotePassed ≠ .established) :
    chairFillModel.expected f ≠ .established := fun he =>
  h (chair_fill_established_requires_vote_passed f he)

/-- 防误报；不作为缺陷入库；待法学复核。补位路径判断不读取主任委员是否在任、
能否履职或副主任委员能否到会，故不推定具体人选已经产生或就任。 -/
theorem chair_fill_independent_of_presider_facts (f : CommitteeSituation) :
    chairFillModel.expected { f with chairInOffice := .established, chairAble := .established, viceChairAvailable := .established } =
      chairFillModel.expected f := by
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。主持入口对任意记录的完整三态返回值：
在任且能履职时成立；任一方被否即否定（否定优先）；双方均未被否且至少一方未定时未定。 -/
theorem authorizedPresider_iff (f : CommitteeSituation) :
    (authorizedPresiderModel.expected f = .established ↔
      f.chairInOffice = .established ∧ f.chairAble = .established) ∧
    (authorizedPresiderModel.expected f = .negated ↔
      f.chairInOffice = .negated ∨ f.chairAble = .negated) ∧
    (authorizedPresiderModel.expected f = .undetermined ↔
      f.chairInOffice ≠ .negated ∧ f.chairAble ≠ .negated ∧
        (f.chairInOffice = .undetermined ∨ f.chairAble = .undetermined)) := by
  cases hi : f.chairInOffice <;> cases ha : f.chairAble <;>
    simp [authorizedPresiderModel, authorizedPresider, FactStatus.and, hi, ha] <;> decide

/-- 防误报；不作为缺陷入库；待法学复核。副主任委员是否到会不改变法定主持权的归属。 -/
theorem viceChair_does_not_authorize_presiding (f : CommitteeSituation) :
    authorizedPresiderModel.expected { f with viceChairAvailable := .established } =
      authorizedPresiderModel.expected f := by
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。闭会期间主任委员空缺时，在同一个
`CommitteeSituation` 上，第三十四条未提供补位路径，第三十六条的法定主持权亦不成立；
副主任委员可到会、拟补选表决均不改变结论。 -/
theorem recess_vacancy_deadlock (f : CommitteeSituation)
    (h : f.inPlenarySession = false) (hv : f.chairVacant = .established) :
    authorizedPresiderModel.expected
        { f with chairInOffice := .negated, viceChairAvailable := .established,
                 plenaryVotePassed := .established } = .negated ∧
      chairFillModel.expected
        { f with chairInOffice := .negated, viceChairAvailable := .established,
                 plenaryVotePassed := .established } = .negated := by
  constructor
  · simp [authorizedPresiderModel, authorizedPresider, FactStatus.and]
  · simp [chairFillModel, chairCanBeFilled, h, hv]

/-! ## 并列候选解释：均未核验，不进入现行规则集 -/

/-- “闭会期间主任委员空缺时会议可由谁主持”的两个候选解释：
`analogy = false` 严格依第三十六条主任委员专属主持；`analogy = true` 类推第二十四条
或由副主任委员临时主持。两者均标 `unverified`，不构成现行规则。 -/
@[legal_auxiliary "闭会期间主任委员空缺主持规则的未核验候选解释"]
def presidingCandidate (analogy : Bool) : Interpretation.Candidate CommitteeSituation where
  id := if analogy then "npcCommittee.preside.analogy"
    else "npcCommittee.preside.literal"
  provisionId := "cn_02_006:34,36"
  methods := if analogy then [.systematic, .purposive] else [.literal]
  basis := {
    kind := .statutoryText
    sourceTitle := "《中华人民共和国全国人民代表大会组织法》第三十四条、第三十六条"
    scopeNote := "比较闭会期间主任委员空缺时副主任委员能否主持的候选解释；第二十四条规定委员长缺位代理但未明文适用于专门委员会。" }
  status := .unverified
  applies := fun f => f.inPlenarySession = false ∧ f.chairVacant = .established
  holds := fun f =>
    if analogy then
      authorizedPresiderModel.expected f = .established ∨
        (f.chairInOffice = .negated ∧ f.viceChairAvailable = .established)
    else authorizedPresiderModel.expected f = .established

/-- 防误报；不作为缺陷入库；待法学复核。两个候选解释均未核验，适用域同为“大会闭会
且主任委员席位空缺已核”；存在同一见证同时进入两项适用域且结论分歧（严格文义否、
类推读法真）；处于大会期间或空缺未核时两项均退出适用域；本定理直接调用两项候选的
`applies` 与 `holds` 定义，不以任一方为现行规则。 -/
theorem vacancy_candidates_unverified_and_disagree :
    (presidingCandidate false).isCurrent = false ∧
    (presidingCandidate true).isCurrent = false ∧
    (∀ f : CommitteeSituation, (presidingCandidate false).applies f ↔
      f.inPlenarySession = false ∧ f.chairVacant = .established) ∧
    (∀ f : CommitteeSituation, (presidingCandidate true).applies f ↔
      f.inPlenarySession = false ∧ f.chairVacant = .established) ∧
    (∃ w : CommitteeSituation,
      (presidingCandidate false).applies w ∧
      (presidingCandidate true).applies w ∧
      ¬ (presidingCandidate false).holds w ∧
      (presidingCandidate true).holds w) ∧
    (∀ f : CommitteeSituation,
      (f.inPlenarySession = true ∨ f.chairVacant = .undetermined) →
        ¬ (presidingCandidate false).applies f ∧
        ¬ (presidingCandidate true).applies f) ∧
    Interpretation.DisagreeOn
      (fun f => f.inPlenarySession = false ∧ f.chairVacant = .established)
      (presidingCandidate false).holds (presidingCandidate true).holds := by
  let w : CommitteeSituation :=
    { inPlenarySession := false, chairInOffice := .negated, chairAble := .undetermined
      chairVacant := .established, viceChairAvailable := .established,
      plenaryNomination := .undetermined, plenaryVotePassed := .undetermined }
  have hstrict : ¬ (presidingCandidate false).holds w := by
    simp [presidingCandidate, w, authorizedPresiderModel, authorizedPresider, FactStatus.and]
  have hanalogy : (presidingCandidate true).holds w := by
    simp [presidingCandidate, w]
  refine ⟨rfl, rfl, ?_, ?_, ⟨w, ?_, ?_, hstrict, hanalogy⟩, ?_, ?_⟩
  · intro f; simp [presidingCandidate]
  · intro f; simp [presidingCandidate]
  · simp [presidingCandidate, w]
  · simp [presidingCandidate, w]
  · intro f hf
    rcases hf with hp | hu
    · simp [presidingCandidate, hp]
    · simp [presidingCandidate, hu]
  · refine ⟨w, ?_, Or.inr ⟨hanalogy, hstrict⟩⟩
    simp [w]

end CnLaw.Semantics.CommitteeVacancy
