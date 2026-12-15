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

/-- 专门委员会席位类别。正确适用的具体席位由外部事实核定。 -/
@[legal_model] structure AppointmentSeat where
  chair : Bool
  viceChair : Bool
  member : Bool

/-- 全国人民代表大会会议期间，主任委员、副主任委员和委员均由主席团在代表中
提名并会议表决通过。 -/
@[legal_model] def plenaryElectable (s : AppointmentSeat) : FactStatus :=
  if s.chair || s.viceChair || s.member then .established else .undetermined

@[legal_source] def art34Plenary : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-12", ArticleId.ordinary 34, "1"⟩
  quotation := "各专门委员会的主任委员、副主任委员和委员的人选由主席团在代表中提名，全国人民代表大会会议表决通过。"

@[legal_model] def plenaryElectableModel : LegalModel (AppointmentSeat → FactStatus) :=
  ⟨{ source := art34Plenary
     methods := [.literal]
     conclusion := "大会期间三类席位均由主席团提名、全国人民代表大会会议表决通过。"
     scopeNote := "只说明本句列明的提名与表决程序适用于三类席位，不判断具体人选是否适格。"
     externalFacts := ["拟任席位是否属于主任委员、副主任委员或委员，以及是否已由主席团提名并经大会表决。"] },
   plenaryElectable⟩

/-- 大会闭会期间，常务委员会只能任免专门委员会的副主任委员和委员；
主任委员不在本句授权范围内。 -/
@[legal_model] def recessAppointable (s : AppointmentSeat) : FactStatus :=
  if s.viceChair || s.member then .established
  else if s.chair then .negated
  else .undetermined

@[legal_source] def art34Recess : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-12", ArticleId.ordinary 34, "2"⟩
  quotation := "在大会闭会期间，全国人民代表大会常务委员会可以任免专门委员会的副主任委员和委员，由委员长会议提名，常务委员会会议表决通过。"

@[legal_model] def recessAppointableModel : LegalModel (AppointmentSeat → FactStatus) :=
  ⟨{ source := art34Recess
     methods := [.literal, .systematic]
     supporting := [⟨art34Plenary, .relatedProvision, "同条前句保留大会期间对主任委员的选举表决。"⟩]
     conclusion := "闭会期间常务委员会的任免范围明示限于副主任委员和委员；主任委员不在其中，故单就本句权限应作否定判断。"
     scopeNote := "不判断主任委员能否由其他程序补选，也不把一个席位的权限结论扩张到其他席位。"
     externalFacts := ["拟任免席位类别以及是否处于全国人民代表大会闭会期间。"] },
   recessAppointable⟩

/-- 防误报；不作为缺陷入库；待法学复核。 -/
theorem plenaryElectable_iff (s : AppointmentSeat) :
    plenaryElectableModel.expected s = .established ↔
      s.chair = true ∨ s.viceChair = true ∨ s.member = true := by
  cases s with
  | mk c v m => cases c <;> cases v <;> cases m <;>
      simp [plenaryElectableModel, plenaryElectable]

/-- 防误报；不作为缺陷入库；待法学复核。闭会期间可任免的席位恰好是副主任委员和委员。 -/
theorem recessAppointable_iff (s : AppointmentSeat) :
    recessAppointableModel.expected s = .established ↔
      s.viceChair = true ∨ s.member = true := by
  cases s with
  | mk c v m => cases c <;> cases v <;> cases m <;>
      simp [recessAppointableModel, recessAppointable]

/-- 防误报；不作为缺陷入库；待法学复核。主任委员席位在大会可经表决产生，
在闭会期间则处于常务委员会任免权限之外。 -/
theorem chair_open_in_recess (s : AppointmentSeat) (hc : s.chair = true)
    (hv : s.viceChair = false) (hm : s.member = false) :
    plenaryElectableModel.expected s = .established ∧
      recessAppointableModel.expected s = .negated := by
  simp [plenaryElectableModel, recessAppointableModel, plenaryElectable,
    recessAppointable, hc, hv, hm]

/-! ## 第三十六条：主任委员主持、副主任委员协助 -/

/-- 会议主持与补位所需的事实输入。`chairInOffice` 指主任委员在任，
`chairAble` 指其能够履职；`chairVacant` 指主任委员席位空缺；
`viceChairAvailable` 指副主任委员可到会；`plenaryVote` 指大会拟表决补选。 -/
@[legal_model] structure CommitteeSituation where
  inPlenarySession : Bool
  chairInOffice : FactStatus
  chairAble : FactStatus
  chairVacant : FactStatus
  viceChairAvailable : FactStatus
  plenaryVote : FactStatus

/-- 第三十六条主任委员主持委员会会议和委员会的工作。副主任委员仅协助，
条文未设委托代行或代理主任委员的授权。外部核定的主任委员在任且能履职时成立。 -/
@[legal_model] def authorizedPresider (f : CommitteeSituation) : FactStatus :=
  f.chairInOffice.and f.chairAble

@[legal_source] def art36Chair : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-12", ArticleId.ordinary 36, "1"⟩
  quotation := "各专门委员会主任委员主持委员会会议和委员会的工作。"

@[legal_source] def art36Assist : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-12", ArticleId.ordinary 36, "2"⟩
  quotation := "副主任委员协助主任委员工作。"

/-- 第二十四条常务委员会委员长缺位时明文规定在副委员长中推选一人代理；
作为体系对照，不能无文义依据直接移植到专门委员会。 -/
@[legal_source] def art24ChairVacancy : LawSource.SourceText where
  provision := ⟨.registered "cn_02_006", "2021-03-12", ArticleId.ordinary 24, "2"⟩
  quotation := "委员长因为健康情况不能工作或者缺位的时候，由常务委员会在副委员长中推选一人代理委员长的职务，直到委员长恢复健康或者全国人民代表大会选出新的委员长为止。"

@[legal_model] def authorizedPresiderModel : LegalModel (CommitteeSituation → FactStatus) :=
  ⟨{ source := art36Chair
     methods := [.literal, .systematic]
     supporting := [⟨art36Assist, .relatedProvision, "副主任委员的法定职能是协助，而非主持或代行。"⟩,
       ⟨art24ChairVacancy, .relatedProvision, "同法第二十四条为委员长缺位另设明示代理机制，供体系对照，不当然适用于专门委员会。"⟩]
     conclusion := "专门委员会会议由主任委员主持、工作由主任委员主持；副主任委员只协助。主任委员不在任时，单依本句没有其他法定主持人。"
     scopeNote := "仅判断法定主持权的归属，不推定副主任委员事实上能否临时维持会议；也不排除其他法律、规则或有权解释另行授权。"
     externalFacts := ["主任委员是否在任、能否履职，以及副主任委员是否实际到会。"] },
   authorizedPresider⟩

/-- 主任委员席位空缺的补位路径。大会闭会期间常务委员会的任免范围不含主任委员，
故闭会期间没有本条可依据的补位路径；大会期间则须有补选表决。 -/
@[legal_model] def chairCanBeFilled (f : CommitteeSituation) : FactStatus :=
  if f.inPlenarySession then f.chairVacant.and f.plenaryVote else .negated

@[legal_model] def chairFillModel : LegalModel (CommitteeSituation → FactStatus) :=
  ⟨{ source := art34Recess
     methods := [.literal, .systematic]
     supporting := [⟨art34Plenary, .relatedProvision, "大会期间主任委员由主席团提名并由大会表决。"⟩,
       ⟨art36Chair, .relatedProvision, "主持权专属于主任委员，补位空缺关系会议能否依法进行。"⟩]
     conclusion := "闭会期间常务委员会不能任免主任委员，故该期间不存在依第三十四条补位主任委员的路径；大会期间须由主席团提名并交付表决。"
     scopeNote := "只核对本模块已建模的两条路径对主任委员空缺的处理，不判断是否存在其他法定补选或临时主持机制。"
     externalFacts := ["是否处于大会闭会期间、主任委员席位是否空缺以及大会是否完成补选表决。"] },
   chairCanBeFilled⟩

/-- 防误报；不作为缺陷入库；待法学复核。任意闭会期间情形均无本模型下的主任委员补位路径。 -/
theorem recess_no_fill (f : CommitteeSituation) (h : f.inPlenarySession = false) :
    chairFillModel.expected f = .negated := by
  simp [chairFillModel, chairCanBeFilled, h]

/-- 防误报；不作为缺陷入库；待法学复核。大会期间的补位须同时有空缺事实与补选表决。 -/
theorem plenary_fill_iff (f : CommitteeSituation) :
    chairFillModel.expected f = .established ↔
      f.inPlenarySession = true ∧ f.chairVacant = .established ∧
        f.plenaryVote = .established := by
  cases h : f.inPlenarySession <;>
    simp [chairFillModel, chairCanBeFilled, h, FactStatus.and_eq_established_iff]

/-- 防误报；不作为缺陷入库；待法学复核。副主任委员是否到会不改变法定主持权的归属。 -/
theorem viceChair_does_not_authorize_presiding (f : CommitteeSituation) :
    authorizedPresiderModel.expected { f with viceChairAvailable := .established } =
      authorizedPresiderModel.expected f := by
  rfl

/-- 防误报；不作为缺陷入库；待法学复核。闭会期间主任委员空缺时，第三十四条未提供
补位路径，第三十六条的法定主持权亦不成立；副主任委员可到会、拟补选表决均不改变结论。 -/
theorem recess_vacancy_deadlock (f : CommitteeSituation)
    (h : f.inPlenarySession = false) (_hv : f.chairVacant = .established) :
    authorizedPresiderModel.expected
        { f with chairInOffice := .negated, viceChairAvailable := .established } = .negated ∧
      chairFillModel.expected { f with plenaryVote := .established } = .negated := by
  constructor
  · simp [authorizedPresiderModel, authorizedPresider, FactStatus.and]
  · simp [chairFillModel, chairCanBeFilled, h]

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
  applies := fun _ => True
  holds := fun f =>
    if analogy then
      authorizedPresiderModel.expected f = .established ∨
        (f.chairInOffice = .negated ∧ f.viceChairAvailable = .established)
    else authorizedPresiderModel.expected f = .established

/-- 防误报；不作为缺陷入库；待法学复核。两个候选解释均未核验，且在闭会期间主任委员
空缺而副主任委员可到会时产生解释分歧；本定理不以任一方为现行规则。 -/
theorem vacancy_candidates_unverified_and_disagree :
    (presidingCandidate false).isCurrent = false ∧
    (presidingCandidate true).isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f => f.inPlenarySession = false ∧ f.chairInOffice = .negated)
      (fun f => authorizedPresiderModel.expected f = .established)
      (fun f => authorizedPresiderModel.expected f = .established ∨
        (f.chairInOffice = .negated ∧ f.viceChairAvailable = .established)) := by
  let w : CommitteeSituation :=
    { inPlenarySession := false, chairInOffice := .negated, chairAble := .undetermined
      chairVacant := .established, viceChairAvailable := .established,
      plenaryVote := .undetermined }
  have hfalse : authorizedPresiderModel.expected w ≠ .established := by
    simp [w, authorizedPresiderModel, authorizedPresider, FactStatus.and]
  refine ⟨rfl, rfl, ?_⟩
  refine ⟨w, ⟨rfl, rfl⟩, Or.inr ⟨?_, hfalse⟩⟩
  exact Or.inr ⟨rfl, rfl⟩

end CnLaw.Semantics.CommitteeVacancy
