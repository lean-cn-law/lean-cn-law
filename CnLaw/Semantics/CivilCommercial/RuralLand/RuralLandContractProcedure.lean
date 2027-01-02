import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 农村土地承包程序、承包期限与承包合同登记

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日施行；
原文取自 `corpus/rural_land_contract_law.md`）第二章第二节与第三节。

## 覆盖条号

- 建模：第 19、20、21、22、23、24、25、26 条（8 条，二字样式条文均进入判断）。

## 建模口径

- 第 19 条：承包方案同意门槛采用精确整数比较（本集体经济组织成员的村民会议三分之二
  以上成员或者三分之二以上村民代表的同意），以 `Bool` 判定并给出整数边界定理；第一项
  的平等承包权、自愿放弃与第二项的民主协商原则以说明承载，不另设判定谓词。
- 第 20 条：五个步骤的完成状态采用强 Kleene 三值合取（任一步否定则否、无否定而有
  待核则待定）；五步均成立时，再要求按时间先后记录的实际办理顺序与法定五步顺序一致，
  倒置、遗漏或重复均不成立。仅记录五步"齐备"不能替代实际先后关系的核对。
- 第 21 条：耕地、草地、林地承包期限的阶梯区间与届满延长区间；属政策性阶梯
  （constructiveLeave），不作缺陷登记。
- 第 22 条："一般包括"六项条款按文本清单记录；"一般包括"不当作效力性强制规定，缺失
  条款是否影响合同效力由其他规范调整，不在此判。第一款书面形式另判。
- 第 23 条：合同成立生效并取得土地承包经营权；登记不是取得要件，与第 24 条的登记及
  证书确认分离。
- 第 24 条：统一登记与证书确认；证书须列入具有土地承包经营权的全部家庭成员；除证书
  工本费外不得收取其他费用（工本费的收取标准由规定另行确定，不在此判）。
- 第 25、26 条：合同生效后承办人、负责人变动或集体经济组织分立、合并不得成为变更、
  解除理由；国家机关及其工作人员利用职权干涉、变更、解除承包合同即落入禁止。

零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.RuralLand.ContractProcedure

open CnLaw
open CnLaw.LegalModel
open CnLaw.LawSource
open CnLaw.Organization

@[legal_auxiliary "三值逻辑强 Kleene 析取与成立的纯辅助等价引理，不对应独立规范判断"]
private theorem fs_or_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 法源 -/

@[legal_source] def art19Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 19, "1"⟩
  quotation := "土地承包应当遵循以下原则：\n（一）按照规定统一组织承包时，本集体经济组织成员依法平等地行使承包土地的权利，也可以自愿放弃承包土地的权利；\n（二）民主协商，公平合理；\n（三）承包方案应当按照本法第十三条的规定，依法经本集体经济组织成员的村民会议三分之二以上成员或者三分之二以上村民代表的同意；\n（四）承包程序合法。"

@[legal_source] def art20Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 20, "1"⟩
  quotation := "土地承包应当按照以下程序进行：\n（一）本集体经济组织成员的村民会议选举产生承包工作小组；\n（二）承包工作小组依照法律、法规的规定拟订并公布承包方案；\n（三）依法召开本集体经济组织成员的村民会议，讨论通过承包方案；\n（四）公开组织实施承包方案；\n（五）签订承包合同。"

@[legal_source] def art21p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 21, "1"⟩
  quotation := "耕地的承包期为三十年。草地的承包期为三十年至五十年。林地的承包期为三十年至七十年。"

@[legal_source] def art21p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 21, "2"⟩
  quotation := "前款规定的耕地承包期届满后再延长三十年，草地、林地承包期届满后依照前款规定相应延长。"

@[legal_source] def art22p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 22, "1"⟩
  quotation := "发包方应当与承包方签订书面承包合同。"

@[legal_source] def art22p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 22, "2"⟩
  quotation := "承包合同一般包括以下条款：\n（一）发包方、承包方的名称，发包方负责人和承包方代表的姓名、住所；\n（二）承包土地的名称、坐落、面积、质量等级；\n（三）承包期限和起止日期；\n（四）承包土地的用途；\n（五）发包方和承包方的权利和义务；\n（六）违约责任。"

@[legal_source] def art23Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 23, "1"⟩
  quotation := "承包合同自成立之日起生效。承包方自承包合同生效时取得土地承包经营权。"

@[legal_source] def art24p1Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 24, "1"⟩
  quotation := "国家对耕地、林地和草地等实行统一登记，登记机构应当向承包方颁发土地承包经营权证或者林权证等证书，并登记造册，确认土地承包经营权。"

@[legal_source] def art24p2Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 24, "2"⟩
  quotation := "土地承包经营权证或者林权证等证书应当将具有土地承包经营权的全部家庭成员列入。"

@[legal_source] def art24p3Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 24, "3"⟩
  quotation := "登记机构除按规定收取证书工本费外，不得收取其他费用。"

@[legal_source] def art25Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 25, "1"⟩
  quotation := "承包合同生效后，发包方不得因承办人或者负责人的变动而变更或者解除，也不得因集体经济组织的分立或者合并而变更或者解除。"

@[legal_source] def art26Text : SourceText where
  provision := ⟨.registered "rural_land_contract_law", "2018-12-29", 26, "1"⟩
  quotation := "国家机关及其工作人员不得利用职权干涉农村土地承包或者变更、解除承包合同。"

/-! ## 第 19 条 承包原则与承包方案同意门槛 -/

/-- 同意人数是否达到应到人数的三分之二以上；总数非正或同意人数超过总数时不构成有效表决。 -/
@[legal_model] def twoThirds (total yes : Nat) : Bool :=
  decide (0 < total) && decide (yes ≤ total) && decide (2 * total ≤ 3 * yes)

/-- 承包方案经本集体经济组织成员的村民会议三分之二以上成员或者三分之二以上
村民代表同意之一，即达到第十九条第三项的门槛。 -/
@[legal_model] def proposalApproved
    (memberTotal memberYes repTotal repYes : Nat) : Bool :=
  twoThirds memberTotal memberYes || twoThirds repTotal repYes

@[legal_model] def art19Binding : LegalModel (Nat → Nat → Nat → Nat → Bool) :=
  ⟨{ source := art19Text, methods := [.literal]
     conclusion := "承包方案应当依法经本集体经济组织成员的村民会议三分之二以上成员或者三分之二以上村民代表的同意，二者达到其一即通过；第一项的平等承包权与自愿放弃、第二项的民主协商原则以说明承载。"
     scopeNote := "只判第三项的同意门槛；会议是否为村民会议、代表如何产生、第（一）项的自愿放弃是否真实、第（二）项的公平合理由外部事实与第十三条另定，不在本判断内。整数比较先校验总数非正与同意人数不超过应到人数，再采用交叉相乘 2 × 应到人数 ≤ 3 × 同意人数，恰好三分之二为通过；同意数超过总数或总数为零时表决不自洽、不通过。"
     externalFacts := ["村民会议成员总数与同意人数", "村民代表总数与同意人数"] },
   proposalApproved⟩

theorem twoThirds_iff (total yes : Nat) :
    twoThirds total yes = true ↔ 0 < total ∧ yes ≤ total ∧ 2 * total ≤ 3 * yes := by
  simp [twoThirds, decide_eq_true_eq, and_assoc]

/-- 同意票数超过应到总数时属不自洽输入，不构成有效表决，不能借交叉相乘通过。 -/
theorem twoThirds_rejects_votes_exceeding_total : twoThirds 3 4 = false := by decide

/-- 三人村民会议中两人同意，恰好达到三分之二，门槛通过。 -/
theorem twoThirds_exact_three : twoThirds 3 2 = true := by decide

/-- 三人村民会议中仅一人同意，不足三分之二。 -/
theorem twoThirds_three_one : twoThirds 3 1 = false := by decide

/-- 百人村民会议须六十七人同意，六十六人仍不足三分之二。 -/
theorem twoThirds_hundred_boundary :
    twoThirds 100 67 = true ∧ twoThirds 100 66 = false := by decide

/-- 两种同意口径为或：成员会议门槛与村民代表门槛任一成立，方案即通过。 -/
theorem proposalApproved_iff (mt my rt ry : Nat) :
    proposalApproved mt my rt ry = true ↔
      twoThirds mt my = true ∨ twoThirds rt ry = true := by
  simp [proposalApproved]

/-- 村民会议成员达到门槛时，代表门槛无须再行成立。 -/
theorem proposalApproved_member_sufficient (mt my rt ry : Nat)
    (h : twoThirds mt my = true) : proposalApproved mt my rt ry = true := by
  simp [proposalApproved, h]

/-! ## 第 20 条 承包五步程序 -/

/-- 第二十条规定的五步承包程序的步骤标签。 -/
@[legal_auxiliary "第二十条五步承包程序的分类标签，仅作步骤标识"]
inductive ProcedureStep where
  | electGroup
  | draftAndPublish
  | discussAndApprove
  | implement
  | signContract
  deriving DecidableEq, Repr

/-- 第二十条的法定顺序：第（一）项选举工作小组、第（二）项拟订并公布方案、第（三）项
村民会议讨论通过、第（四）项公开组织实施、第（五）项签订承包合同。 -/
@[legal_auxiliary "第二十条法定五步顺序的清单，是实际履行顺序核对的法定基准"]
def statutoryProcedure : List ProcedureStep :=
  [.electGroup, .draftAndPublish, .discussAndApprove, .implement, .signContract]

/-- 实际办理记录（按时间先后排列的步骤标签）是否与第二十条法定顺序完全一致：五步各一次，
无倒置、无遗漏、无重复。 -/
@[legal_model] def traceFollowsStatute (actual : List ProcedureStep) : Bool :=
  decide (actual = statutoryProcedure)

/-- 五步完成状态按法定步骤顺序排列，供强 Kleene 三值合取使用。 -/
@[legal_auxiliary "五步完成状态的列表排列，只用于三值合取，不对应独立规范判断"]
def procedureStatuses (elect draft approve implement sign : FactStatus) : List FactStatus :=
  [elect, draft, approve, implement, sign]

/-- 第二十条五步程序的完整判断。先对五步完成状态作强 Kleene 合取：任一步被否定则否；
无否定而有待核则待定。仅当五步均成立时，才核对实际办理记录 `actual` 的时间先后是否
与法定顺序一致；顺序倒置、遗漏或重复时程序不成立。`actual` 是按时间先后列出的
五步办理记录，不是仅有步骤标签的集合。 -/
@[legal_model] def procedureComplete (actual : List ProcedureStep)
    (elect draft approve implement sign : FactStatus) : FactStatus :=
  match FactStatus.all (procedureStatuses elect draft approve implement sign) with
  | .established => FactStatus.ofBool (traceFollowsStatute actual)
  | .negated => .negated
  | .undetermined => .undetermined

@[legal_model] def art20Binding : LegalModel
    (List ProcedureStep → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art20Text, methods := [.literal]
     conclusion := "土地承包应当按照第（一）项至第（五）项的顺序进行：先选举承包工作小组，再拟订并公布承包方案，经村民会议讨论通过后公开组织实施，最后签订承包合同。五步的完成状态均为成立且按时间先后记录的实际办理顺序与法定顺序一致时，程序成立；任一步被否定时程序不成立；无否定而有待核时程序待定；实施先于讨论通过等倒置，以及遗漏、重复办理的，即使五步在记录中均出现也不成立。"
     scopeNote := "本判断只核对各步的完成状态与五步办理记录的实际先后。各步骤的实体内容（选举是否合法、方案是否公布、会议是否依法召开、实施是否公开、合同是否成立生效）及实际时间顺序由外部证据核定后作为输入，不在本判断内。`actual` 必须按时间先后列出五步的办理记录；五步以外的程序事实以及重复办理的效力不在本模型内。本判断不认定承包合同效力。程序标准与第（三）项的同意门槛分属第 19、20 条，各自独立判断。"
     externalFacts := ["是否已选举承包工作小组", "是否已依法拟订并公布承包方案", "村民会议是否已讨论通过承包方案", "是否已公开组织实施承包方案", "是否已签订承包合同", "五步实际办理的时间先后记录"] },
   procedureComplete⟩

/-- 程序成立当且仅当五步状态均成立，且实际办理记录与法定先后顺序一致。 -/
theorem procedureComplete_eq_established_iff (actual : List ProcedureStep)
    (elect draft approve implement sign : FactStatus) :
    procedureComplete actual elect draft approve implement sign = .established ↔
      FactStatus.all (procedureStatuses elect draft approve implement sign) = .established ∧
        traceFollowsStatute actual = true := by
  unfold procedureComplete
  cases FactStatus.all (procedureStatuses elect draft approve implement sign) with
  | established => simp [FactStatus.ofBool_eq_established_iff]
  | negated => simp
  | undetermined => simp

theorem procedureComplete_iff (actual : List ProcedureStep)
    (elect draft approve implement sign : FactStatus) :
    procedureComplete actual elect draft approve implement sign = .established ↔
      elect = .established ∧ draft = .established ∧ approve = .established ∧
        implement = .established ∧ sign = .established ∧ traceFollowsStatute actual = true := by
  rw [procedureComplete_eq_established_iff, FactStatus.all_eq_established_iff]
  simp [procedureStatuses, and_assoc]

/-- 强 Kleene 合取的三值结果原样保留：未定不会因加入顺序核对而被折成否定。 -/
theorem procedureComplete_eq_undetermined_iff (actual : List ProcedureStep)
    (elect draft approve implement sign : FactStatus) :
    procedureComplete actual elect draft approve implement sign = .undetermined ↔
      FactStatus.all (procedureStatuses elect draft approve implement sign) = .undetermined := by
  unfold procedureComplete
  cases FactStatus.all (procedureStatuses elect draft approve implement sign) <;>
    simp [FactStatus.ofBool_ne_undetermined]

/-- 任一步被否定时，无论其余步骤状态如何、实际办理顺序如何，程序判断均为否定。 -/
theorem procedureComplete_negated_of_step_negated (actual : List ProcedureStep)
    (elect draft approve implement sign : FactStatus)
    (h : FactStatus.negated ∈ procedureStatuses elect draft approve implement sign) :
    procedureComplete actual elect draft approve implement sign = .negated := by
  have hall : FactStatus.all (procedureStatuses elect draft approve implement sign) = .negated :=
    (FactStatus.all_eq_negated_iff _).2 ⟨.negated, h, rfl⟩
  simp [procedureComplete, hall]

/-- 无否定且至少一步待核时，无论办理顺序如何，程序判断均为待定。 -/
theorem procedureComplete_undetermined_of_pending (actual : List ProcedureStep)
    (elect draft approve implement sign : FactStatus)
    (hno : ∀ x ∈ procedureStatuses elect draft approve implement sign, x ≠ .negated)
    (hpending : ∃ x ∈ procedureStatuses elect draft approve implement sign, x = .undetermined) :
    procedureComplete actual elect draft approve implement sign = .undetermined := by
  rw [procedureComplete_eq_undetermined_iff]
  exact (FactStatus.all_eq_undetermined_iff _).2 ⟨hno, hpending⟩

/-- 五步均成立且实际办理记录为法定顺序时，程序成立。 -/
theorem procedure_statutory_order_complete :
    procedureComplete statutoryProcedure .established .established .established .established
      .established = .established := by
  decide

/-- 评审反例：先公开组织实施（第四项）、后开会讨论通过（第三项）的倒置记录，即使五步
均已完成，也不能认定依次履行了第二十条的程序。 -/
theorem procedure_reversed_order_rejected :
    procedureComplete
      [.electGroup, .draftAndPublish, .implement, .discussAndApprove, .signContract]
      .established .established .established .established .established = .negated := by
  decide

/-- 遗漏任一步的办理记录时，即使其余步骤状态均成立，也不成立法定五步顺序。 -/
theorem procedure_missing_step_record_rejected :
    procedureComplete
      [.electGroup, .draftAndPublish, .discussAndApprove, .implement]
      .established .established .established .established .established = .negated := by
  decide

/-- 重复办理记录的步骤标签时，也不成立法定五步顺序。 -/
theorem procedure_duplicate_step_record_rejected :
    procedureComplete
      [.electGroup, .draftAndPublish, .discussAndApprove, .discussAndApprove, .implement,
        .signContract]
      .established .established .established .established .established = .negated := by
  decide

/-- 未签订承包合同时，五步程序不成立。 -/
theorem procedure_incomplete_without_contract (actual : List ProcedureStep)
    (elect draft approve implement : FactStatus) :
    procedureComplete actual elect draft approve implement .negated = .negated := by
  have hmem : FactStatus.negated ∈
      procedureStatuses elect draft approve implement .negated := by
    simp [procedureStatuses]
  exact procedureComplete_negated_of_step_negated _ _ _ _ _ _ hmem

/-- 承包方案未获村民会议通过时，五步程序不成立。 -/
theorem procedure_incomplete_without_approval (actual : List ProcedureStep)
    (elect draft implement sign : FactStatus) :
    procedureComplete actual elect draft .negated implement sign = .negated := by
  have hmem : FactStatus.negated ∈
      procedureStatuses elect draft .negated implement sign := by
    simp [procedureStatuses]
  exact procedureComplete_negated_of_step_negated _ _ _ _ _ _ hmem

/-- 第四步（公开组织实施）待核、其余步骤成立时，程序完成与否仍待定。 -/
theorem procedure_pending_step :
    procedureComplete statutoryProcedure .established .established .established .undetermined
      .established = .undetermined := by
  have hno : ∀ x ∈ procedureStatuses .established .established .established .undetermined
      .established, x ≠ .negated := by
    simp [procedureStatuses]
  have hpending : ∃ x ∈ procedureStatuses .established .established .established .undetermined
      .established, x = .undetermined := by
    exact ⟨.undetermined, by simp [procedureStatuses], rfl⟩
  exact procedureComplete_undetermined_of_pending _ _ _ _ _ _ hno hpending

/-- 第一步（选举承包工作小组）待核、其余步骤成立时，程序同样待定，不得折为否定。 -/
theorem procedure_pending_first_step :
    procedureComplete statutoryProcedure .undetermined .established .established .established
      .established = .undetermined := by
  have hno : ∀ x ∈ procedureStatuses .undetermined .established .established .established
      .established, x ≠ .negated := by
    simp [procedureStatuses]
  have hpending : ∃ x ∈ procedureStatuses .undetermined .established .established .established
      .established, x = .undetermined := by
    exact ⟨.undetermined, by simp [procedureStatuses], rfl⟩
  exact procedureComplete_undetermined_of_pending _ _ _ _ _ _ hno hpending

/-- 五步标签两两不同，仅说明步骤标签不混同；实际履行先后另由 `traceFollowsStatute` 核对。 -/
@[legal_auxiliary "五步标签互异只是标签事实，不表示实际履行顺序"]
theorem five_steps_nodup :
    [ProcedureStep.electGroup, .draftAndPublish, .discussAndApprove,
      .implement, .signContract].Nodup := by decide

/-! ## 第 21 条 承包期限阶梯与届满延长 -/

/-- 第二十一条区分的耕地、草地、林地三类承包地。 -/
@[legal_auxiliary "第二十一条承包地类别，仅作文本分类"]
inductive LandCategory where
  | farmland
  | grassland
  | forestland
  deriving DecidableEq, Repr

/-- 各承包地类别的最短承包期限（年）：三类均为 30 年。 -/
@[legal_model] def termMin : LandCategory → Nat
  | .farmland => 30
  | .grassland => 30
  | .forestland => 30

/-- 各承包地类别的最长承包期限（年）：耕地 30，草地 50，林地 70。 -/
@[legal_model] def termMax : LandCategory → Nat
  | .farmland => 30
  | .grassland => 50
  | .forestland => 70

/-- 承包期限是否落入法定区间（含端点）。 -/
@[legal_model] def termInRange (c : LandCategory) (t : Nat) : Bool :=
  decide (termMin c ≤ t) && decide (t ≤ termMax c)

/-- 承包期届满后再延长的最短期限（年）。 -/
@[legal_model] def extensionMin : LandCategory → Nat := termMin

/-- 承包期届满后再延长（或相应延长）的最长期限（年）。 -/
@[legal_model] def extensionMax : LandCategory → Nat := termMax

@[legal_model] def art21p1Binding : LegalModel (LandCategory → Nat → Bool) :=
  ⟨{ source := art21p1Text, methods := [.literal]
     conclusion := "耕地的承包期为三十年；草地的承包期为三十年至五十年；林地的承包期为三十年至七十年。期限经按交叉比较落入区间的为合法期间。"
     scopeNote := "仅判期限数值是否落入区间；三类阶梯（30、30 至 50、30 至 70）属政策性留白（constructiveLeave），不作立法缺陷登记。起算日与届满日由合同约定并经第 22 条第三项核对，不在此判。"
     externalFacts := ["承包地属于耕地、草地还是林地", "约定承包期限的年数"] },
   termInRange⟩

@[legal_model] def art21p2Binding : LegalModel (LandCategory → Nat → Bool) :=
  ⟨{ source := art21p2Text, methods := [.literal, .systematic]
     supporting := [⟨art21p1Text, .relatedProvision, "第二款所称'前款规定'即第一款的期限区间；草地、林地按同一区间相应延长。"⟩]
     conclusion := "耕地承包期届满后再延长三十年；草地、林地承包期届满后依照第一款的期限区间相应延长，即延长区间同样为 30 至 50 年、30 至 70 年。"
     scopeNote := "只判延长后的期限区间；延长次数与届次另依政策与实施规定，不在此判，属政策性留白（constructiveLeave）。"
     externalFacts := ["承包地类别", "拟延长的年限"] },
   termInRange⟩

/-- 三类承包地的最短期限同为三十年。 -/
theorem termMin_common (c : LandCategory) : termMin c = 30 := by
  cases c <;> rfl

/-- 承包期限上限阶梯严格递增：耕地 30 ＜ 草地 50 ＜ 林地 70。 -/
theorem termMax_ladder :
    termMax .farmland < termMax .grassland ∧ termMax .grassland < termMax .forestland := by
  decide

theorem termInRange_iff (c : LandCategory) (t : Nat) :
    termInRange c t = true ↔ termMin c ≤ t ∧ t ≤ termMax c := by
  simp [termInRange, decide_eq_true_eq]

/-- 耕地期限只有 30 年一个取值：区间上下限重合。 -/
theorem farmland_term_iff (t : Nat) :
    termInRange .farmland t = true ↔ t = 30 := by
  rw [termInRange_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.le_antisymm h2 h1
  · rintro rfl
    exact ⟨Nat.le_refl 30, Nat.le_refl 30⟩

/-- 草地期限边界：29 年不足，30 年与 50 年合法，51 年超出。 -/
theorem grassland_bounds :
    termInRange .grassland 29 = false ∧ termInRange .grassland 30 = true ∧
      termInRange .grassland 50 = true ∧ termInRange .grassland 51 = false := by
  decide

/-- 林地期限边界：29 年不足，30 年与 70 年合法，71 年超出。 -/
theorem forestland_bounds :
    termInRange .forestland 29 = false ∧ termInRange .forestland 30 = true ∧
      termInRange .forestland 70 = true ∧ termInRange .forestland 71 = false := by
  decide

/-- 延长区间：耕地 30 至 30 年，草地 30 至 50 年，林地 30 至 70 年。 -/
theorem extension_clauses :
    extensionMin .farmland = 30 ∧ extensionMax .farmland = 30 ∧
      extensionMin .grassland = 30 ∧ extensionMax .grassland = 50 ∧
      extensionMin .forestland = 30 ∧ extensionMax .forestland = 70 := by
  decide

/-! ## 第 22 条 书面承包合同与一般条款 -/

/-- 第二十二条第二款"一般包括"的六项条款。 -/
@[legal_auxiliary "第二十二条第二款六项合同条款的分类标签，仅作文本分类"]
inductive ContractClause where
  | parties
  | landDescription
  | termAndDates
  | landUse
  | rightsAndObligations
  | liability
  deriving DecidableEq, Repr

/-- 第二十二条第二款的六项条款清单，顺序与原文一致。 -/
@[legal_model] def contractClauses : List ContractClause :=
  [.parties, .landDescription, .termAndDates, .landUse, .rightsAndObligations, .liability]

/-- 六项一般条款是否全部具备；缺项不成立，"一般包括"不另作效力判断。 -/
@[legal_model] def clausesSatisfied (present : ContractClause → FactStatus) : FactStatus :=
  FactStatus.all (contractClauses.map present)

/-- 承包合同的形式：书面或者非书面（口头）。 -/
@[legal_auxiliary "第二十二条第一款合同形式的分类标签"]
inductive ContractForm where
  | written
  | oral
  deriving DecidableEq, Repr

/-- 第一款要求书面承包合同；口头形式不满足。 -/
@[legal_model] def writtenFormOk : ContractForm → Bool
  | .written => true
  | .oral => false

@[legal_model] def art22p1Binding : LegalModel (ContractForm → Bool) :=
  ⟨{ source := art22p1Text, methods := [.literal]
     conclusion := "发包方应当与承包方签订书面承包合同；书面形式满足，口头形式不满足。"
     scopeNote := "只判合同形式是否满足第一款；未采用书面形式的其他法律后果不在本判断内。"
     externalFacts := ["承包合同是否采用书面形式"] },
   writtenFormOk⟩

@[legal_model] def art22p2Binding : LegalModel ((ContractClause → FactStatus) → FactStatus) :=
  ⟨{ source := art22p2Text, methods := [.literal]
     conclusion := "承包合同一般包括发包方与承包方名称及负责人、代表姓名住所，承包土地名称坐落面积质量等级，承包期限和起止日期，土地用途，双方权利义务，违约责任六项条款。"
     scopeNote := "'一般包括'表明这六项为示范性内容，本判断只核对六项是否具备，不把缺项直接判为合同无效或有效；缺失后的补充与效力后果由其他规范调整。"
     externalFacts := ["合同是否载明六项条款中的每一项"] },
   clausesSatisfied⟩

theorem clauses_length : contractClauses.length = 6 := rfl

theorem clausesSatisfied_iff (present : ContractClause → FactStatus) :
    clausesSatisfied present = .established ↔
      ∀ c ∈ contractClauses, present c = .established := by
  rw [clausesSatisfied, FactStatus.all_eq_established_iff]
  simp only [List.mem_map]
  constructor
  · intro h c hc
    exact h (present c) ⟨c, hc, rfl⟩
  · intro h x hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact h c hc

/-- 六项条款中有一项被否定时，六项齐备不成立。 -/
theorem clausesSatisfied_missing (present : ContractClause → FactStatus) (c : ContractClause)
    (hc : present c = .negated) (hmem : c ∈ contractClauses) :
    clausesSatisfied present = .negated := by
  have lem : ∀ (xs : List FactStatus),
      FactStatus.negated ∈ xs → FactStatus.all xs = .negated := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h
      rcases List.mem_cons.1 h with rfl | h
      · rfl
      · have ih' := ih h
        simp [FactStatus.all, ih']
        cases x <;> rfl
  exact lem _ (List.mem_map.2 ⟨c, hmem, hc⟩)

/-- 书面形式满足、口头形式不满足第二十二条第一款。 -/
theorem written_required :
    writtenFormOk .written = true ∧ writtenFormOk .oral = false := by
  decide

/-! ## 第 23 条 合同生效与土地承包经营权的取得 -/

/-- 合同自成立之日起生效：生效状态即成立状态（成立生效主义）。 -/
@[legal_model] def contractEffective (formed : FactStatus) : FactStatus := formed

/-- 承包方自承包合同生效时取得土地承包经营权：取得状态即合同成立状态。 -/
@[legal_model] def managementRightAcquired (formed : FactStatus) : FactStatus := formed

/-- 显式引入登记事实的取得判断，用以展示登记不进入取得要件。 -/
@[legal_model] def acquisitionWithRegistration (formed _registered : FactStatus) : FactStatus :=
  managementRightAcquired formed

@[legal_model] def art23Binding : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := art23Text, methods := [.literal]
     conclusion := "承包合同自成立之日起生效；承包方自承包合同生效时取得土地承包经营权。未登记的合同成立并生效时，承包经营权同样取得。"
     scopeNote := "只判合同成立、生效与取得三者的同步关系；合同是否有效成立、土地承包经营权的具体内容与登记对抗另依其他条文，不在此判。登记（第 24 条）不是本条取得要件的组成部分。"
     externalFacts := ["承包合同是否成立"] },
   managementRightAcquired⟩

/-- 合同生效时承包方即取得土地承包经营权。 -/
theorem managementRightAcquired_iff (formed : FactStatus) :
    managementRightAcquired formed = .established ↔ formed = .established := Iff.rfl

/-- 生效与取得同步：取得状态等于生效状态，无须另设生效事件。 -/
theorem acquisition_equals_effectiveness (formed : FactStatus) :
    managementRightAcquired formed = contractEffective formed := rfl

/-- 登记事实不改变取得的成立与否，取得以合同成立为界。 -/
theorem registration_does_not_alter_acquisition (formed registered : FactStatus) :
    acquisitionWithRegistration formed registered = managementRightAcquired formed := rfl

/-! ## 第 24 条 统一登记、证书与费用 -/

/-- 证书是否列入具有土地承包经营权的全部家庭成员。 -/
@[legal_model] def certListsMembers (members listed : List Nat) : Bool :=
  members.all (fun m => decide (m ∈ listed))

/-- 登记机构颁发证书并登记造册，两项同时成立时登记完成。 -/
@[legal_model] def registrationComplete (issued recorded : FactStatus) : FactStatus :=
  issued.and recorded

/-- 费用合法性：除按规定收取证书工本费外不得收取其他费用。 -/
@[legal_model] def feeLawful (_stampFee otherFee : Bool) : Bool := !otherFee

@[legal_model] def art24p1Binding : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art24p1Text, methods := [.literal]
     conclusion := "国家对耕地、林地和草地等实行统一登记；登记机构应当向承包方颁发土地承包经营权证或者林权证等证书，并登记造册，确认土地承包经营权。颁发证书与登记造册同时成立时登记完成。"
     scopeNote := "只判颁证与造册两项行为是否完成，不判登记机构层级、证书载明的具体内容与登记簿效力；确认土地承包经营权本身不设权，与第 23 条取得要件分离。"
     externalFacts := ["登记机构是否已颁发证书", "是否已登记造册"] },
   registrationComplete⟩

@[legal_model] def art24p2Binding : LegalModel ((List Nat → List Nat → Bool)) :=
  ⟨{ source := art24p2Text, methods := [.literal]
     conclusion := "土地承包经营权证或者林权证等证书应当将具有土地承包经营权的全部家庭成员列入；遗漏任一成员时未满足本项要求。"
     scopeNote := "以成员编号列表的包含关系核对；成员身份的确认标准由第六十九条授权，不由本判断认定。"
     externalFacts := ["具有土地承包经营权的全部家庭成员名单", "证书实际列入的成员名单"] },
   certListsMembers⟩

@[legal_model] def art24p3Binding : LegalModel (Bool → Bool → Bool) :=
  ⟨{ source := art24p3Text, methods := [.literal]
     conclusion := "登记机构除按规定收取证书工本费外，不得收取其他费用；收取其他费用的即违法，工本费是否收取不影响这一判断。"
     scopeNote := "只判是否存在工本费以外的其他收费；工本费的收取标准与'按规定'的具体规定另行确定，不在此判。"
     externalFacts := ["是否收取证书工本费", "是否存在工本费以外的收费"] },
   feeLawful⟩

theorem certListsMembers_iff (members listed : List Nat) :
    certListsMembers members listed = true ↔ ∀ m ∈ members, m ∈ listed := by
  simp [certListsMembers, List.all_eq_true, decide_eq_true_eq]

/-- 遗漏任一具有承包经营权的家庭成员时，证书未列入全部成员。 -/
theorem certListsMembers_missing (members listed : List Nat) (m : Nat)
    (hm : m ∈ members) (hnot : m ∉ listed) :
    certListsMembers members listed = false := by
  have h' : certListsMembers members listed ≠ true := fun h =>
    hnot (((certListsMembers_iff members listed).1 h) m hm)
  cases hs : certListsMembers members listed with
  | false => rfl
  | true => exact absurd hs h'

/-- 颁发证书与造册同时成立才成立登记完成。 -/
theorem registrationComplete_iff (issued recorded : FactStatus) :
    registrationComplete issued recorded = .established ↔
      issued = .established ∧ recorded = .established :=
  FactStatus.and_eq_established_iff issued recorded

/-- 费用合法当且仅当不存在工本费以外的收费。 -/
theorem feeLawful_iff (stampFee otherFee : Bool) :
    feeLawful stampFee otherFee = true ↔ otherFee = false := by
  cases otherFee <;> simp [feeLawful]

/-- 无论是否收取工本费，收取其他费用即违法。 -/
theorem other_fee_unlawful (stampFee : Bool) : feeLawful stampFee true = false := rfl

/-- 仅收取工本费且不收取其他费用时，收费合法。 -/
theorem stamp_fee_permitted : feeLawful true false = true := rfl

/-! ## 第 25 条 合同生效后的变动事由 -/

/-- 第二十五条列举的四类法定变动事由。 -/
@[legal_auxiliary "第二十五条承办人、负责人变动与集体经济组织分立、合并四类变动事由，仅作分类"]
inductive VariationGround where
  | undertakerChange
  | responsiblePersonChange
  | division
  | merger
  deriving DecidableEq, Repr

/-- 四类法定变动事由的清单，与原文"承办人或者负责人的变动""分立或者合并"对应。 -/
@[legal_auxiliary "第二十五条四类法定变动事由清单，仅作文本分类"]
def variationGrounds : List VariationGround :=
  [.undertakerChange, .responsiblePersonChange, .division, .merger]

/-- 人员变动类（承办人或者负责人的变动）与组织变动类（分立或者合并）的任一类成立。 -/
@[legal_model] def changeGround (personnelChange orgChange : FactStatus) : FactStatus :=
  personnelChange.or orgChange

/-- 合同生效后，发包方以人员变动或者组织变动为由作出变更或者解除的，落入第二十五条禁止。 -/
@[legal_model] def variationProhibited
    (effective personnelChange orgChange act : FactStatus) : FactStatus :=
  effective.and ((changeGround personnelChange orgChange).and act)

@[legal_model] def art25Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art25Text, methods := [.literal]
     conclusion := "承包合同生效后，发包方不得因承办人或者负责人的变动而变更或者解除合同，也不得因集体经济组织的分立或者合并而变更或者解除合同。生效、变动事由、变更或解除行为同时成立时，落入禁止。"
     scopeNote := "只判因该类事由作出的变更或解除是否落入禁止，不判其民事效力与损害赔偿；分包、转让等依第 27 条以下及其他规范另行判断。生效要件依第 23 条，不在此另判。"
     externalFacts := ["承包合同是否已经生效", "是否存在承办人或者负责人的变动", "是否存在集体经济组织的分立或者合并", "是否存在变更或者解除合同的行为"] },
   variationProhibited⟩

/-- 人员变动类与组织变动类事由任一成立即满足变动事由要件。 -/
theorem changeGround_iff (p o : FactStatus) :
    changeGround p o = .established ↔ p = .established ∨ o = .established := by
  cases p <;> cases o <;> decide

/-- 合同生效、变动事由（人员变动或组织变动任一）与变更或解除行为均成立时，落入禁止。 -/
theorem variationProhibited_iff (e p o a : FactStatus) :
    variationProhibited e p o a = .established ↔
      e = .established ∧ (p = .established ∨ o = .established) ∧ a = .established := by
  simp [variationProhibited, FactStatus.and_eq_established_iff, changeGround_iff]

/-- 仅因承办人变动而变更合同的，构成第二十五条禁止的变动。 -/
theorem personnel_change_prohibited :
    variationProhibited .established .established .negated .established = .established := by
  decide

/-- 仅因集体经济组织分立而变更合同的，同样构成禁止的变动。 -/
theorem division_prohibited :
    variationProhibited .established .negated .established .established = .established := by
  decide

/-- 仅有变动事由而未实施变更或解除的，不构成本条所禁止的行为。 -/
theorem ground_alone_not_variation :
    variationProhibited .established .established .established .negated = .negated := by
  decide

/-- 四类法定变动事由的数目。 -/
@[legal_auxiliary "四类法定变动事由的数目是纯辅助的清单事实，不对应独立规范判断"]
theorem variationGrounds_length : variationGrounds.length = 4 := rfl

/-! ## 第 26 条 国家机关及其工作人员的禁止 -/

/-- 第二十六条的禁止主体是国家机关或者其工作人员（任一身份成立即可），
两类主体均须“利用职权”且实施“干涉承包或者变更、解除合同”的行为。 -/
@[legal_model] def officialInterference
    (stateOrgan staff usingAuthority interference : FactStatus) : FactStatus :=
  (stateOrgan.or staff).and (usingAuthority.and interference)

@[legal_model] def art26Binding : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art26Text, methods := [.literal]
     conclusion := "国家机关及其工作人员不得利用职权干涉农村土地承包或者变更、解除承包合同。只要行为人为国家机关或国家机关工作人员之一，且利用职权实施干涉或者变更、解除承包合同行为，即落入禁止；两类身份不要求同时具备。"
     scopeNote := "只判主体范围、利用职权与行为要件的组合，不判责任形式与赔偿；主体资格采用国家机关或者国家机关工作人员的三值析取，'利用职权'与'干涉承包或者变更、解除合同'分别判断后再合取；'干涉'与'变更、解除承包合同'作为同一禁止项处理，二者各自的事实由外部核定。"
     externalFacts := ["行为主体是否为国家机关", "行为人是否为国家机关工作人员", "是否利用职权", "是否干涉农村土地承包或者变更、解除承包合同"] },
   officialInterference⟩

theorem officialInterference_iff (s st u i : FactStatus) :
    officialInterference s st u i = .established ↔
      (s = .established ∨ st = .established) ∧ u = .established ∧ i = .established := by
  simp [officialInterference, FactStatus.and_eq_established_iff, fs_or_established_iff]

/-- 仅国家机关实施：即使行为人不是国家机关工作人员，只要利用职权干涉，仍落入禁止。 -/
theorem state_organ_alone_prohibited (u i : FactStatus)
    (hu : u = .established) (hi : i = .established) :
    officialInterference .established .negated u i = .established := by
  rw [hu, hi]
  rfl

/-- 仅国家机关工作人员实施：即使其本人并非国家机关，只要利用职权干涉，仍落入禁止。 -/
theorem staff_alone_prohibited (u i : FactStatus)
    (hu : u = .established) (hi : i = .established) :
    officialInterference .negated .established u i = .established := by
  rw [hu, hi]
  rfl

/-- 两类主体身份均被否定时，本条的特别禁止不成立。 -/
theorem no_qualified_subject_no_prohibition (u i : FactStatus) :
    officialInterference .negated .negated u i = .negated := by
  cases u <;> cases i <;> rfl

/-- 两类主体身份均待核时，主体要件待定，禁止是否成立同样待定。 -/
theorem pending_subject_prohibition_pending (u i : FactStatus)
    (hu : u = .established) (hi : i = .established) :
    officialInterference .undetermined .undetermined u i = .undetermined := by
  rw [hu, hi]
  rfl

/-- 一类主体身份被否定、另一类待核而其余要件成立时，禁止是否成立待定。 -/
theorem pending_one_subject_prohibition_pending
    (u i : FactStatus) (hu : u = .established) (hi : i = .established) :
    officialInterference .negated .undetermined u i = .undetermined := by
  rw [hu, hi]
  rfl

/-- 一类主体身份已成立、另一类待核时，主体要件已经成立，禁止成立。 -/
theorem one_subject_established_prohibited
    (u i : FactStatus) (hu : u = .established) (hi : i = .established) :
    officialInterference .established .undetermined u i = .established := by
  rw [hu, hi]
  rfl

/-- 缺少干涉或者变更、解除承包合同的行为时，本条的特别禁止不成立。 -/
theorem no_act_no_prohibition (s st u : FactStatus) :
    officialInterference s st u .negated = .negated := by
  cases s <;> cases st <;> cases u <;> rfl

/-- 利用职权的事实未核定时，禁止是否成立同样待定。 -/
theorem pending_authority_abuse :
    officialInterference .established .established .undetermined .established = .undetermined := by
  decide

/-! ## 法源与模型登记 -/

/-- 本模块全部实质判断的统一登记，把法源、解释与判断闭合于同一模型。 -/
@[legal_model] def moduleJudgments :=
  (twoThirds, proposalApproved, traceFollowsStatute, procedureComplete, termMin, termMax, termInRange,
   extensionMin, extensionMax, contractClauses, clausesSatisfied, writtenFormOk,
   contractEffective, managementRightAcquired, acquisitionWithRegistration,
   certListsMembers, registrationComplete, feeLawful, changeGround,
   variationProhibited, officialInterference)

/-- 完整法律模型：模型值为 `moduleJudgments` 登记的判断元组，法源、解释方法与
外部事实分层登记。α 为整个判断元组类型，不是 Unit。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := art19Text, methods := [.literal, .systematic, .purposive]
      supporting :=
        [⟨art20Text, .relatedProvision, "第二十条规定承包五步程序。"⟩,
         ⟨art21p1Text, .relatedProvision, "第二十一条第一款规定耕地、草地、林地的承包期限区间。"⟩,
         ⟨art21p2Text, .relatedProvision, "第二十一条第二款规定承包期届满后的延长。"⟩,
         ⟨art22p1Text, .relatedProvision, "第二十二条第一款要求书面承包合同。"⟩,
         ⟨art22p2Text, .relatedProvision, "第二十二条第二款规定合同一般包括的六项条款。"⟩,
         ⟨art23Text, .relatedProvision, "第二十三条规定合同成立生效并取得土地承包经营权。"⟩,
         ⟨art24p1Text, .relatedProvision, "第二十四条第一款规定统一登记、颁证与造册确认。"⟩,
         ⟨art24p2Text, .relatedProvision, "第二十四条第二款规定证书列入全部家庭成员。"⟩,
         ⟨art24p3Text, .relatedProvision, "第二十四条第三款规定仅收证书工本费。"⟩,
         ⟨art25Text, .relatedProvision, "第二十五条规定不得因人员变动或组织分立、合并变更、解除合同。"⟩,
         ⟨art26Text, .relatedProvision, "第二十六条规定禁止国家机关及其工作人员利用职权干涉。"⟩]
      conclusion := "本模块核验农村土地承包法第二章第二、三节的可判定条款（第 19 至 26 条）：承包方案经村民会议三分之二以上成员或者三分之二以上村民代表同意；承包按照法定顺序经过五步程序，五步齐备且实际先后与法定顺序一致（倒置不成立）；耕地、草地、林地承包期限分别为 30 年、30 至 50 年、30 至 70 年并于届满后相应延长；承包合同采书面形式并一般包括六项条款；合同自成立生效、承包方于生效时取得土地承包经营权，登记仅作统一登记、颁证与造册确认且不改变取得；合同生效后不得因人员变动或集体经济组织分立、合并而变更或者解除；国家机关及其工作人员不得利用职权干涉承包或者变更、解除承包合同。"
      scopeNote := "覆盖第 19 至 26 条共 8 条，全部建模。第 20 条只判各步完成状态及五步办理记录的实际先后，各步的实体合法性与实际时间顺序由外部证据核定后输入，不认定承包合同效力。第 21 条的期限阶梯与届满延长、第 22 条'一般包括'的示范性条款属政策性留白或制度化表述，不作立法缺陷登记。第 24 条证书工本费标准、第 25 条违法变动的民事效力与损害赔偿不在本模块判断内。"
      assumptions := ["同意人数与应到人数以精确整数输入，分母非正不构成有效会议",
        "第 20 条五步的实际办理先后以按时间排列的步骤记录输入；仅当五步状态均成立且记录恰为法定五步顺序（各一次、无倒置遗漏重复）时程序成立；任一步否定则否，无否定而有待核则待定",
        "合同成立、生效与取得采用成立生效主义，三者由同一成立事实决定",
        "登记事实不进入取得要件，仅作第 24 条的确认事项",
        "第 22 条六项条款以事实状态逐项输入，缺失不直接推导合同效力",
        "第 21 条期限阶梯属政策性留白，不按缺陷登记"]
      externalFacts := ["承包方案同意人数与应到人数",
        "五步程序各步骤是否完成，以及五步实际办理的时间先后记录",
        "承包地类别与约定承包期限",
        "合同是否采用书面形式、六项条款是否载明",
        "承包合同是否成立",
        "登记是否颁证并造册、证书所列家庭成员与收费情况",
        "合同是否生效、是否存在人员变动或组织分立合并及变更解除行为",
        "国家机关及其工作人员是否利用职权干涉承包或者变更、解除合同"] }
    moduleJudgments

end CnLaw.Semantics.RuralLand.ContractProcedure
