import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Generated.Social.TradeUnionLaw
import CnLaw.Semantics.Social.LaborContract.UnionContractExtension

/-!
# CnLaw.Semantics.TradeUnionLawFull — 中华人民共和国工会法全法形式化

来源：`corpus/trade_union_law.md`（人社部公布文本，对照 `lexifina/china-law`: `法律/工会法`）。
2021-12-24 第三次修正，2022-01-01 起施行，全文 7 章 58 条。

## 本模块的定位

`CnLaw/Semantics/Social/TradeUnions/` 下已有五个专题模块，分别处理第十一条（会员人数与建会
形式）、第十八条与第五十二条（工作调动与打击报复）、第四十三条（经费来源）、第四十四条
（支付令与强制执行）、第五十三条（责令恢复工作与二倍赔偿）。那五个模块只导入
`CnLaw.Kernel.Basic`，条号此前仅由文件头注释声明，语料中也未收录工会法本法。

本模块补齐三件事：

1. **全法结构**：把 58 条的章归属写成可计算结构，证明条号 1 至 58 与 7 个章区间一一对应、
   无缺口无重叠；把自动生成的 58 个结构骨架（`CnLaw.Generated.Social.TradeUnionLaw`）接入
   形态证明。
2. **已有模块的条文定位核验**：用骨架的款数与项数把上述五个模块声称的条号钉成可核验事实，
   使"第 43 条第 1 款第（一）（二）项"这类定位不再只靠注释。
3. **未被专题模块覆盖的可计算条款**：第十四条的二百人门槛、第十六条的任期枚举、第十七条的
   三分之一提议、第十八条第二款的过半数罢免、第十九条的劳动合同延长、第四十一条的三个
   工作日，以及第五十一、五十五条的跨条援引。

边界：本模块只处理可计算部分。"经协商""无正当理由""情节严重""随意"之类属于立法留白与
解释空间（`constructiveLeave` / `interpretiveGap`），不伪装成缺陷。是否成立工会、会员名册、
工资总额、任职期间起止等事实均由外部核定。

## 两处基数不可互换（重要，避免误读）

第十一条的门槛基数是**会员人数**（二十五人），第十四条的门槛基数是**职工人数**（二百人）。
两者不是同一口径：

- 会员是职工中自愿加入的部分，职工二百人并不推出会员二十五人。
- 第十四条的原文是"职工二百人以上的企业、事业单位、社会组织的**工会**"，前提是该单位
  已建立工会；未建会时该条不适用，不能反过来推出"有二百名职工就必须设专职工会主席"。

因此"职工二百人、会员二十四人"这一组合同时成立：第十四条的规模条件满足，第十一条的
"应当建立基层工会委员会"义务却未触发。`two_hundred_staff_twenty_four_members` 钉住这一点。

## 第十九条延长起算日的两种口径（待复核，非缺陷）

第十九条对专职与非专职人员给了两种表述：专职"延长期限相当于其任职期间"，非专职
"自动延长至任期期满"。法条只写"自任职之日起"，未写延长期限的起算日；最高人民法院
《关于在民事审判工作中适用〈中华人民共和国工会法〉若干问题的解释》（法释〔2003〕11 号，
法释〔2020〕17 号修正）第二条补充为"自上述人员工会职务任职期限届满之日起计算"，延长的
期限等于其任职期间。本模块并列两种口径——法条字面的口径 A 接续原合同剩余，司法解释的
口径 B 自届满日起算——并在无除外事由且 `c ≤ t + s` 时，以有符号整数差证明两者净增之差
为"任期届满日与原合同到期日之差"（该差可为负）；若 `c > t + s`，口径 B 的 `max` 保底
保留原合同，口径 B 净增为 0，有符号差（B−A）为 `−s`。`Nat` 上只另证前一分支的正部。
按口径 B 给出司法适用算式，把"语料未写起算日"登记为待复核事项（`interpretiveGap`），不
登记为立法缺陷。
-/

namespace CnLaw.Semantics.TradeUnionLawFull

/-! ## 一、全法结构：7 章 58 条 -/

/-- 章的条号区间。`firstArticle` 与 `lastArticle` 均含端点。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure Chapter where
  index : Nat
  firstArticle : Nat
  lastArticle : Nat
  deriving DecidableEq, Repr

/-- 工会法七章的条号区间，逐条对照语料核实。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
def chapters : List Chapter :=
  [ ⟨1, 1, 9⟩,      -- 第一章 总则
    ⟨2, 10, 19⟩,    -- 第二章 工会组织
    ⟨3, 20, 35⟩,    -- 第三章 工会的权利和义务
    ⟨4, 36, 42⟩,    -- 第四章 基层工会组织
    ⟨5, 43, 49⟩,    -- 第五章 工会的经费和财产
    ⟨6, 50, 56⟩,    -- 第六章 法律责任
    ⟨7, 57, 58⟩ ]   -- 第七章 附则

/-- 全文条文数（第五十八条）。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
def articleCount : Nat := 58

/-- 全文章数。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
def chapterCount : Nat := 7

@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem chapter_count_matches : chapters.length = chapterCount := by decide

/-- 七章覆盖的条文数相加恰为 58，不多不少。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem articles_covered :
    (chapters.map (fun c => c.lastArticle - c.firstArticle + 1)).sum = articleCount := by
  decide

/-- 相邻两章首尾相接：上一章末条加一即下一章首条，无缺口无重叠。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
def contiguous : Bool :=
  (chapters.zip (chapters.drop 1)).all (fun pair => pair.1.lastArticle + 1 == pair.2.firstArticle)

@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem chapters_contiguous : contiguous = true := by decide

/-- 条号所属的章，找不到时为 `none`。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
def chapterOf (n : Nat) : Option Nat :=
  (chapters.findSome? fun c => if c.firstArticle ≤ n && n ≤ c.lastArticle then some c.index else none)

/-- 五十八条每一条都落在某一章之内，没有游离条文。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem every_article_has_chapter :
    ((List.range articleCount).map (fun i => (chapterOf (i + 1)).isSome)).all id = true := by
  decide

/-- 首条属第一章，末条属第七章。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem boundary_articles :
    chapterOf 1 = some 1 ∧ chapterOf articleCount = some chapterCount := by decide

/-- 七章章号从 1 到 7 严格递增。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem chapter_indices_increasing :
    (chapters.map (fun c => c.index)) = (List.range chapterCount).map (fun i => i + 1) := by
  decide

/-! ## 二、与自动生成骨架的衔接 -/

open CnLaw.Generated.TradeUnionLaw in
/-- 骨架首条与末条条号。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem skeleton_endpoints : sec_1.articleNo = 1 ∧ sec_58.articleNo = articleCount := by
  constructor <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- 58 条骨架的显式清单：全量遍历以此为准，不用首尾抽查。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
def allSections : List CnLaw.Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13, sec_14, sec_15, sec_16, sec_17, sec_18, sec_19, sec_20, sec_21, sec_22, sec_23, sec_24, sec_25, sec_26, sec_27, sec_28, sec_29, sec_30, sec_31, sec_32, sec_33, sec_34, sec_35, sec_36, sec_37, sec_38, sec_39, sec_40, sec_41, sec_42, sec_43, sec_44, sec_45, sec_46, sec_47, sec_48, sec_49, sec_50, sec_51, sec_52, sec_53, sec_54, sec_55, sec_56, sec_57, sec_58]

/-- 骨架清单共 58 条，与 articleCount 一致。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem all_sections_length : allSections.length = articleCount := by
  decide

/-- 每一条骨架都取自同一语料文件（逐条检查，非仅首尾）。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem all_sections_single_source :
    allSections.all (fun s => s.sourceFile == "corpus/trade_union_law.md") = true := by
  decide

/-- 骨架条号恰为 1 至 58，无重复无缺口。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem all_sections_article_numbers :
    allSections.map (fun s => s.articleNo) =
      (List.range articleCount).map (· + 1) := by
  decide

/-- 每一条骨架的条号都能落到唯一章。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem all_sections_have_chapter :
    allSections.all (fun s => (chapterOf s.articleNo).isSome) = true := by
  decide

/-! ## 三、已有专题模块的条文定位核验

`TradeUnions/` 下五个模块按文件头注释分别处理下列条款。那些模块不导入骨架，条号此前只由
注释声明；本节用骨架的款数与项数把定位钉住。 -/

open CnLaw.Generated.TradeUnionLaw in
/-- `Committee.lean` 处理的第十一条：共五款，且带裁量标记（"可以"）。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem committee_module_article_shape :
    sec_11.articleNo = 11 ∧ sec_11.subs.length = 5 ∧ sec_11.openTexture.length = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- `Transfer.lean` 处理第十八条第一款与第五十二条第一款：两条各两款。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem transfer_module_article_shape :
    sec_18.articleNo = 18 ∧ sec_18.subs.length = 2 ∧
      sec_52.articleNo = 52 ∧ sec_52.subs.length = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- `Funds.lean` 处理第四十三条第一款第（一）（二）项：三款，第一款下五项。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem funds_module_article_shape :
    sec_43.articleNo = 43 ∧ sec_43.subs.length = 3 ∧ sec_43.childPaths.length = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- `PaymentOrder.lean` 处理第四十四条：单款，且带裁量标记（"可以"）。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem payment_order_module_article_shape :
    sec_44.articleNo = 44 ∧ sec_44.subs.length = 1 ∧ sec_44.openTexture.length = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- `Remedies.lean` 处理第五十三条第（一）（二）项：单款，款下两项。 -/
@[legal_auxiliary "仅核对该模块的骨架锚点或情形枚举结构，不承载独立法律判断"]
theorem remedies_module_article_shape :
    sec_53.articleNo = 53 ∧ sec_53.subs.length = 1 ∧ sec_53.childPaths.length = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- 五个专题模块覆盖的条号。 -/
@[legal_auxiliary "专题覆盖范围的登记性索引，不承载独立规范判断"]
def coveredArticles : List Nat := [11, 18, 43, 44, 52, 53]

/-- 专题模块覆盖的六条都落在第二、五、六章。 -/
@[legal_auxiliary "专题覆盖范围的登记性索引，不承载独立规范判断"]
theorem covered_articles_chapters :
    (coveredArticles.map chapterOf).all (fun c => c == some 2 || c == some 5 || c == some 6) = true := by
  decide

/-- 五十八条中尚未被专题模块覆盖的条数。 -/
@[legal_auxiliary "专题覆盖范围的登记性索引，不承载独立规范判断"]
theorem uncovered_article_count : articleCount - coveredArticles.length = 52 := by decide

/-! ## 四、第十四条：二百人门槛与"已建会"前提 -/

/-- 第十四条：职工二百人以上。基数是职工人数，不是会员人数。 -/
@[legal_model]
def fullTimeChairStaffThreshold : Nat := 200

/-- 第十四条原文是"职工二百人以上的企业、事业单位、社会组织的**工会**，可以设专职工会主席"：
    规模条件与已建会前提须同时满足，且"可以"是授权而非义务。 -/
@[legal_model]
def fullTimeChairAllowed (staff : Nat) (unionEstablished : Bool) : Prop :=
  unionEstablished = true ∧ fullTimeChairStaffThreshold ≤ staff

/-- 恰满二百人且已建会时，规模条件成立。 -/
theorem chair_at_200 : fullTimeChairAllowed 200 true := ⟨rfl, by decide⟩

/-- 对任意职工人数与建会状态，第十四条的授权恰由已建会且职工数达到二百人构成。 -/
theorem full_time_chair_allowed_iff (staff : Nat) (established : Bool) :
    fullTimeChairAllowed staff established ↔ established = true ∧ 200 ≤ staff := by
  simp [fullTimeChairAllowed, fullTimeChairStaffThreshold]

/-- 二百零一名职工且已建会时同样达标，说明二百人以上没有上界。 -/
theorem chair_at_201 : fullTimeChairAllowed 201 true := by
  exact (full_time_chair_allowed_iff 201 true).2 ⟨rfl, by decide⟩

/-- 一百九十九人不满足规模条件。 -/
theorem chair_not_at_199 : ¬ fullTimeChairAllowed 199 true := by
  intro h
  exact absurd h.2 (by decide)

/-- 未建会时该条不适用，规模再大也不触发。 -/
theorem chair_requires_union : ¬ fullTimeChairAllowed 500 false := by
  intro h
  simp [fullTimeChairAllowed] at h

/-! ## 五、第十一条与第十四条的基数不可互换

第十一条的结论按会员人数由实际输出函数 `committeeOutput` 给出。`committeeMemberThreshold`
是独立于该输出的法定常数（二十五人）；下面证明的不是任意划分的互斥穷尽，而是实际输出
对**每一个** `n` 的取值恰为：必设当且仅当 `n ≥ 25`，可选当且仅当 `n < 25`。因此把必设
错改为「恰等于二十五人」或把可选错改为「不等于二十五人」都会使全称等价在二十六人处失败。 -/

/-- 第十一条的独立门槛常数：会员二十五人。它与输出函数分开定义，不由输出反推。 -/
@[legal_auxiliary "法条门槛或计量单位的直接取值"]
def committeeMemberThreshold : Nat := 25

/-- 第十一条的实际输出：必设基层工会委员会，或落入不足二十五人时的可选安排。 -/
@[legal_auxiliary "会员人数制度输出的取值类型，本身不作出独立法律判断"]
inductive CommitteeRegime where
  | required
  | optional
  deriving DecidableEq, Repr

/-- 以独立常数 `committeeMemberThreshold` 对任意会员人数计算第 11 条的实际输出。 -/
@[legal_model]
def committeeOutput (members : Nat) : CommitteeRegime :=
  if committeeMemberThreshold ≤ members then .required else .optional

/-- 实际输出为「必设」。 -/
@[legal_model]
def committeeRequired (members : Nat) : Prop := committeeOutput members = .required

/-- 实际输出为「可选」：会员不足二十五人时法条给的是"可以单独建立、可以联合建立、
    也可以选举组织员一人"三种并列选择，不是义务，更不是不得组建。 -/
@[legal_model]
def committeeOptional (members : Nat) : Prop := committeeOutput members = .optional

/-- 对实际输出函数的全称刻画：任意 `n`，输出「必设」当且仅当 `n ≥ 25`。 -/
theorem committee_output_required_iff (members : Nat) :
    committeeOutput members = .required ↔ 25 ≤ members := by
  unfold committeeOutput committeeMemberThreshold
  split <;> simp_all

/-- 对实际输出函数的全称刻画：任意 `n`，输出「可选」当且仅当 `n < 25`。 -/
theorem committee_output_optional_iff (members : Nat) :
    committeeOutput members = .optional ↔ members < 25 := by
  unfold committeeOutput committeeMemberThreshold
  split <;> simp_all

/-- 任意会员人数下，必设当且仅当达到二十五人。 -/
theorem committee_required_iff (members : Nat) :
    committeeRequired members ↔ 25 ≤ members :=
  committee_output_required_iff members

/-- 任意会员人数下，可选恰为不足二十五人。 -/
theorem committee_optional_iff (members : Nat) :
    committeeOptional members ↔ members < 25 :=
  committee_output_optional_iff members

/-- 两个分支互斥且穷尽：由实际输出的全称等价推出，而非另立定义。 -/
theorem committee_regime_exhaustive (members : Nat) :
    committeeRequired members ∨ committeeOptional members := by
  by_cases h : 25 ≤ members
  · exact Or.inl ((committee_required_iff members).2 h)
  · exact Or.inr ((committee_optional_iff members).2 (by omega))

theorem committee_regime_exclusive (members : Nat) :
    ¬ (committeeRequired members ∧ committeeOptional members) := by
  rintro ⟨hr, ho⟩
  have h_ge := (committee_required_iff members).1 hr
  have h_lt := (committee_optional_iff members).1 ho
  omega

/-- 恰二十五人触发建会义务。 -/
theorem committee_required_at_25 : committeeRequired 25 :=
  (committee_required_iff 25).2 (by decide)

/-- 二十六人仍必然触发建会义务：排除「必设等于 25」与「可选不等于 25」的错分。 -/
theorem committee_required_at_26 : committeeRequired 26 :=
  (committee_required_iff 26).2 (by decide)

/-- 二十六人不在可选区间。 -/
theorem committee_not_optional_at_26 : ¬ committeeOptional 26 := by
  rw [committee_optional_iff]
  decide

/-- 二十四人未触发建会义务（可选区间之内）。 -/
theorem committee_not_required_at_24 : ¬ committeeRequired 24 := by
  rw [committee_required_iff]
  decide

/-- 二十四人属于可选区间，仍可单独建立、联合建立或选举组织员。 -/
theorem committee_optional_at_24 : committeeOptional 24 :=
  (committee_optional_iff 24).2 (by decide)

/-- 职工二百人、会员二十四人：第十四条的规模条件满足，第十一条的建会义务未触发，
    但仍在可选区间。两个门槛用不同基数，不能互相替代。 -/
theorem two_hundred_staff_twenty_four_members :
    fullTimeChairAllowed 200 true ∧ committeeOptional 24 :=
  ⟨⟨rfl, by decide⟩, committee_optional_at_24⟩

/-- 职工人数达到二百并不推出会员人数达到二十五：两个基数之间没有蕴含关系。 -/
theorem member_base_is_not_staff_base :
    ∃ staff members : Nat, fullTimeChairStaffThreshold ≤ staff ∧
      committeeOptional members :=
  ⟨200, 24, by decide, committee_optional_at_24⟩

/-! ## 六、第十六条：任期是枚举而非区间 -/

/-- 第十六条：基层工会委员会每届任期三年或者五年。 -/
@[legal_model]
def grassrootsTermYears : List Nat := [3, 5]

/-- 基层任期枚举的逐值判定：任期年数属于法定列举 [3, 5]。 -/
@[legal_model]
def grassrootsTermListed (t : Nat) : Prop := t ∈ grassrootsTermYears

/-- 第十六条：各级地方总工会委员会和产业工会委员会每届任期五年。 -/
@[legal_model]
def higherTermYears : Nat := 5

theorem grassroots_term_three_listed : (3 : Nat) ∈ grassrootsTermYears := by decide

theorem grassroots_term_five_listed : (5 : Nat) ∈ grassrootsTermYears := by decide

/-- 四年不是法定任期。任期是枚举，不是三年至五年的连续区间。 -/
theorem grassroots_term_four_not_listed : (4 : Nat) ∉ grassrootsTermYears := by decide

/-- 基层任期只有两个取值。 -/
theorem grassroots_terms_are_two :
    ∀ t, t ∈ grassrootsTermYears → t = 3 ∨ t = 5 := by
  intro t h
  simp [grassrootsTermYears] at h
  omega

/-- 地方总工会与产业工会的任期是唯一值五年。 -/
theorem higher_term_is_five : higherTermYears = 5 := rfl

/-- 五年的上级任期本身也是基层可选任期之一，两处数值重合不构成冲突。 -/
theorem higher_term_is_a_grassroots_option : higherTermYears ∈ grassrootsTermYears := by decide

/-! ## 七、第十七条：三分之一以上提议 -/

/-- 第十七条：经基层工会委员会或者三分之一以上的工会会员提议，可以临时召开会员大会
    或者会员代表大会。"三分之一以上"含本数，故门槛是向上取整。 -/
@[legal_model]
def proposalThreshold (n : Nat) : Nat := (n + 2) / 3

theorem proposal_at_3 : proposalThreshold 3 = 1 := by decide

theorem proposal_at_4 : proposalThreshold 4 = 2 := by decide

theorem proposal_at_6 : proposalThreshold 6 = 2 := by decide

theorem proposal_at_100 : proposalThreshold 100 = 34 := by decide

/-- 门槛人数确实够三分之一：三倍门槛不低于会员总数。 -/
theorem proposal_threshold_suffices (n : Nat) : n ≤ 3 * proposalThreshold n := by
  unfold proposalThreshold
  have hmod : (n + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hdiv : 3 * ((n + 2) / 3) + (n + 2) % 3 = n + 2 := Nat.div_add_mod (n + 2) 3
  omega

/-- 门槛是最小的：再少一人就不足三分之一。会员总数为零时无提议可言，故须 `1 ≤ n`。 -/
theorem proposal_threshold_tight (n : Nat) (h : 1 ≤ n) :
    3 * (proposalThreshold n - 1) < n := by
  unfold proposalThreshold
  have hmod : (n + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hdiv : 3 * ((n + 2) / 3) + (n + 2) % 3 = n + 2 := Nat.div_add_mod (n + 2) 3
  omega

/-- 会员总数恰为三的倍数时门槛整除，否则向上取整多一人。 -/
theorem proposal_threshold_exact_on_multiples (k : Nat) :
    proposalThreshold (3 * k) = k := by
  unfold proposalThreshold
  omega

/-! ## 八、第十八条第二款：罢免的过半数门槛 -/

/-- 第十八条第二款：非经会员大会全体会员或者会员代表大会全体代表过半数通过，不得罢免。
    "过半数"不含半数本身，故门槛为半数加一。 -/
@[legal_model]
def recallThreshold (n : Nat) : Nat := n / 2 + 1

theorem recall_at_1 : recallThreshold 1 = 1 := by decide

theorem recall_at_2 : recallThreshold 2 = 2 := by decide

theorem recall_at_3 : recallThreshold 3 = 2 := by decide

theorem recall_at_100 : recallThreshold 100 = 51 := by decide

/-- 门槛确为过半：两倍门槛严格大于全体人数。 -/
theorem recall_is_strict_majority (n : Nat) : n < 2 * recallThreshold n := by
  unfold recallThreshold
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  omega

/-- 门槛是最小的：再少一人就不过半。 -/
theorem recall_is_minimal (n : Nat) : 2 * (recallThreshold n - 1) ≤ n := by
  unfold recallThreshold
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  omega

/-- 偶数人数时门槛恰为半数加一，奇数人数时门槛为向上取整的半数。 -/
theorem recall_even_boundary (k : Nat) : recallThreshold (2 * k) = k + 1 := by
  unfold recallThreshold
  omega

/-! ## 九、第十九条：劳动合同期限的自动延长

第 19 条两个分句都以"自任职之日起"为起点，但计量对象不同：专职计的是**延长期限**
（相当于其任职期间），非专职计的是**终止时点**（自动延长至任期期满）。

法条本身未写延长期限的起算日。最高人民法院《关于在民事审判工作中适用〈中华人民共和国
工会法〉若干问题的解释》（法释〔2003〕11 号，法释〔2020〕17 号修正）第二条对专职分支
补充为："应当自上述人员工会职务任职期限届满之日起计算，延长的期限等于其工会职务任职
的期间。"该修正文本自 2021-01-01 起施行（法释〔2020〕17 号重新公布）。

由此专职分支存在两种起算口径，本模块并列呈现并证明其差异：

- 口径 A（法条字面）：延长期限接续任职之日尚未履行的合同期限，终点 `c + s`；
  - 口径 B（司法解释第二条）：自任职期限届满日起算，候选终点为 `t + s`，实际终点由
    `max c (t + s)` 取不缩短原合同的下限。其中"延长不缩短原合同"的 `max` 保底是本模块
    为避免延长反而缩短原合同而作的**模型选择**，并非司法解释第二条的明文；解释第二条只
    写"自任职期限届满之日起计算，延长的期限等于其工会职务任职的期间"。

设 `c` 为任职之日尚未履行的合同月数、`t` 为任期剩余月数、`s` 为实际任职月数，三者同以
任职之日为零点。在无除外事由且 `c ≤ t + s` 时，两者净增之差按有符号整数恰为 `t - c`
（`bases_differ_by_term_gap`）；若 `c > t + s`，口径 B 按 `max` 保底保留原合同，净增为
0，有符号差（B−A）为 `−s`（`judicial_preserves_long_contract`、
`bases_gap_when_floor_applies`）。`Nat` 上只证前一分支的正部等于 `t - c` 的截断值
（`bases_positive_gap_eq_term_gap`）。司法适用取口径 B，口径 A 保留为字面读法，并因语料
未写起算日而登记待复核。 -/

/-- 口径 A（法条字面）：延长后的合同总期限 = 任职之日剩余月数 + 实际任职期间。 -/
@[legal_model]
def fullTimeExtendedTerm (contractLeft served : Nat) : Nat := contractLeft + served

/-- 口径 A 的净增加量恰为实际任职期间，与原合同剩余无关。 -/
theorem full_time_net_increase (c s : Nat) : fullTimeExtendedTerm c s - c = s := by
  unfold fullTimeExtendedTerm
  omega

/-- 口径 B（司法解释第二条，法释〔2020〕17 号修正文本，2021-01-01 施行）：自任职期限
    届满日起算，延长期限等于任职期间。`max` 形式的"不缩短原合同"保底是本模块的
    **模型选择**，不是司法解释第二条明文；原文见 `judicialExtendedTermModel` 的
    supporting 登记。 -/
@[legal_model]
def judicialExtendedTerm (contractLeft termLeft served : Nat) : Nat :=
  if contractLeft ≤ termLeft + served then termLeft + served else contractLeft

/-- 按本模块口径 B 的 `max` 保底模型选择，原合同不会被缩短；该保底不是司法解释第二条
    的明文要求。 -/
theorem judicial_never_shortens (c t s : Nat) : c ≤ judicialExtendedTerm c t s := by
  unfold judicialExtendedTerm
  split <;> omega

/-- 原合同终点不晚于"届满日加任职期间"时，终点就是届满日加任职期间。 -/
theorem judicial_extended_term_eq (c t s : Nat) (h : c ≤ t + s) :
    judicialExtendedTerm c t s = t + s := by
  unfold judicialExtendedTerm
  rw [ite_eq_left h]

/-- 当 `c ≤ t + s` 时，司法解释口径下的净增加量：届满日加任职期间，再减去原合同剩余。 -/
theorem judicial_net_increase (c t s : Nat) (h : c ≤ t + s) :
    judicialExtendedTerm c t s - c = t + s - c := by
  rw [judicial_extended_term_eq c t s h]

/-- 在无除外事由且 `c ≤ t + s` 时，两种口径的净增加量按有符号整数相减，恰为"任期届满日
    与原合同到期日之差"，可为负。若 `c > t + s`，`max` 保底保留原合同，口径 B 净增为 0，
    有符号差（B−A）为 `−s`，见 `bases_gap_when_floor_applies`。例如 `c = 60, t = 36, s = 36`
    时口径 B 净增 12、口径 A 净增 36，差为 −24 = 36 − 60。 -/
theorem bases_differ_by_term_gap (c t s : Nat) (h : c ≤ t + s) :
    ((judicialExtendedTerm c t s - c : Nat) : Int) - ((fullTimeExtendedTerm c s - c : Nat) : Int)
      = (t : Int) - (c : Int) := by
  rw [judicial_net_increase c t s h]
  unfold fullTimeExtendedTerm
  omega

/-- 当 `t + s ≤ c` 时，口径 B 的 `max` 保底保留原合同终点。 -/
theorem judicial_preserves_long_contract (c t s : Nat) (h : t + s ≤ c) :
    judicialExtendedTerm c t s = c := by
  unfold judicialExtendedTerm
  split <;> omega

/-- 当 `t + s < c` 时，口径 B 净增为零；相对口径 A 的有符号差为 `−s`。 -/
theorem bases_gap_when_floor_applies (c t s : Nat) (h : t + s < c) :
    ((judicialExtendedTerm c t s - c : Nat) : Int) -
        ((fullTimeExtendedTerm c s - c : Nat) : Int) = -(s : Int) := by
  have hJ : judicialExtendedTerm c t s = c := by
    unfold judicialExtendedTerm
    simp [Nat.not_le_of_lt h]
  rw [hJ, full_time_net_increase c s]
  omega

/-- 地板分支见证：`(c, t, s) = (100, 36, 36)` 时，口径 B 终点为 100、净增为 0，
    口径 A 净增为 36，故有符号差（B−A）为 −36，而无条件使用 `t − c` 会得到 −64。 -/
theorem bases_gap_floor_witness :
    judicialExtendedTerm 100 36 36 = 100 ∧
      judicialExtendedTerm 100 36 36 - 100 = 0 ∧
        fullTimeExtendedTerm 100 36 - 100 = 36 ∧
          ((judicialExtendedTerm 100 36 36 - 100 : Nat) : Int) -
              ((fullTimeExtendedTerm 100 36 - 100 : Nat) : Int) = -36 ∧
            ((36 : Int) - (100 : Int) = -64) := by
  decide

/-- `Nat` 上的正部刻画：净增差的两个截断值相减等于 `t - c` 的截断值，仅在 `c ≤ t` 时
    才与有符号差额一致（含零）；在 `c > t` 时不得把它读成有符号差。 -/
theorem bases_positive_gap_eq_term_gap (c t s : Nat) (h : c ≤ t + s) :
    (judicialExtendedTerm c t s - c) - (fullTimeExtendedTerm c s - c) = t - c := by
  rw [judicial_net_increase c t s h]
  unfold fullTimeExtendedTerm
  omega

/-- 有符号差为负的见证：原合同余 60、任期余 36、任满 36 时口径 B 净增 12、口径 A
    净增 36，差为 −24；`Nat` 正部把两侧都截为 0，不能替代这一结论。 -/
theorem bases_signed_gap_is_negative_on_long_contract :
    ((judicialExtendedTerm 60 36 36 - 60 : Nat) : Int) -
        ((fullTimeExtendedTerm 60 36 - 60 : Nat) : Int) = -24 := by decide

/-- 反例：原合同余 12 个月、任期 36 个月、任满 36 个月且无除外事由时，
    口径 A 净增 36 个月（总期限 48 个月），口径 B 净增 60 个月（总期限 72 个月）。 -/
theorem bases_diverge_on_same_facts :
    judicialExtendedTerm 12 36 36 - 12 ≠ fullTimeExtendedTerm 12 36 - 12 := by decide

/-- 同一反例下的终止时点也不同：口径 B 延到第 72 个月，口径 A 止于第 48 个月。 -/
theorem ends_differ_on_same_facts :
    judicialExtendedTerm 12 36 36 ≠ fullTimeExtendedTerm 12 36 := by decide

/-- 在 `c ≤ t + s` 的前提下，两种口径的净增加量相等，当且仅当原合同剩余恰等于任期剩余，
    即合同到期日与任职届满日重合。 -/
theorem net_increases_agree_iff (c t s : Nat) (h : c ≤ t + s) :
    judicialExtendedTerm c t s - c = fullTimeExtendedTerm c s - c ↔ c = t := by
  have hJ : judicialExtendedTerm c t s - c = t + s - c := judicial_net_increase c t s h
  have hF : fullTimeExtendedTerm c s - c = s := full_time_net_increase c s
  rw [hJ, hF]
  constructor <;> intro hEq <;> omega

/-- 非专职人员的延长：原合同剩余短于任期时延至任期期满，否则不动。 -/
@[legal_model]
def partTimeExtendedTerm (remainingContractMonths remainingTermMonths : Nat) : Nat :=
  if remainingContractMonths < remainingTermMonths then remainingTermMonths
  else remainingContractMonths

/-- 非专职人员的净增加量：原合同剩余短于任期时为任期剩余减原合同剩余，否则为零。 -/
theorem part_time_net_increase (c t : Nat) :
    partTimeExtendedTerm c t - c = if c < t then t - c else 0 := by
  unfold partTimeExtendedTerm
  split <;> omega

/-- 原合同剩余短于任期时延长至任期期满。 -/
theorem part_time_extends_when_shorter (c t : Nat) (h : c < t) :
    partTimeExtendedTerm c t = t := by
  simp [partTimeExtendedTerm, h]

/-- 原合同剩余不短于任期时保持原期限。 -/
theorem part_time_keeps_when_longer (c t : Nat) (h : ¬ c < t) :
    partTimeExtendedTerm c t = c := by
  simp [partTimeExtendedTerm, h]

/-- 延长只增不减：任何情形下延后期限都不早于原期限。 -/
theorem part_time_never_shortens (c t : Nat) : c ≤ partTimeExtendedTerm c t := by
  unfold partTimeExtendedTerm
  split <;> omega

/-- 同一组事实下，专职（司法解释口径）与非专职的终止时点也不同：72 对 36。 -/
theorem full_time_and_part_time_ends_differ_on_same_facts :
    judicialExtendedTerm 12 36 36 ≠ partTimeExtendedTerm 12 36 := by decide

/-- 第 19 条但书列举的两类除外事由：任职期间个人严重过失、达到法定退休年龄。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
inductive ExtensionExclusion where
  | seriousMisconduct
  | retirementAge
  deriving DecidableEq, Repr

/-- 有除外事由时不适用自动延长：合同期限停在任职之日的剩余月数。 -/
@[legal_model]
def termUnderArticle19 (excluded : Bool) (contractLeft extended : Nat) : Nat :=
  if excluded then contractLeft else extended

theorem exclusion_blocks_extension (c e : Nat) : termUnderArticle19 true c e = c := rfl

theorem no_exclusion_allows_extension (c e : Nat) : termUnderArticle19 false c e = e := rfl

/-- 除外事由存在时，三种口径算出的延长期限都不生效。 -/
theorem exclusion_overrides_both_bases (c t s : Nat) :
    termUnderArticle19 true c (fullTimeExtendedTerm c s) = c ∧
      termUnderArticle19 true c (judicialExtendedTerm c t s) = c ∧
        termUnderArticle19 true c (partTimeExtendedTerm c t) = c :=
  ⟨rfl, rfl, rfl⟩

/-! ### 与既有模块的桥接：口径 A 的权威实现

`CnLaw/Semantics/Social/LaborContract/UnionContractExtension.lean` 早已按第 19 条建模
（`total`：专职 `remaining + service`、非专职 `max remaining term`、例外回落到
`remaining`），其文件头明确把司法解释的期满起算留给映射层。本模块不另立一套算式，
而是证明两处定义在正期限情形下逐点一致：口径 A 的权威实现归上游，本模块只补口径 B
与两口径的差异。 -/

/-- 专职分支：本模块的口径 A 与上游 `UnionContractExtension.total` 一致。 -/
theorem full_time_matches_upstream (c s : Nat) (hc : 0 < c) (hs : 0 < s) :
    fullTimeExtendedTerm c s =
      CnLaw.Semantics.UnionContractExtension.total ⟨c, hc⟩ (.fullTime ⟨s, hs⟩)
        CnLaw.Semantics.UnionContractExtension.clearCase := by
  simp [fullTimeExtendedTerm, CnLaw.Semantics.UnionContractExtension.total,
    CnLaw.Semantics.UnionContractExtension.clearCase]

/-- 非专职分支：本条与上游一致（`max` 与 `if c < t then t else c` 同值）。 -/
theorem part_time_matches_upstream (c t : Nat) (hc : 0 < c) (ht : 0 < t) :
    partTimeExtendedTerm c t =
      CnLaw.Semantics.UnionContractExtension.total ⟨c, hc⟩ (.nonFullTime ⟨t, ht⟩)
        CnLaw.Semantics.UnionContractExtension.clearCase := by
  by_cases h : c < t
  · rw [part_time_extends_when_shorter c t h]
    simp [CnLaw.Semantics.UnionContractExtension.total,
      CnLaw.Semantics.UnionContractExtension.clearCase, Nat.max_eq_right (Nat.le_of_lt h)]
  · have hle : t ≤ c := Nat.not_lt.mp h
    rw [part_time_keeps_when_longer c t h]
    simp [CnLaw.Semantics.UnionContractExtension.total,
      CnLaw.Semantics.UnionContractExtension.clearCase, Nat.max_eq_left hle]

/-! ## 十、第四十一条：非专职委员占用工作时间 -/

/-- 第四十一条第二款：基层工会的非专职委员占用生产或者工作时间参加会议或者从事工会工作，
    每月不超过三个工作日。 -/
@[legal_model]
def committeeLeaveDaysPerMonth : Nat := 3

/-- 每月占用三个工作日以内。 -/
@[legal_model]
def withinCommitteeLeave (days : Nat) : Prop := days ≤ committeeLeaveDaysPerMonth

theorem three_days_within : withinCommitteeLeave 3 := by
  unfold withinCommitteeLeave committeeLeaveDaysPerMonth
  decide

/-- 四个工作日越界。 -/
theorem four_days_beyond : ¬ withinCommitteeLeave 4 := by
  unfold withinCommitteeLeave committeeLeaveDaysPerMonth
  decide

/-- 上限恰为三个工作日。 -/
theorem leave_cap_is_three : committeeLeaveDaysPerMonth = 3 := rfl

/-! ## 十一、跨条援引 -/

/-- 第五十一条援引的实体条款：第三条（参加和组织工会的权利）、第十二条（建立须报批、
    上级工会可派员帮助指导）。 -/
@[legal_model]
def art51Cited : List Nat := [3, 12]

/-- 第五十一条的援引关系判定：援引第三、十二条。 -/
@[legal_model]
def art51Cites (n : Nat) : Prop := n ∈ art51Cited

/-- 第三十八条援引第三十六条、第三十七条，三者同处第四章。 -/
@[legal_model]
def art38Cited : List Nat := [36, 37]

/-- 第三十八条的援引关系判定：援引第三十六、三十七条。 -/
@[legal_model]
def art38Cites (n : Nat) : Prop := n ∈ art38Cited

/-- 第五十五条援引第四十七条（经费和财产不得侵占、挪用、任意调拨）。 -/
@[legal_model]
def art55Cited : List Nat := [47]

/-- 第五十五条的援引关系判定：援引第四十七条。 -/
@[legal_model]
def art55Cites (n : Nat) : Prop := n ∈ art55Cited

/-! ### 援引的真实核验

仅仅断言"第四十七条属于第五章"并不依赖援引关系：删掉援引条号该断言仍成立。
下面把三件事一起核验，并使定理命题实际依赖援引清单：

1. 援引条自身语料节录中出现被援引条号的文字标记；
2. 被援引条号登记在援引清单中（清单与文本标记相互对应）；
3. 被援引条号在生成的条文骨架中存在、确属所登记的章，且 `chapterOf` 的章属一致。 -/

/-- 结构递归的前缀判定，可被内核归约。 -/
@[legal_auxiliary "援引文字标记核验的字符串辅助函数"]
def isPrefixOfChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefixOfChars as bs

/-- 结构递归的子串判定：标记是否出现在援引条语料节录中。 -/
@[legal_auxiliary "援引文字标记核验的字符串辅助函数"]
def containsChars : List Char → List Char → Bool
  | needle, [] => needle.isEmpty
  | needle, c :: cs => isPrefixOfChars needle (c :: cs) || containsChars needle cs

/-- 被援引条款解析：条号在生成的骨架中存在，且章属与登记一致。 -/
@[legal_auxiliary "援引核验函数：条文存在与章属的联合判据"]
def citedArticleResolves (number chapter : Nat) : Bool :=
  allSections.any (fun s => s.articleNo == number) && (chapterOf number == some chapter)

/-- 一条援引关系的核验记录：援引条、被援引条、被援引条所在章、援引条的语料节录
    与应出现在该节录中的被援引条号标记。 -/
@[legal_auxiliary "事实组合或情形枚举的承载类型，本身不作出法律判断"]
structure CitationRecord where
  citing : Nat
  cited : Nat
  citedChapter : Nat
  citingExcerpt : List Char
  marker : List Char
  deriving DecidableEq, Repr

/-- 援引条语料节录（逐字取自 corpus/trade_union_law.md；为核验标记只存含条号的部分）。 -/
@[legal_auxiliary "援引条语料节录的登记数据"]
def art51Excerpt : List Char :=
  ['违', '反', '本', '法', '第', '三', '条', '、', '第', '十', '二', '条', '规', '定']

@[legal_auxiliary "援引条语料节录的登记数据"]
def art38Excerpt : List Char :=
  ['本', '法', '第', '三', '十', '六', '条', '、', '第', '三', '十', '七', '条', '规', '定']

@[legal_auxiliary "援引条语料节录的登记数据"]
def art55Excerpt : List Char :=
  ['违', '反', '本', '法', '第', '四', '十', '七', '条', '规', '定']

/-- 三条援引关系全部登记：第 51 条援引第 3、12 条，第 38 条援引第 36、37 条，
    第 55 条援引第 47 条。 -/
@[legal_auxiliary "援引关系登记表，本身不作出法律判断"]
def citationRecords : List CitationRecord :=
  [ ⟨51, 3, 1, art51Excerpt, ['第', '三', '条']⟩,
    ⟨51, 12, 2, art51Excerpt, ['第', '十', '二', '条']⟩,
    ⟨38, 36, 4, art38Excerpt, ['第', '三', '十', '六', '条']⟩,
    ⟨38, 37, 4, art38Excerpt, ['第', '三', '十', '七', '条']⟩,
    ⟨55, 47, 5, art55Excerpt, ['第', '四', '十', '七', '条']⟩ ]

/-- 一条援引记录核验通过：被援引条存在且章属一致，并且援引条语料节录确实出现
    被援引条号的文字标记。 -/
@[legal_auxiliary "援引核验函数：文本标记与条文存在、章属的联合判据"]
def citationRecordVerified (r : CitationRecord) : Bool :=
  citedArticleResolves r.cited r.citedChapter && containsChars r.marker r.citingExcerpt

/-- 某援引条在登记表中的被援引条号清单。 -/
@[legal_auxiliary "援引核验函数：从登记表取出某援引条的援引清单"]
def recordedCitationsOf (citing : Nat) : List Nat :=
  (citationRecords.filter (fun r => r.citing == citing)).map (fun r => r.cited)

/-- 某援引条的全部登记记录都通过核验。 -/
@[legal_auxiliary "援引核验函数：某援引条全部登记记录通过核验"]
def recordedCitationsVerified (citing : Nat) : Bool :=
  (citationRecords.filter (fun r => r.citing == citing)).all citationRecordVerified

/-- 第五十一条援引第三条、第十二条的核验：援引清单等于 [3, 12]，登记记录的被援引条号
    与之相符并全部通过"文字标记 + 骨架存在 + 章属"核验。删去援引清单中的一项、删去
    登记记录或改动援引条节录，命题都不再成立。 -/
theorem art51_citation_verified :
    art51Cited = [3, 12] ∧ recordedCitationsOf 51 = art51Cited ∧
      recordedCitationsVerified 51 = true := by decide

/-- 第五十五条援引第四十七条的核验：援引清单等于 [47]，登记记录与之相符并通过核验，
    且被援引的第四十七条确属第五章。不再只是"47 在第 5 章"的独立断言。 -/
theorem art55_citation_verified :
    art55Cited = [47] ∧ recordedCitationsOf 55 = art55Cited ∧
      recordedCitationsVerified 55 = true ∧ chapterOf 47 = some 5 := by decide

/-- 第三十八条援引第三十六条、第三十七条的核验：三条同处第四章，且援引清单、登记
    记录与援引条文字标记相符。 -/
theorem art38_citation_verified :
    art38Cited = [36, 37] ∧ recordedCitationsOf 38 = art38Cited ∧
      recordedCitationsVerified 38 = true := by decide

/-- 第十九条的保护与第五十三条的救济分处第二章与第六章：保护与救济不在同一章。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem protection_and_remedy_in_different_chapters :
    chapterOf 19 = some 2 ∧ chapterOf 53 = some 6 := by decide

/-! ## 十二、附则与施行 -/

/-- 第五十八条：本法自公布之日起施行。2021 年修正决定自 2022-01-01 起施行。 -/
@[legal_model]
def effectiveDate : Nat := 20220101

/-- 第五十八条：1950 年 6 月 29 日中央人民政府颁布的《中华人民共和国工会法》同时废止。 -/
@[legal_model]
def repealedPriorLawDate : Nat := 19500629

/-- 被废止的旧法早于现行法施行。 -/
theorem prior_law_predates_current : repealedPriorLawDate < effectiveDate := by decide

/-- 第五十七条把机关工会的实施办法授权给中华全国总工会会同有关国家机关制定，
    本法本身不规定机关工会的具体规则。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem agency_union_rules_delegated : chapterOf 57 = some 7 := by decide

/-! ## 十三、全法自检 -/

@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem last_article_is_58 : articleCount = 58 := by decide

/-- 第四章的七条（第三十六至四十二条）都是基层工会组织规则，与第三章的权利义务分开。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem chapter_four_is_seven_articles :
    (chapters.filter (fun c => c.index = 4)).map
      (fun c => c.lastArticle - c.firstArticle + 1) = [7] := by
  decide

/-- 第六章法律责任七条，与第五章经费财产七条条数相同但内容不同。 -/
@[legal_auxiliary "全法章条结构与骨架索引的登记性事实，不承载独立规范判断"]
theorem chapters_five_and_six_have_equal_size :
    (chapters.filter (fun c => c.index = 5)).map
        (fun c => c.lastArticle - c.firstArticle + 1) =
      (chapters.filter (fun c => c.index = 6)).map
        (fun c => c.lastArticle - c.firstArticle + 1) := by
  decide

/-! ## 法源与逐规则法律模型登记

每条实质规则各自登记为一个 `LegalModel`，主法源与辅助法源分别写明法律、版别、
条、款与原文。第 19 条的司法解释口径以最高人民法院司法解释第二条为主法源，
工会法第 19 条第 1 款为被解释条文的辅助法源；其余规则各按工会法不同条、款登记。
"全法章条结构、骨架清单与专题覆盖索引"是文本结构登记性事实，标为
`@[legal_auxiliary]`，不冒充任何单一条文的法律判断。 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-! ### 第 14 条：专职工会主席的职工人数门槛 -/

@[legal_model] def fullTimeChairStaffThresholdModel : LegalModel Nat :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 14, "1"⟩,
          "职工二百人以上的企业、事业单位、社会组织的工会，可以设专职工会主席。工会专职工作人员的人数由工会与企业、事业单位、社会组织协商确定。"⟩
     methods := [.literal]
     conclusion := "第十四条的职工人数门槛为二百人；基数是职工人数，不是会员人数。"
     scopeNote := "只提取门槛数值；是否已建工会、是否实际设专职工会主席另核。"
     externalFacts := ["职工人数", "该单位是否已建立工会"] }, fullTimeChairStaffThreshold⟩

@[legal_model] def fullTimeChairAllowedModel : LegalModel (Nat → Bool → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 14, "1"⟩,
          "职工二百人以上的企业、事业单位、社会组织的工会，可以设专职工会主席。工会专职工作人员的人数由工会与企业、事业单位、社会组织协商确定。"⟩
     methods := [.literal, .systematic]
     conclusion := "原文主语是'……的工会'，规模条件与已建会前提须同时满足；'可以'是授权而非义务。"
     scopeNote := "只建模规模条件与已建会前提，不把'可以'读成'应当'。"
     externalFacts := ["职工人数", "该单位是否已建立工会"] }, fullTimeChairAllowed⟩

/-! ### 第 11 条第 1 款：二十五人门槛 -/

@[legal_model] def committeeOutputModel : LegalModel (Nat → CommitteeRegime) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 11, "1"⟩,
          "用人单位有会员二十五人以上的，应当建立基层工会委员会；不足二十五人的，可以单独建立基层工会委员会，也可以由两个以上单位的会员联合建立基层工会委员会，也可以选举组织员一人，组织会员开展活动。女职工人数较多的，可以建立工会女职工委员会，在同级工会领导下开展工作；女职工人数较少的，可以在工会委员会中设女职工委员。"⟩
     methods := [.literal]
     conclusion := "以会员人数二十五人为界：二十五人以上应当建立基层工会委员会，不足二十五人时为三种并列可选安排；基数是会员人数。"
     scopeNote := "只建模第一款第一句的必设/可选二分；女职工委员会等其余句子未建模。"
     externalFacts := ["会员人数"] }, committeeOutput⟩

@[legal_model] def committeeRequiredModel : LegalModel (Nat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 11, "1"⟩,
          "用人单位有会员二十五人以上的，应当建立基层工会委员会；不足二十五人的，可以单独建立基层工会委员会，也可以由两个以上单位的会员联合建立基层工会委员会，也可以选举组织员一人，组织会员开展活动。"⟩
     methods := [.literal]
     conclusion := "会员二十五人以上时'应当建立基层工会委员会'为义务。"
     scopeNote := "只提取义务分支。" }, committeeRequired⟩

@[legal_model] def committeeOptionalModel : LegalModel (Nat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 11, "1"⟩,
          "不足二十五人的，可以单独建立基层工会委员会，也可以由两个以上单位的会员联合建立基层工会委员会，也可以选举组织员一人，组织会员开展活动。"⟩
     methods := [.literal]
     conclusion := "会员不足二十五人时是三种并列可选安排，不是义务，也不是不得组建。"
     scopeNote := "只提取可选分支。" }, committeeOptional⟩

/-! ### 第 16 条：任期枚举 -/

@[legal_model] def grassrootsTermListedModel : LegalModel (Nat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 16, "1"⟩,
          "基层工会委员会每届任期三年或者五年。各级地方总工会委员会和产业工会委员会每届任期五年。"⟩
     methods := [.literal]
     conclusion := "基层工会委员会任期是三年或者五年的枚举，不是三年至五年的连续区间。"
     scopeNote := "只建模第十六条第一句的基层任期，不含其他任期安排。" }, grassrootsTermListed⟩

@[legal_model] def higherTermYearsModel : LegalModel Nat :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 16, "1"⟩,
          "基层工会委员会每届任期三年或者五年。各级地方总工会委员会和产业工会委员会每届任期五年。"⟩
     methods := [.literal]
     conclusion := "各级地方总工会委员会和产业工会委员会每届任期五年。"
     scopeNote := "只建模地方总工会与产业工会的任期数值。" }, higherTermYears⟩

/-! ### 第 17 条：三分之一以上提议 -/

@[legal_model] def proposalThresholdModel : LegalModel (Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 17, "1"⟩,
          "基层工会委员会定期召开会员大会或者会员代表大会，讨论决定工会工作的重大问题。经基层工会委员会或者三分之一以上的工会会员提议，可以临时召开会员大会或者会员代表大会。"⟩
     methods := [.literal]
     conclusion := "'三分之一以上'含本数，会员提议门槛为向上取整 n/3；基层工会委员会提议是独立路径。"
     scopeNote := "只对会员提议这一支建模，不把总门槛适用于委员会提议。"
     externalFacts := ["工会会员总数"] }, proposalThreshold⟩

/-! ### 第 18 条第 2 款：罢免的过半数门槛 -/

@[legal_model] def recallThresholdModel : LegalModel (Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 18, "2"⟩,
          "罢免工会主席、副主席必须召开会员大会或者会员代表大会讨论，非经会员大会全体会员或者会员代表大会全体代表过半数通过，不得罢免。"⟩
     methods := [.literal]
     conclusion := "'过半数'不含半数本身，门槛为半数加一（n / 2 + 1）。"
     scopeNote := "只建模表决门槛数值，不涉及罢免程序的其余要件。"
     externalFacts := ["全体会员或全体代表人数"] }, recallThreshold⟩

/-! ### 第 19 条第 1 款：劳动合同期限的自动延长 -/

@[legal_model] def fullTimeExtendedTermModel : LegalModel (Nat → Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 19, "1"⟩,
          "基层工会专职主席、副主席或者委员自任职之日起，其劳动合同期限自动延长，延长期限相当于其任职期间；非专职主席、副主席或者委员自任职之日起，其尚未履行的劳动合同期限短于任期的，劳动合同期限自动延长至任期期满。"⟩
     methods := [.literal]
     conclusion := "口径 A（法条字面）：专职人员延长期限接续任职之日尚未履行的合同期限，终点为原合同剩余加实际任职期间。"
     scopeNote := "法条未写延长期限起算日；口径 A 为字面读法，登记待复核，不冒称司法适用结论。"
     assumptions := ["月为最小计量单位，起算原点为任职之日"]
     externalFacts := ["原合同剩余月数", "实际任职月数"] }, fullTimeExtendedTerm⟩

@[legal_model] def partTimeExtendedTermModel : LegalModel (Nat → Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 19, "1"⟩,
          "非专职主席、副主席或者委员自任职之日起，其尚未履行的劳动合同期限短于任期的，劳动合同期限自动延长至任期期满。"⟩
     methods := [.literal]
     conclusion := "非专职人员：原合同剩余短于任期时延至任期期满，否则维持原期限。"
     scopeNote := "只建模非专职分支；但书除外事由见 termUnderArticle19Model。"
     assumptions := ["月为最小计量单位"] }, partTimeExtendedTerm⟩

@[legal_model] def termUnderArticle19Model : LegalModel (Bool → Nat → Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 19, "1"⟩,
          "但是，任职期间个人严重过失或者达到法定退休年龄的除外。"⟩
     methods := [.literal]
     conclusion := "有但书除外事由时三种延长算法均不生效，合同期限停在任职之日的剩余月数；无除外事由时适用对应延长算法。"
     scopeNote := "除外事由是否成立由外部核定；本函数只表达除外事由对延长算法的阻断。"
     externalFacts := ["是否任职期间个人严重过失", "是否达到法定退休年龄"] }, termUnderArticle19⟩

/-- 口径 B：最高人民法院司法解释第二条（法释〔2003〕11 号，法释〔2020〕17 号修正，
    修正文本自 2021-01-01 施行）。`max` 保底是模型选择，不是该条明文。 -/
@[legal_model] def judicialExtendedTermModel : LegalModel (Nat → Nat → Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "trade_union_law_interp", "2020-12-29", 2, "1"⟩,
          "根据工会法第十八条规定，人民法院审理劳动争议案件，涉及确定基层工会专职主席、副主席或者委员延长的劳动合同期限的，应当自上述人员工会职务任职期限届满之日起计算，延长的期限等于其工会职务任职的期间。"⟩
     methods := [.literal, .systematic]
     conclusion := "司法解释第二条对专职分支补充起算日：自工会职务任职期限届满之日起计算，延长的期限等于任职期间；修正文本自 2021-01-01 施行，条文中'工会法第十八条'是 2001 年文本条号，对应 2021 年修正文本第 19 条。"
     scopeNote := "终点取届满日加任职期间、并以 max 保底不缩短原合同：其中 max 保底是为避免延长反而缩短原合同而作的模型选择，不是司法解释第二条明文；该解释只写'自任职期限届满之日起计算，延长的期限等于其任职期间'。"
     supporting := [⟨⟨⟨.registered "cn_06_006", "2021-12-24", 19, "1"⟩,
          "基层工会专职主席、副主席或者委员自任职之日起，其劳动合同期限自动延长，延长期限相当于其任职期间；非专职主席、副主席或者委员自任职之日起，其尚未履行的劳动合同期限短于任期的，劳动合同期限自动延长至任期期满。"⟩, .relatedProvision,
          "被解释的工会法条文；司法解释第二条引称的'工会法第十八条'为 2001 年文本条号。"⟩]
     assumptions := ["月为最小计量单位，起算原点为任职之日", "max 保底为模型选择而非司法解释明文"]
     externalFacts := ["原合同剩余月数", "任期剩余月数", "实际任职月数"] }, judicialExtendedTerm⟩

/-! ### 第 41 条第 2 款：非专职委员每月占用工作时间上限 -/

@[legal_model] def committeeLeaveDaysPerMonthModel : LegalModel Nat :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 41, "2"⟩,
          "基层工会的非专职委员占用生产或者工作时间参加会议或者从事工会工作，每月不超过三个工作日，其工资照发，其他待遇不受影响。"⟩
     methods := [.literal]
     conclusion := "非专职委员占用生产或者工作时间从事工会工作每月不超过三个工作日。"
     scopeNote := "只提取三日的每月上限；工资照发等其余内容未建模。" }, committeeLeaveDaysPerMonth⟩

@[legal_model] def withinCommitteeLeaveModel : LegalModel (Nat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 41, "2"⟩,
          "基层工会的非专职委员占用生产或者工作时间参加会议或者从事工会工作，每月不超过三个工作日，其工资照发，其他待遇不受影响。"⟩
     methods := [.literal]
     conclusion := "每月占用天数不超过三个工作日为合规。"
     scopeNote := "只建模月度上限的合规判定。"
     externalFacts := ["当月占用生产或者工作时间的实际天数"] }, withinCommitteeLeave⟩

/-! ### 第 51、38、55 条：跨条援引的援引清单 -/

@[legal_model] def art51CitedModel : LegalModel (Nat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 51, "1"⟩,
          "违反本法第三条、第十二条规定，阻挠职工依法参加和组织工会或者阻挠上级工会帮助、指导职工筹建工会的，由劳动行政部门责令其改正；拒不改正的，由劳动行政部门提请县级以上人民政府处理；以暴力、威胁等手段阻挠造成严重后果，构成犯罪的，依法追究刑事责任。"⟩
     methods := [.literal]
     conclusion := "第五十一条援引第三条与第十二条。"
     scopeNote := "只登记援引条号；被援引条文的存在、章属与文字标记由 art51_citation_verified 核验。" }, art51Cites⟩

@[legal_model] def art38CitedModel : LegalModel (Nat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 38, "1"⟩,
          "本法第三十六条、第三十七条规定以外的其他企业、事业单位的工会委员会，依照法律规定组织职工采取与企业、事业单位相适应的形式，参与企业、事业单位民主管理。"⟩
     methods := [.literal]
     conclusion := "第三十八条援引第三十六条、第三十七条。"
     scopeNote := "只登记援引条号；核验见 art38_citation_verified。" }, art38Cites⟩

@[legal_model] def art55CitedModel : LegalModel (Nat → Prop) :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 55, "1"⟩,
          "违反本法第四十七条规定，侵占工会经费和财产拒不返还的，工会可以向人民法院提起诉讼，要求返还，并赔偿损失。"⟩
     methods := [.literal]
     conclusion := "第五十五条援引第四十七条。"
     scopeNote := "只登记援引条号；核验见 art55_citation_verified。" }, art55Cites⟩

/-! ### 第 58 条：施行与被废止旧法 -/

@[legal_model] def effectiveDateModel : LegalModel Nat :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 58, "1"⟩,
          "本法自公布之日起施行。1950年6月29日中央人民政府颁布的《中华人民共和国工会法》同时废止。"⟩
     methods := [.literal]
     conclusion := "第五十八条明定本法自公布之日起施行；2021 年修正决定（主席令第107号）自 2022-01-01 起施行，模型以 20220101 记本修正文本的施行日。"
     scopeNote := "2022-01-01 来自修正决定与语料版本元数据，不是第五十八条的字面日期。" }, effectiveDate⟩

@[legal_model] def repealedPriorLawDateModel : LegalModel Nat :=
  ⟨{ source := ⟨⟨.registered "cn_06_006", "2021-12-24", 58, "1"⟩,
          "本法自公布之日起施行。1950年6月29日中央人民政府颁布的《中华人民共和国工会法》同时废止。"⟩
     methods := [.literal]
     conclusion := "1950 年 6 月 29 日中央人民政府颁布的旧《工会法》自本法施行时同时废止，以 19500629 记颁布日。"
     scopeNote := "数值只记旧法颁布日，不表示废止日。" }, repealedPriorLawDate⟩

end LawModelRegistration

end CnLaw.Semantics.TradeUnionLawFull
