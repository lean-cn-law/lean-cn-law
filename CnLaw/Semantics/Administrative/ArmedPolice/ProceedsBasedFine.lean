import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《人民武装警察法》第 45 条：以违法所得为唯一基数的罚款与四类行为的错配

《中华人民共和国人民武装警察法》（2020-06-21 施行，全国骨架 `cn_04_053`）第 45 条：

> 非法制造、买卖、持有、使用人民武装警察部队专用标志、警械装备、证件、印章的，
> 由公安机关处十五日以下拘留或者警告，**可以并处违法所得一倍以上五倍以下的罚款**。

本条把四类行为（制造、买卖、持有、使用）放进同一罚则，但罚款的唯一基数是「违法所得」：

1. 制造与买卖通常产生违法所得，罚款区间为 `[所得, 5 × 所得]`；
2. 持有与使用本身不产生收益，违法所得为零，罚款区间坍缩为 `[0, 0]`，罚款分支不产生任何金额；
3. 主罚（十五日以下拘留或者警告）不随违法所得变化，因此对持有、使用型违法，本条实际只剩主罚；
4. 罚款没有绝对上限，随违法所得线性增长。

边界：不判断个案是否确有违法所得、违法所得如何计算，也不判断「可以并处」在执法实践中如何裁量。
金额以元计；`0` 表示经核定没有违法所得，与「违法所得未查明」分开，后者不属于本模块的输入。
-/

namespace CnLaw.Semantics.Administrative.ArmedPolice.ProceedsBasedFine

open CnLaw CnLaw.Interpretation

@[legal_source] def art45 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_053", "2020-06-21", ArticleId.ordinary 45, "1"⟩
  quotation := "非法制造、买卖、持有、使用人民武装警察部队专用标志、警械装备、证件、印章的，由公安机关处十五日以下拘留或者警告，可以并处违法所得一倍以上五倍以下的罚款。"

/-- 第 45 条的罚款区间：下界为违法所得本身（「一倍以上」含本数），上界为五倍。 -/
@[legal_model] def fineRange (proceeds : Nat) : Nat × Nat :=
  (proceeds, 5 * proceeds)

@[legal_model] def art45Model : LegalModel (Nat → Nat × Nat) :=
  ⟨{ source := art45
     methods := [.literal]
     conclusion := "罚款以违法所得为唯一基数，区间为所得的一倍以上五倍以下；主罚为十五日以下拘留或者警告。"
     scopeNote := "只核对罚款区间的算术结构，不判断个案违法所得、不判断「可以并处」的裁量。"
     externalFacts := ["经核定的违法所得数额。"] },
   fineRange⟩

/-- 「一倍以上」含本数，下界即违法所得本身。防误报；不作为缺陷入库；待法学复核。 -/
theorem lower_bound_is_proceeds (proceeds : Nat) : (fineRange proceeds).1 = proceeds := by
  unfold fineRange
  rfl

/-- 上界为违法所得的五倍。防误报；不作为缺陷入库；待法学复核。 -/
theorem upper_is_five_times (proceeds : Nat) : (fineRange proceeds).2 = 5 * proceeds := by
  unfold fineRange
  rfl

/-- 没有违法所得时罚款区间坍缩为零到零。防误报；不作为缺陷入库；待法学复核。 -/
theorem no_proceeds_no_fine : fineRange 0 = (0, 0) := by
  decide

/-- 区间退化为单点，当且仅当违法所得为零；任何有违法所得的情形都是真区间。
防误报；不作为缺陷入库；待法学复核。 -/
theorem degenerate_iff_zero (proceeds : Nat) :
    (fineRange proceeds).1 = (fineRange proceeds).2 ↔ proceeds = 0 := by
  unfold fineRange
  constructor
  · intro h
    omega
  · intro h
    subst h
    rfl

/-- 一元违法所得即对应一元至五元的罚款区间，基数坍缩是断崖而非渐变。
防误报；不作为缺陷入库；待法学复核。 -/
theorem one_yuan_witness : fineRange 1 = (1, 5) := by
  decide

/-- 罚款没有绝对上限：违法所得越大，罚款上限越高，可超过任意给定数额。
防误报；不作为缺陷入库；待法学复核。 -/
theorem no_absolute_ceiling (bound : Nat) : ∃ proceeds, (fineRange proceeds).2 > bound := by
  refine ⟨bound + 1, ?_⟩
  unfold fineRange
  omega

/-- 罚款区间随违法所得单调不减，两端同时上移。
防误报；不作为缺陷入库；待法学复核。 -/
theorem range_monotone (p q : Nat) (h : p ≤ q) :
    (fineRange p).1 ≤ (fineRange q).1 ∧ (fineRange p).2 ≤ (fineRange q).2 := by
  unfold fineRange
  omega

/-! ## 四类行为共用同一基数 -/

/-- 持有与使用型违法不产生收益，罚款基数为零；制造与买卖型通常产生收益。
`producesProceeds` 为外部核定的行为类型，不由本条定义。 -/
@[legal_model] def fineRangeFor (producesProceeds : Bool) (proceeds : Nat) : Nat × Nat :=
  fineRange (if producesProceeds then proceeds else 0)

@[legal_model] def conductModel : LegalModel (Bool → Nat → Nat × Nat) :=
  ⟨{ source := art45
     methods := [.literal, .systematic]
     conclusion := "四类行为共用同一罚款基数；持有、使用型不产生违法所得，罚款区间恒为零到零，只剩拘留或者警告。"
     scopeNote := "只核对基数对行为类型的依赖，不判断某类行为在个案中是否确有收益。"
     externalFacts := ["行为类型是否产生违法所得、经核定的违法所得数额。"] },
   fineRangeFor⟩

/-- 持有、使用型违法的罚款分支恒不产生金额，无论违法所得输入为何。
防误报；不作为缺陷入库；待法学复核。 -/
theorem non_producing_conduct_never_fined (proceeds : Nat) :
    fineRangeFor false proceeds = (0, 0) := by
  unfold fineRangeFor fineRange
  simp

/-- 制造、买卖型违法的罚款区间与基数一致。防误报；不作为缺陷入库；待法学复核。 -/
theorem producing_conduct_fined (proceeds : Nat) :
    fineRangeFor true proceeds = (proceeds, 5 * proceeds) := by
  unfold fineRangeFor fineRange
  simp

/-- 同一罚则下，两类行为的罚款后果相差一个量级：持有型恒为零，买卖型随所得增长。
防误报；不作为缺陷入库；待法学复核。 -/
theorem conduct_split (proceeds : Nat) (h : 0 < proceeds) :
    (fineRangeFor false proceeds).2 = 0 ∧ 0 < (fineRangeFor true proceeds).2 := by
  rw [non_producing_conduct_never_fined, producing_conduct_fined]
  exact ⟨rfl, by omega⟩

end CnLaw.Semantics.Administrative.ArmedPolice.ProceedsBasedFine
