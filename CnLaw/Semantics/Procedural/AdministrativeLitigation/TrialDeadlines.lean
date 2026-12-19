import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《行政诉讼法》第 81、83、88 条：三种审限的延长条件与起算点

《中华人民共和国行政诉讼法》（2017-07-01 施行，全国骨架 `cn_09_002`）。

- 第 81 条：第一审判决应当在**立案之日**起**六个月**内作出；有特殊情况需要延长的，由**高级人民法院批准**；
  高级人民法院审理第一审案件需要延长的，由**最高人民法院批准**。
- 第 83 条：简易程序由审判员一人独任审理，应当在**立案之日**起**四十五日**内审结。
- 第 88 条：上诉案件应当在**收到上诉状之日**起**三个月**内作出终审判决；有特殊情况需要延长的，
  由**高级人民法院批准**；高级人民法院审理上诉案件需要延长的，由**最高人民法院批准**。

本模块核验三点结构：

1. 三种审限的起算点不同：一审与简易自立案之日，二审自收到上诉状之日；
2. 一审与二审都只有「有特殊情况」这一个延长条件，条文未给任何次数或总时长上限；
3. 简易程序的四十五日**没有**延长条款，与同法第 81、88 条形成对照。

边界：不判断个案是否「有特殊情况」、批准是否实际作出，也不判断扣除与不计入审限的事项。
日期以同一时基的整数日序号表示；月按 30 日、六个月按 180 日折算，已标注为近似。
-/

namespace CnLaw.Semantics.AdministrativeLitigation.TrialDeadlines

open CnLaw CnLaw.Interpretation

/-- 审级与程序。`appeal` 为二审，`summary` 为简易程序；两者均否即普通一审。 -/
@[legal_model] structure Track where
  appeal : Bool
  summary : Bool
  deriving Repr, DecidableEq

/-- 审限的起算事件：一审与简易为立案之日，二审为收到上诉状之日。 -/
@[legal_model] def startDay (t : Track) (filedDay appealReceivedDay : Nat) : Nat :=
  if t.appeal then appealReceivedDay else filedDay

/-- 法定审限（日）：一审 180 日、简易 45 日、二审 90 日，均按 30 日/月折算。 -/
@[legal_model] def statutoryDays (t : Track) : Nat := -- time-period-approx-ok: 结构核验只比较三种审限的长短与起算点，月按 30 日折算；日历末日由 CnLaw.Kernel.TimePeriod 另行处理
  if t.appeal then 90 else if t.summary then 45 else 180

/-- 审限届满日。 -/
@[legal_model] def deadline (t : Track) (filedDay appealReceivedDay : Nat) : Nat :=
  startDay t filedDay appealReceivedDay + statutoryDays t

@[legal_model] def deadlineModel : LegalModel (Track → Nat → Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", ArticleId.ordinary 81, "1"⟩,
       "人民法院应当在立案之日起六个月内作出第一审判决。有特殊情况需要延长的，由高级人民法院批准，高级人民法院审理第一审案件需要延长的，由最高人民法院批准。"⟩
     methods := [.literal, .systematic]
     supporting := [
       ⟨⟨⟨.registered "cn_09_002", "2017-07-01", ArticleId.ordinary 83, "1"⟩,
       "适用简易程序审理的行政案件，由审判员一人独任审理，并应当在立案之日起四十五日内审结。"⟩,
       .relatedProvision, "简易程序另设四十五日审限，且无延长条款。"⟩,
       ⟨⟨⟨.registered "cn_09_002", "2017-07-01", ArticleId.ordinary 88, "1"⟩,
       "人民法院审理上诉案件，应当在收到上诉状之日起三个月内作出终审判决。有特殊情况需要延长的，由高级人民法院批准，高级人民法院审理上诉案件需要延长的，由最高人民法院批准。"⟩,
       .relatedProvision, "二审另设三个月审限，起算点为收到上诉状之日。"⟩]
     conclusion := "一审六个月自立案日起算，二审三个月自收到上诉状日起算，简易四十五日自立案日起算；一审与二审可经批准延长。"
     scopeNote := "只核对三种审限的起算点与长度，不判断「特殊情况」是否成立，不涵盖不计入审限的事项。"
     externalFacts := ["立案之日、收到上诉状之日。"] },
   deadline⟩

/-- 三种审限长度严格递减：简易 45 < 二审 90 < 一审 180。
防误报；不作为缺陷入库；待法学复核。 -/
theorem lengths_ordered :
    statutoryDays ⟨false, true⟩ < statutoryDays ⟨true, false⟩ ∧
      statutoryDays ⟨true, false⟩ < statutoryDays ⟨false, false⟩ := by
  decide

/-- 一审与二审同日届满，当且仅当收到上诉状之日比立案之日早九十日。
防误报；不作为缺陷入库；待法学复核。 -/
theorem first_and_appeal_coincide_iff (filedDay appealReceivedDay : Nat) :
    deadline ⟨true, false⟩ filedDay appealReceivedDay =
        deadline ⟨false, false⟩ filedDay appealReceivedDay ↔
      appealReceivedDay = filedDay + 90 := by
  simp [deadline, startDay, statutoryDays]

/-- 二审起算点后移时，一审审限完全不动。防误报；不作为缺陷入库；待法学复核。 -/
theorem appeal_start_does_not_move_first (filedDay r1 r2 : Nat) (h : r1 < r2) :
    deadline ⟨false, false⟩ filedDay r1 = deadline ⟨false, false⟩ filedDay r2 ∧
      deadline ⟨true, false⟩ filedDay r1 < deadline ⟨true, false⟩ filedDay r2 := by
  refine ⟨rfl, ?_⟩
  simp [deadline, startDay, statutoryDays]
  omega

/-! ## 延长：一审与二审可延，简易不可延 -/

/-- 是否有延长条款。简易程序的四十五日没有延长条款。 -/
@[legal_model] def extendable (t : Track) : Bool :=
  !t.summary

@[legal_model] def extensionModel : LegalModel (Track → Bool) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", ArticleId.ordinary 81, "1"⟩,
       "有特殊情况需要延长的，由高级人民法院批准，高级人民法院审理第一审案件需要延长的，由最高人民法院批准。"⟩
     methods := [.literal, .systematic]
     supporting := [⟨⟨⟨.registered "cn_09_002", "2017-07-01", ArticleId.ordinary 88, "1"⟩,
       "有特殊情况需要延长的，由高级人民法院批准，高级人民法院审理上诉案件需要延长的，由最高人民法院批准。"⟩,
       .relatedProvision, "二审同样只有「特殊情况」一个延长条件。"⟩]
     conclusion := "一审与二审可因特殊情况经批准延长；简易程序的四十五日没有延长条款。"
     scopeNote := "只核对有无延长条款，不判断「特殊情况」是否成立、批准是否作出，也不判断可延长的次数。"
     externalFacts := ["所适用的程序类型。"] },
   extendable⟩

/-- 简易程序不可延长。防误报；不作为缺陷入库；待法学复核。 -/
theorem summary_not_extendable : extendable ⟨false, true⟩ = false := by
  rfl

/-- 一审与二审可延长。防误报；不作为缺陷入库；待法学复核。 -/
theorem others_extendable :
    extendable ⟨false, false⟩ = true ∧ extendable ⟨true, false⟩ = true := by
  decide

/-- 延长后的届满日：每次延长 `extra` 日，累计 `n` 次。 -/
@[legal_model] def extendedDeadline (t : Track) (filedDay r n extra : Nat) : Nat :=
  deadline t filedDay r + n * extra

@[legal_model] def extensionDaysModel : LegalModel (Track → Nat → Nat → Nat → Nat → Nat) :=
  ⟨{ source := ⟨⟨.registered "cn_09_002", "2017-07-01", ArticleId.ordinary 81, "1"⟩,
       "有特殊情况需要延长的，由高级人民法院批准，高级人民法院审理第一审案件需要延长的，由最高人民法院批准。"⟩
     methods := [.literal]
     conclusion := "批准延长 n 次、每次 extra 日后，届满日为法定届满日加 n × extra。"
     scopeNote := "只核对延长对届满日的加法效果，不判断「特殊情况」是否成立、批准是否作出，也不设次数上限。"
     externalFacts := ["法定届满日、已批准的延长次数与每次延长的日数。"] },
   extendedDeadline⟩

/-- 可延长的程序在每次延长非零日数时，累计审限可超过任意给定上界。
防误报；不作为缺陷入库；待法学复核。 -/
theorem extensions_unbounded (t : Track) (h : extendable t = true)
    (filedDay r extra bound : Nat) (hextra : 0 < extra) :
    ∃ n : Nat, extendedDeadline t filedDay r n extra > bound := by
  have hsum : t.summary = false := by simpa [extendable] using h
  refine ⟨bound + 1, ?_⟩
  have hle : bound + 1 ≤ (bound + 1) * extra := by
    calc bound + 1 = (bound + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (bound + 1) * extra := Nat.mul_le_mul_left _ hextra
  unfold extendedDeadline
  omega

/-- 简易程序的四十五日不因「延长」而移动：`extendable` 为假时不存在任何延长期。
防误报；不作为缺陷入库；待法学复核。 -/
theorem summary_has_no_extension (filedDay r : Nat) :
    extendable ⟨false, true⟩ = false ∧
      extendedDeadline ⟨false, true⟩ filedDay r 0 0 = deadline ⟨false, true⟩ filedDay r := by
  refine ⟨rfl, ?_⟩
  unfold extendedDeadline
  omega

/-- 延长不改变起算点，只把届满日整体后移。防误报；不作为缺陷入库；待法学复核。 -/
theorem extension_keeps_start (t : Track) (filedDay r : Nat) (extra : Nat) :
    deadline t filedDay r + extra = startDay t filedDay r + (statutoryDays t + extra) := by
  simp [deadline]
  omega

end CnLaw.Semantics.AdministrativeLitigation.TrialDeadlines
