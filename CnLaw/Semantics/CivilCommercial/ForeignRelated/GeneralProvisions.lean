import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# 《涉外民事关系法律适用法》第一章 一般规定（第 1 至 10 条、第 51 条）

版本：2010-10-28 通过，2011-04-01 施行（`corpus/foreign_related_civil_law.md`，法律标识
`cn_03_022`）。本模块覆盖第 2 至 10 条与第 51 条；第 1 条为立法目的，不构造判断。

## 建模口径

- 第 2 条：适用顺序为「其他法律特别规定 → 本法规定 → 最密切联系法」三层选择函数；
  最密切联系由外部认定，函数只表达顺序与兜底。
- 第 3 条：明示选择以「法律允许」和「明示」为双前提，缺一即无选择结果。
- 第 4、5 条：强制性规定与公共秩序保留是开放性接口，触发事实由外部提供，函数只表达
  「一旦触发即优先于当事人选择」的覆盖关系，不臆造识别标准。
- 第 6 条：外国法律区域不同时，适用最密切联系区域法（外部认定），否则适用该国法。
- 第 7 至 9 条：诉讼时效随基础关系准据法；定性适用法院地法；不承认反致。
- 第 10 条：当事人选择外国法时负提供义务；不能查明或该国法无规定的，适用中国法。
- 第 51 条：所列旧法条文与本法不一致的，适用本法；一致时本条自身不选择旧法，
  只保留第 51 条之外已经核定的原适用结果。旧法的时际适用须另核（例如《民法典》
  第 1260 条自 2021-01-01 起废止《民法通则》《继承法》）。

零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅
`{propext, Classical.choice, Quot.sound}`。
-/

namespace CnLaw.Semantics.CivilCommercial.ForeignRelated.GeneralProvisions

open CnLaw
open CnLaw.LawSource
open CnLaw.LegalModel

variable {Law : Type}

/-! ## 法源 -/

@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", 2, "1-2"⟩
  quotation := "涉外民事关系适用的法律，依照本法确定。其他法律对涉外民事关系法律适用另有特别规定的，依照其规定。\n本法和其他法律对涉外民事关系法律适用没有规定的，适用与该涉外民事关系有最密切联系的法律。"

/-! ## 第 2 条：适用顺序 -/

/-- 取第一个已核定的候选法域。 -/
@[legal_auxiliary "候选法域比较工具，本身不作法律判断"]
def firstSome (a b : Option Law) : Option Law :=
  match a with
  | some l => some l
  | none => b

/-- 第 2 条：特别规定优先于本法规则，两者皆无规定时方适用最密切联系法。 -/
@[legal_model] def applicableLaw (special thisLaw closest : Option Law) : Option Law :=
  firstSome special (firstSome thisLaw closest)

theorem applicableLaw_special (s : Law) (t c : Option Law) :
    applicableLaw (some s) t c = some s := rfl

theorem applicableLaw_this (t : Law) (c : Option Law) :
    applicableLaw none (some t) c = some t := rfl

theorem applicableLaw_closest (c : Law) :
    applicableLaw none none (some c) = some c := rfl

theorem applicableLaw_gap_iff (s t c : Option Law) :
    applicableLaw s t c = none ↔ s = none ∧ t = none ∧ c = none := by
  cases s <;> cases t <;> cases c <;> simp [applicableLaw, firstSome]

theorem applicableLaw_some_iff (s t c : Option Law) (l : Law) :
    applicableLaw s t c = some l ↔
      s = some l ∨ (s = none ∧ t = some l) ∨ (s = none ∧ t = none ∧ c = some l) := by
  cases s <;> cases t <;> cases c <;> simp [applicableLaw, firstSome]

/-- 特别规定存在时，即使本法与最密切联系均有候选，仍以特别规定为准。 -/
theorem applicableLaw_special_priority (s : Law) (t c : Option Law) :
    applicableLaw (some s) t c = some s := rfl

/-! ## 第 3 条：当事人明示选择 -/

/-- 第 3 条：法律允许且以明示方式作出的选择，才产生所选择的准据法。 -/
@[legal_model] def expressChoice (permitted express : Bool) (chosen : Option Law) : Option Law :=
  if permitted && express then chosen else none

theorem expressChoice_iff (permitted express : Bool) (chosen : Option Law) (l : Law) :
    expressChoice permitted express chosen = some l ↔
      permitted = true ∧ express = true ∧ chosen = some l := by
  by_cases hp : permitted = true <;> by_cases he : express = true <;>
    simp [expressChoice, hp, he]

theorem expressChoice_no_permission (express : Bool) (chosen : Option Law) :
    expressChoice false express chosen = none := by simp [expressChoice]

theorem expressChoice_not_express (permitted : Bool) (chosen : Option Law) :
    expressChoice permitted false chosen = none := by simp [expressChoice]

/-! ## 第 4、5 条：强制性规定与公共秩序保留（开放接口） -/

/-- 第 4 条：强制性规定的存在由外部认定；成立时直接适用中国法，越过当事人的选择。 -/
@[legal_model] def mandatoryOverride (mandatory : Bool) (chosen cnLaw : Option Law) : Option Law :=
  if mandatory then cnLaw else chosen

/-- 第 5 条：外国法适用将损害中国社会公共利益由外部认定；成立时改适用中国法。 -/
@[legal_model] def publicOrderOverride (harmful : Bool) (foreignLaw cnLaw : Option Law) : Option Law :=
  if harmful then cnLaw else foreignLaw

theorem mandatoryOverride_iff (mandatory : Bool) (chosen cnLaw : Option Law) (l : Law) :
    mandatoryOverride mandatory chosen cnLaw = some l ↔
      (mandatory = true ∧ cnLaw = some l) ∨
        (mandatory = false ∧ chosen = some l) := by
  by_cases h : mandatory = true <;> simp [mandatoryOverride, h]

theorem publicOrderOverride_iff (harmful : Bool) (foreignLaw cnLaw : Option Law) (l : Law) :
    publicOrderOverride harmful foreignLaw cnLaw = some l ↔
      (harmful = true ∧ cnLaw = some l) ∨
        (harmful = false ∧ foreignLaw = some l) := by
  by_cases h : harmful = true <;> simp [publicOrderOverride, h]

/-- 强制性规定触发时，无论当事人选择何法，均直接适用中国法。 -/
theorem mandatory_beats_choice (chosen : Option Law) (cnLaw : Option Law) :
    mandatoryOverride true chosen cnLaw = cnLaw := rfl

/-- 公共秩序保留触发时，即使本应适用外国法，也改适用中国法。 -/
theorem publicOrder_beats_foreign (foreignLaw cnLaw : Option Law) :
    publicOrderOverride true foreignLaw cnLaw = cnLaw := rfl

/-! ## 第 6 条：外国法律不同区域 -/

/-- 第 6 条：外国法律区域不同时，以最密切联系区域法替代该国法。 -/
@[legal_model] def multiRegionLaw (foreignLaw differentRegions : Bool)
    (closestRegion nationalLaw : Option Law) : Option Law :=
  if foreignLaw && differentRegions then closestRegion else nationalLaw

theorem multiRegionLaw_closest (c : Law) (n : Option Law) :
    multiRegionLaw true true (some c) n = some c := rfl

theorem multiRegionLaw_same (diff : Bool) (c n : Option Law) :
    multiRegionLaw false diff c n = n := by simp [multiRegionLaw]

theorem multiRegionLaw_singleRegion (c n : Option Law) :
    multiRegionLaw true false c n = n := by simp [multiRegionLaw]

theorem multiRegionLaw_iff (foreignLaw differentRegions : Bool)
    (c n : Option Law) (l : Law) :
    multiRegionLaw foreignLaw differentRegions c n = some l ↔
      ((foreignLaw && differentRegions) = true ∧ c = some l) ∨
        ((foreignLaw && differentRegions) = false ∧ n = some l) := by
  by_cases h : (foreignLaw && differentRegions) = true <;>
    simp [multiRegionLaw, h]

/-! ## 第 7 至 9 条：时效、定性、反致 -/

/-- 第 7 条：诉讼时效适用相关涉外民事关系应当适用的法律。 -/
@[legal_model] def limitationLaw (underlying : Option Law) : Option Law := underlying

theorem limitationLaw_eq (underlying : Option Law) : limitationLaw underlying = underlying := rfl

/-- 第 8 条：定性适用法院地法律。 -/
@[legal_model] def characterizationLaw (forum : Law) : Law := forum

theorem characterizationLaw_eq (forum : Law) : characterizationLaw forum = forum := rfl

/-- 第 9 条：适用的外国法律不包括该国的法律适用法（不承认反致）。 -/
@[legal_model] def excludeRenvoi (foreignSubstantive : Option Law) : Option Law := foreignSubstantive

theorem excludeRenvoi_eq (foreignSubstantive : Option Law) :
    excludeRenvoi foreignSubstantive = foreignSubstantive := rfl

/-- 外国法实体规则与其冲突法同时存在时，仍只取实体规则。 -/
theorem excludeRenvoi_body (foreignSubstantive _renvoiTarget : Option Law) :
    excludeRenvoi foreignSubstantive = foreignSubstantive := rfl

/-! ## 第 10 条：外国法的查明 -/

/-- 第 10 条：当事人选择外国法时负提供该国法律的义务。 -/
@[legal_model] def partyProvisionDuty (partyChosen : Bool) : Bool := partyChosen

/-- 第 10 条：查明且该国有规定时适用外国法，否则适用中国法。 -/
@[legal_model] def lawAfterAscertainment (ascertained hasProvision : Bool)
    (foreignLaw cnLaw : Option Law) : Option Law :=
  if ascertained && hasProvision then foreignLaw else cnLaw

theorem partyProvisionDuty_iff (partyChosen : Bool) :
    partyProvisionDuty partyChosen = true ↔ partyChosen = true := Iff.rfl

theorem lawAfterAscertainment_useForeign (f cn : Option Law) :
    lawAfterAscertainment true true f cn = f := rfl

theorem lawAfterAscertainment_unascertained (hasProvision : Bool) (f cn : Option Law) :
    lawAfterAscertainment false hasProvision f cn = cn := by simp [lawAfterAscertainment]

theorem lawAfterAscertainment_noProvision (ascertained : Bool) (f cn : Option Law) :
    lawAfterAscertainment ascertained false f cn = cn := by simp [lawAfterAscertainment]

theorem lawAfterAscertainment_iff (ascertained hasProvision : Bool)
    (f cn : Option Law) (l : Law) :
    lawAfterAscertainment ascertained hasProvision f cn = some l ↔
      ((ascertained && hasProvision) = true ∧ f = some l) ∨
        ((ascertained && hasProvision) = false ∧ cn = some l) := by
  by_cases h : (ascertained && hasProvision) = true <;>
    simp [lawAfterAscertainment, h]

/-! ## 第 51 条：与旧法不一致时的适用 -/

/-- 第 51 条的法源原文：所列旧法规定与本法不一致的，适用本法。 -/
@[legal_source] def article51Text : SourceText where
  provision := ⟨.registered "cn_03_022", "2010-10-28", 51, "1"⟩
  quotation := "《中华人民共和国民法通则》第一百四十六条、第一百四十七条，《中华人民共和国继承法》第三十六条，与本法的规定不一致的，适用本法。"

/-- 第 51 条的优先触发本身：所列旧法规定与本法不一致时，产生「适用本法」的覆盖；
一致时本条不触发，`none` 表示本条不产生任何选择。 -/
@[legal_model] def laterLawOverride (inconsistent : Bool) (thisLaw : Option Law) :
    Option (Option Law) :=
  if inconsistent then some thisLaw else none

/-- 第 51 条本身只做覆盖：把它接在外部既定选择 `established` 之后。
`established` 是第 51 条以外（其他适用规则或有权机关）已经核定的原适用结果，
不是本条对旧法的授权；本条不规定一致时必须适用旧法。旧法的时际适用须另核
（例如《民法典》第 1260 条自 2021-01-01 起废止《民法通则》《继承法》），
旧法已不可用时 `established` 为 `none`。 -/
@[legal_model] def laterLawPriority (inconsistent : Bool)
    (thisLaw established : Option Law) : Option Law :=
  (laterLawOverride inconsistent thisLaw).getD established

theorem laterLawOverride_inconsistent (t : Option Law) :
    laterLawOverride true t = some t := rfl

theorem laterLawOverride_consistent (t : Option Law) :
    laterLawOverride false t = none := rfl

/-- 不一致时第 51 条触发，覆盖外部既定选择而适用本法。 -/
theorem laterLawPriority_inconsistent (t e : Option Law) :
    laterLawPriority true t e = t := rfl

/-- 一致时第 51 条不触发，结果恰为外部既定结果 `e`，不是本条新选的旧法。 -/
theorem laterLawPriority_consistent (t e : Option Law) :
    laterLawPriority false t e = e := rfl

theorem laterLawPriority_iff (inconsistent : Bool) (t e : Option Law) (l : Law) :
    laterLawPriority inconsistent t e = some l ↔
      (inconsistent = true ∧ t = some l) ∨ (inconsistent = false ∧ e = some l) := by
  cases inconsistent <;> simp [laterLawPriority, laterLawOverride]

/-- 一致时若外部既定结果就是本法，结果仍是本法：本条不强制返回旧法标签。 -/
theorem laterLawPriority_consistent_external_this (t : Law) :
    laterLawPriority false (some t) (some t) = some t := rfl

/-- 评审反例的复验：`Law := String` 下，一致时外部既定结果不同，输出随之不同；
旧标签只是外部既定结果的一种，不是第 51 条的反向强制。 -/
theorem laterLawPriority_consistent_external_controls :
    laterLawPriority (Law := String) false (some "本法") (some "旧法") = some "旧法" ∧
    laterLawPriority (Law := String) false (some "本法") (some "本法") = some "本法" ∧
    laterLawPriority (Law := String) false (some "本法") none = none := by
  simp [laterLawPriority, laterLawOverride]

/-- 旧法不可用的对照：一致时若外部既定结果为 `none`（旧法已不可用且无其他既定
结果），本条不补选旧法，也不自行补选本法，结果保持 `none`。 -/
theorem laterLawPriority_consistent_old_unavailable (t : Option Law) :
    laterLawPriority false t none = none := rfl

/-- 旧法不可用的对照：不一致时本条仍按第 51 条以本法覆盖。 -/
theorem laterLawPriority_inconsistent_old_unavailable (t : Option Law) :
    laterLawPriority true t none = t := rfl

/-! ## 模块判断统一登记与完整模型 -/

/-- 本模块全部实质判断的统一登记。 -/
@[legal_model] def moduleJudgments {Law : Type} :=
  (@applicableLaw Law, @expressChoice Law, @mandatoryOverride Law, @publicOrderOverride Law,
   @multiRegionLaw Law, @limitationLaw Law, @characterizationLaw Law, @excludeRenvoi Law,
   partyProvisionDuty, @lawAfterAscertainment Law, @laterLawOverride Law,
   @laterLawPriority Law)

/-- 完整法律模型：模型值即 `moduleJudgments` 登记的判断元组，法源、解释方法与外部事实分层登记。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "一般规定：适用顺序三层、明示选择、强制性规定与公共秩序保留的覆盖、区域适用、时效与定性、不承认反致、外国法查明，以及第 51 条只在不一致时以本法覆盖外部既定结果。"
      scopeNote := "只建模第一章与第 51 条的选择结构。强制性规定范围、社会公共利益、最密切联系均由外部认定，本模块只固定其接口与覆盖关系。第 51 条在一致时不作新选择，只保留第 51 条之外已经核定的适用结果。"
      supporting := [⟨article51Text, .relatedProvision, "第 51 条是本模块「旧法规定不一致时适用本法」的直接法源；主法源第 2 条规则的是适用顺序。"⟩]
      assumptions := ["最密切联系、强制性规定、公共利益损害、法律是否允许选择、外国法是否查明均为外部核定的输入。", "第 51 条只表达不一致时的适用优先，不判断旧法条文的具体冲突。一致时本条不选择旧法；输入 established 只是第 51 条之外已经核定的原适用结果，并非本条对旧法的授权。", "旧法的时际适用须另核：例如《民法典》第 1260 条自 2021-01-01 起废止《民法通则》《继承法》，旧法已不可用时 established 为 none。"]
      externalFacts := ["是否另有特别规定", "最密切联系法域", "法律是否允许选择及选择是否明示", "是否存在强制性规定", "外国法适用是否损害社会公共利益", "外国不同区域及其最密切联系区域", "诉讼时效所随的基础准据法", "法院地", "外国法能否查明及该国有无规定", "新法与所列旧法规定是否不一致", "第 51 条之外已经核定的原适用结果（包括旧法是否仍可用）"] }
    (@moduleJudgments String)

end CnLaw.Semantics.CivilCommercial.ForeignRelated.GeneralProvisions
