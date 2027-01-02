import CnLaw.Kernel.Basic
import CnLaw.Kernel.LegalModel.Attributes

/-!
# CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore — 海商法共享内核

来源：`corpus/maritime_law.md`（全国人大 2025-10-28 修订文本，2026-05-01 施行），
共十六章。本模块不是业务模块，而是 15 个海商法业务模块共用的工具层，只放四类被
多章反复引用的结构。

## 四类共享结构

**一、计算单位与换算（第三百零六条）**。海商法有 21 处以「计算单位」计额（第五十七、
五十八、一百一十五、二百一十九、二百二十、二百三十三、二百三十八等条）。第三百零六条
把计算单位定义为国际货币基金组织规定的特别提款权，并把人民币数额的换算基准锁定在
「法院判决之日、仲裁机构裁决之日或者当事人协议之日」三选一，汇率取该日国际货币基金
组织发布的特别提款权对人民币汇率。故本内核把「汇率」建成外部事实（`SdrRate`），把
「换算」建成固定汇率的整数乘法（`sdrToRmbFen`），并证明换算对计算单位数单调、可加、
与按比例分配可交换。

**二、期间代数（第二十五、二十八、三十一、八十八、八十九、九十五、一百三十三、
一百四十、一百四十二、一百六十一、二百四十八、二百八十一、二百八十四至二百九十四
条）**。法条一律写「满一年」「满六十日」「满七十二小时」。「满」的判据是届满日已到，
不是届满日已过：起算日加期间当日即满足。第二十八条第二款另有一句硬约束——优先权的
一年期限不得中止或者中断——本内核用「中止必然后移届满日」把它证成可检验的不相容，
而不是留作注释。

**三、比例分配（第十九条第三项、第二十三条第二款、第一百九十二条、第二百零八条、
第二百三十六条、第二百五十一条、第二百六十六条、第二百八十二条）**。同一顺位或同一
分摊关系内的多个请求按各自权重比例受偿。本内核不做法，把比例保存为「分子（池 × 权重）／
分母（权重和）」的精确整数对，并证明分子之和恒等于「池 × 权重和」——即不多分也不少分
的守恒式。

**四、顺位抽象（第十九、二十一、二十三、三十、二百二十一、二百三十六条）**。受偿
顺位的共同结构是：秩小者先受偿。本内核只提供秩与「先于」关系及其全序性质，具体哪类
请求取哪个秩由业务模块决定，内核不预设。

## 标注口径

`@[legal_model]` 用在直接编码法条规则的四个函数上：`sdrToRmbFen`（第三百零六条的换算）、
`periodElapsed`（「满」的判据）、`proRataNumerator`（比例受偿的分子）、`outranks`（「先于
受偿」）。它们是实质的：改变其中任一定义，法条结论就会变。
`@[legal_auxiliary]` 用在承载外部事实或编号的结构上：`SdrRate`（汇率是外部事实）、
`Weighted`（权项编号与权重）、`Rank`（秩的载体）、`ConversionDate`（三个基准日的枚举）；
以及分配守恒的算术引理。这些结构本身不作出法律判断。
-/

namespace CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore

/-! ## 一、计算单位与人民币换算（第三百零六条） -/

/-- 换算基准日：法院判决之日、仲裁机构裁决之日、当事人协议之日。

第三百零六条以「或者」连接三个基准日，三者择一，不设第四种；条文明文排除以起诉日、
事故发生日或判决生效日换算。 -/
@[legal_auxiliary "换算基准日的枚举，本身不作出法律判断"]
inductive ConversionDate where
  /-- 法院判决之日。 -/
  | judgmentDay
  /-- 仲裁机构裁决之日。 -/
  | awardDay
  /-- 当事人协议之日。 -/
  | agreementDay
  deriving DecidableEq, Repr

/-- 一单位特别提款权折合的人民币数额，单位「分」。

汇率由国际货币基金组织发布，本条不规定汇率水平，故它是外部事实而非法律判断；
本结构只承载该数值。 -/
@[legal_auxiliary "SDR 对人民币汇率的承载结构，汇率水平属外部事实，本结构不作出法律判断"]
structure SdrRate where
  /-- 每单位特别提款权折合的人民币分。 -/
  rmbFenPerSdr : Nat
  deriving DecidableEq, Repr

/-- 第三百零六条第一句：本法的计算单位是国际货币基金组织规定的特别提款权，
不是任何一种国内货币。 -/
@[legal_model]
def calcUnitIsSdr : Bool := true

/-- 第三百零六条第一句的直接展开：计算单位即特别提款权。 -/
theorem calc_unit_is_sdr : calcUnitIsSdr = true := rfl

/-- 第三百零六条第二句的换算：人民币数额 = 每单位 SDR 的人民币分 × SDR 数。

乘法而非除法，故「分」上不产生舍入；按同一汇率换算多笔计算单位时，合计与逐笔同值。 -/
@[legal_model]
def sdrToRmbFen (rate : SdrRate) (sdr : Nat) : Nat := rate.rmbFenPerSdr * sdr

/-- 零计算单位换零人民币：无请求即无金额，限额为零时不产生任何赔偿基数。 -/
theorem sdr_zero (rate : SdrRate) : sdrToRmbFen rate 0 = 0 := by
  simp [sdrToRmbFen]

/-- 换算对计算单位数单调不减：计算单位更多者折合的人民币更多或相等。 -/
theorem sdr_monotone (rate : SdrRate) {a b : Nat} (h : a ≤ b) :
    sdrToRmbFen rate a ≤ sdrToRmbFen rate b := by
  unfold sdrToRmbFen
  exact Nat.mul_le_mul_left _ h

/-- 汇率为正时换算严格单调：多一单位特别提款权必然多换。 -/
theorem sdr_strict_monotone (rate : SdrRate) (hpos : 0 < rate.rmbFenPerSdr) {a b : Nat}
    (h : a < b) : sdrToRmbFen rate a < sdrToRmbFen rate b := by
  unfold sdrToRmbFen
  exact Nat.mul_lt_mul_of_pos_left h hpos

/-- 两笔计算单位合计的换算等于分别换算之和：分项计额相加不因换算而失真。 -/
theorem sdr_add (rate : SdrRate) (a b : Nat) :
    sdrToRmbFen rate (a + b) = sdrToRmbFen rate a + sdrToRmbFen rate b := by
  unfold sdrToRmbFen
  exact Nat.mul_add _ _ _

/-- 换算与按比例分配可交换：先按计算单位算比例、再换算，与先换算、再按人民币算比例
结果相同。这是限额与分摊两个步骤可以任意先后进行的根据。 -/
theorem sdr_mul_comm (rate : SdrRate) (pool weight : Nat) :
    sdrToRmbFen rate (pool * weight) = pool * sdrToRmbFen rate weight := by
  unfold sdrToRmbFen
  rw [← Nat.mul_assoc, Nat.mul_comm rate.rmbFenPerSdr pool, Nat.mul_assoc]

/-- 第三百零六条第二句的换算入口：按指定基准日的汇率换算。 -/
@[legal_model]
def convertAt (rates : ConversionDate → SdrRate) (d : ConversionDate) (sdr : Nat) : Nat :=
  sdrToRmbFen (rates d) sdr

/-- 换算结果依赖基准日的选择：两个基准日的汇率不同时，同额计算单位得出不同人民币数。

这说明第三百零六条为何必须把基准日写死——若允许任选日期，同一条请求可以换出不同金额。 -/
theorem conversion_depends_on_base_day (rates : ConversionDate → SdrRate)
    (h : (rates .judgmentDay).rmbFenPerSdr ≠ (rates .awardDay).rmbFenPerSdr) :
    convertAt rates .judgmentDay 1 ≠ convertAt rates .awardDay 1 := by
  unfold convertAt sdrToRmbFen
  simp only [Nat.mul_one]
  exact h

/-! ## 二、期间代数

海商法的期间一律以「满」为届满判据：「自产生之日起满一年」「留置船舶满六十日」
「满七十二小时」。本节的判据取「届满日已到」而不是「届满日已过」，故届满日本身
即已满；这是第二十八条第一款第一项与第三十一条共同的口径。
-/

/-- 期间的计量单位：日与小时两种口径。

法条用「日」（六十日、一年）与「小时」（七十二小时）分别表述，两者在日历上并不
等价，故本内核按单位分开判据，不把小时折成日。 -/
@[legal_auxiliary "期间计量单位的枚举，本身不作出法律判断"]
inductive PeriodUnit where
  /-- 以日计。 -/
  | days
  /-- 以小时计。 -/
  | hours
  deriving DecidableEq, Repr

/-- 以日计的「满」：起算日加期间不迟于该日。

起算日为第一日（法条写「自……之日起」），届满日当日已满；早于届满日一日即未满。 -/
@[legal_model]
def periodElapsed (start duration day : Nat) : Bool := decide (start + duration ≤ day)

/-- 「满」的判据展开：已满当且仅当起算日加期间不迟于该日。 -/
theorem period_elapsed_iff (start duration day : Nat) :
    periodElapsed start duration day = true ↔ start + duration ≤ day := by
  simp [periodElapsed]

/-- 届满日当日即已满：不多算一日。 -/
theorem period_boundary (start duration : Nat) :
    periodElapsed start duration (start + duration) = true := by
  simp [periodElapsed]

/-- 届满日之前一日未满：不少算一日。 -/
theorem period_not_elapsed_before (start duration day : Nat) (h : day < start + duration) :
    periodElapsed start duration day = false := by
  unfold periodElapsed
  exact decide_eq_false (Nat.not_le.mpr h)

/-- 期间更短者在同一日更早满足：短期间先届满。 -/
theorem period_monotone_duration (start day d₁ d₂ : Nat) (h : d₁ ≤ d₂)
    (held : periodElapsed start d₂ day = true) : periodElapsed start d₁ day = true := by
  rw [period_elapsed_iff] at held ⊢
  omega

/-- 已满之后仍然满：期间一旦届满不因日期推后而回转。 -/
theorem period_monotone_day (start duration day₁ day₂ : Nat) (h : day₁ ≤ day₂)
    (held : periodElapsed start duration day₁ = true) :
    periodElapsed start duration day₂ = true := by
  rw [period_elapsed_iff] at held ⊢
  omega

/-- 以小时计的「满」：供「七十二小时」等以小时计的法定期限使用。 -/
@[legal_model]
def hoursElapsed (start limitHours hour : Nat) : Bool := decide (start + limitHours ≤ hour)

/-- 小时制届满的边界：届满小时即已满。 -/
theorem hours_boundary (start limitHours : Nat) :
    hoursElapsed start limitHours (start + limitHours) = true := by
  simp [hoursElapsed]

/-- 届满小时之前未满。 -/
theorem hours_not_elapsed_before (start limitHours hour : Nat)
    (h : hour < start + limitHours) : hoursElapsed start limitHours hour = false := by
  unfold hoursElapsed
  exact decide_eq_false (Nat.not_le.mpr h)

/-- 若允许中止，届满日会后移：中止若干日则届满日推后同样日数。

第二十八条第二款对优先权的一年期限明令「不得中止或者中断」，故本函数只用于把
「允许中止」这一对照口径显性化，不用于该一年期限本身。 -/
@[legal_model]
def suspendedExpiry (start duration suspension : Nat) : Nat := start + duration + suspension

/-- 中止后的届满日不早于法定届满日。 -/
theorem suspended_expiry_not_before (start duration suspension : Nat) :
    start + duration ≤ suspendedExpiry start duration suspension := by
  unfold suspendedExpiry
  exact Nat.le_add_right _ _

/-- 中止量大于零时届满日后移：任何有实效的中止都改变届满日。 -/
theorem suspension_moves_expiry (start duration suspension : Nat) (h : 0 < suspension) :
    suspendedExpiry start duration suspension ≠ start + duration := by
  unfold suspendedExpiry
  omega

/-- 第二十八条第二款「不得中止或者中断」的可检验后果：

中止在后移口径下必然产生不同于法定届满日的届满日，故「一年期限不得中止」与
「允许中止并以中止后日期为届满日」不能同时成立。这是把该款从注释变为命题的方式。 -/
theorem bar_on_suspension_is_effective (start duration suspension : Nat) (h : 0 < suspension) :
    suspendedExpiry start duration suspension ≠ start + duration ∧
      start + duration ≤ suspendedExpiry start duration suspension :=
  ⟨suspension_moves_expiry start duration suspension h,
   suspended_expiry_not_before start duration suspension⟩

/-! ## 三、比例分配

同一顺位内的多个请求按各自权重比例受偿（第十九条第三项的未登记抵押权、第二十三条
第二款第一至三项与第五项、第一百九十二条的救助报酬分摊、第二百零八条的共同海损
分摊、第二百三十六条的油污赔偿分配都用这一结构）。本节的表示法把比例保存为
「分子（池 × 权重）／分母（权重和）」，不做除法，故在「分」上不产生舍入。
-/

/-- 一个参与比例分配的权项：编号与权重。

权重在不同条文里是不同量（未登记抵押权的担保债权额、救助中的获救价值、共同海损
中的分摊价值），内核不限定其法律含义，只要求它是可加的整数。 -/
@[legal_auxiliary "比例分配权项的承载结构，本身不作出法律判断"]
structure Weighted where
  /-- 权项编号。 -/
  id : Nat
  /-- 权重（债权额、获救价值、分摊价值等，单位由适用条文决定）。 -/
  weight : Nat
  deriving DecidableEq, Repr

/-- 权重和，即比例分配的分母。 -/
@[legal_model]
def totalWeight (xs : List Weighted) : Nat := (xs.map Weighted.weight).sum

/-- 比例分配的分子表：每个权项的分子是「池 × 权重」，分母同为权重和。

保存为整数对而不做除法，是为了让「不足受偿时按比例受偿」在分配阶段保持精确；
真正结算时由适用者用同一分母一次换算。 -/
@[legal_model]
def proRataNumerator (pool : Nat) (xs : List Weighted) : List (Nat × Nat) :=
  xs.map fun x => (x.id, pool * x.weight)

/-- 权重和的递推展开，供分母正性与守恒式使用。 -/
theorem totalWeight_cons (x : Weighted) (xs : List Weighted) :
    totalWeight (x :: xs) = x.weight + totalWeight xs := rfl

/-- 分配守恒的算术引理：常数乘各项权重后的和，等于常数乘权重和。 -/
@[legal_auxiliary "分配守恒的算术引理：常数乘各项权重后的和等于常数乘权重和"]
theorem mul_sum_weight (xs : List Weighted) (k : Nat) :
    (xs.map fun x => k * x.weight).sum = k * (xs.map Weighted.weight).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

/-- **比例分配的核心结论（守恒式）**：各权项的分子之和恒等于「池 × 权重和」。

按同一分母结算后，各权项所得之和恰为池，不多分也不少分；这与「不足受偿时按比例
受偿」是同一条规则的两个方向。 -/
theorem numerator_conserve (pool : Nat) (xs : List Weighted) :
    ((proRataNumerator pool xs).map Prod.snd).sum = pool * totalWeight xs := by
  unfold proRataNumerator totalWeight
  rw [List.map_map]
  exact mul_sum_weight xs pool

/-- 池为零时比例分配全为零：价款已用尽时同一顺位内的请求均无所得。 -/
theorem empty_pool_no_allocation (xs : List Weighted) :
    (proRataNumerator 0 xs).map Prod.snd = xs.map fun _ => 0 := by
  unfold proRataNumerator
  simp

/-- 空权项表不产生分子：无请求即无分配。 -/
theorem empty_list_no_numerator (pool : Nat) : proRataNumerator pool [] = [] := rfl

/-- 单一权项时分子即「池 × 权重」：权重和恰为该权重，比例退化为全额。 -/
theorem single_item_numerator (pool : Nat) (x : Weighted) :
    proRataNumerator pool [x] = [(x.id, pool * x.weight)] := rfl

/-- 池加倍则全部分子加倍：分配对价款是线性的，不因价款规模改变比例。 -/
theorem numerator_double (pool : Nat) (xs : List Weighted) :
    ((proRataNumerator (pool + pool) xs).map Prod.snd).sum =
      ((proRataNumerator pool xs).map Prod.snd).sum +
        ((proRataNumerator pool xs).map Prod.snd).sum := by
  rw [numerator_conserve (pool + pool) xs, numerator_conserve pool xs, Nat.add_mul]

/-! ## 四、顺位抽象

海商法有三处成体系的受偿顺序：第十九条的抵押权顺位、第二十三条的优先权顺位、
第三十条第三款的三类担保物权位次。三处规则各不相同，但共同的形式是「秩小者先
受偿」。本节只提供秩与「先于」关系及其全序性质；每类请求取哪个秩由业务模块给出，
内核不预设任何具体数值。
-/

/-- 秩的载体：秩小者先受偿。 -/
@[legal_auxiliary "受偿顺位秩的承载结构，本身不作出法律判断"]
structure Rank where
  /-- 秩，数值小者先受偿。 -/
  value : Nat
  deriving DecidableEq, Repr

/-- 「先于受偿」：秩小者先。

法条用「先于……受偿」「按照……顺序受偿」，其形式判据就是秩的比较。 -/
@[legal_model]
def outranks (a b : Rank) : Bool := decide (a.value < b.value)

/-- 没有请求先于自己：同一请求不会与自己争位次。 -/
theorem outranks_irrefl (a : Rank) : outranks a a = false := by
  unfold outranks
  simp

/-- 「先于」是反对称的：a 先于 b 时 b 不可能先于 a。 -/
theorem outranks_asymm (a b : Rank) (h : outranks a b = true) : outranks b a = false := by
  unfold outranks at h ⊢
  rw [decide_eq_true_iff] at h
  exact decide_eq_false (Nat.lt_asymm h)

/-- 「先于」是传递的：受偿位次可以逐级传递而不产生循环。 -/
theorem outranks_trans (a b c : Rank) (hab : outranks a b = true) (hbc : outranks b c = true) :
    outranks a c = true := by
  unfold outranks at hab hbc ⊢
  rw [decide_eq_true_iff] at hab hbc ⊢
  exact Nat.lt_trans hab hbc

/-- **任意两秩可比**：或者 a 先于 b，或者两者同秩，或者 b 先于 a。

三支穷尽，故「先于」在秩上是全序而非偏序——任何两个请求的位次都有答案，
不存在「既非先于、也非后于、也非同一顺位」的第四种情形。 -/
theorem outranks_total (a b : Rank) :
    outranks a b = true ∨ a.value = b.value ∨ outranks b a = true := by
  unfold outranks
  rcases Nat.lt_trichotomy a.value b.value with h | h | h
  · exact Or.inl (decide_eq_true h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (decide_eq_true h))

/-- 不同秩者恰有一支成立：全序的严格性（同秩才并列，不同秩必分先后）。 -/
theorem outranks_strict_total (a b : Rank) (h : a.value ≠ b.value) :
    (outranks a b = true ∧ outranks b a = false) ∨
      (outranks b a = true ∧ outranks a b = false) := by
  rcases Nat.lt_or_gt_of_ne h with hlt | hgt
  · exact Or.inl ⟨decide_eq_true hlt, decide_eq_false (Nat.lt_asymm hlt)⟩
  · exact Or.inr ⟨decide_eq_true hgt, decide_eq_false (Nat.lt_asymm hgt)⟩

/-- 「不先于」即「不后于」：a 不先于 b 当且仅当 b 不晚于 a。

这条把「先于」与「不后于」两种说法对齐，供业务模块在「顺位在前」与「顺位不后于」
之间自由切换表述。 -/
theorem not_outranks_iff (a b : Rank) :
    outranks b a = false ↔ a.value ≤ b.value := by
  unfold outranks
  rw [decide_eq_false_iff_not, Nat.not_lt]

/-! ## 法源与完整法律模型登记 -/

section LawModelRegistration

open CnLaw CnLaw.LegalModel CnLaw.LawSource

/-- 第三百零六条的原文与版本定位。引文逐字取自 `corpus/maritime_law.md`。 -/
@[legal_source] def statuteText : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 306, "0"⟩
  quotation := "本法所称计算单位，是指国际货币基金组织规定的特别提款权；其人民币数额为法院判决之日、仲裁机构裁决之日或者当事人协议之日，按照国际货币基金组织发布的特别提款权对人民币的汇率计算得出的人民币数额。"

/-- 第二十八条的原文：优先权消灭事由与一年期限不得中止或者中断。 -/
@[legal_source] def statuteText28 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 28, "1-3"⟩
  quotation := "除本法第二十五条规定的情形外，船舶优先权因下列原因之一而消灭：\n（一）自产生之日起满一年不行使；\n（二）船舶被法院依法拍卖或者变卖；\n（三）船舶灭失。\n前款第一项规定的一年期限不得中止或者中断。\n本法第二十二条第一款第一项规定的海事请求具有的船舶优先权的一年期限，自海事请求人从其任职的船舶上离船之日起算。"

/-- 第二十三条的原文：优先权顺位与同顺位内的比例受偿。 -/
@[legal_source] def statuteText23 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 23, "1-2"⟩
  quotation := "本法第二十二条第一款所列各项海事请求，按照顺序受偿。但是，第四项海事请求，后于第一项至第三项发生的，应当先于第一项至第三项受偿。\n本法第二十二条第一款第一项、第二项、第三项、第五项中有两个以上海事请求的，不分先后，同时受偿，不足受偿的，按照比例受偿；第四项中有两个以上海事请求的，后发生的先受偿。"

/-- 第十九条的原文：多重抵押权的清偿顺序。 -/
@[legal_source] def statuteText19 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 19, "1-3"⟩
  quotation := "同一船舶设立两个以上船舶抵押权的，其清偿顺序按照以下情形确定：\n（一）船舶抵押权已经登记的，按照登记的时间先后顺序受偿；\n（二）船舶抵押权已经登记的先于未登记的受偿；\n（三）船舶抵押权未登记的，按照担保的债权比例受偿。"

/-- 第三十条的原文：船舶留置权的定义、消灭与位次。 -/
@[legal_source] def statuteText30 : SourceText where
  provision := ⟨.registered "maritime_law", "2025-10-28", 30, "1-3"⟩
  quotation := "船舶留置权，是指造船人、修船人在合同另一方未按照约定支付船舶建造或者修理费用时，留置已经合法占有的船舶，并就该船舶优先受偿的权利。\n船舶留置权在造船人、修船人不再占有建造或者修理的船舶时消灭。\n船舶留置权先于船舶抵押权受偿，后于船舶优先权受偿。"

/-- 本模块各项判断的统一登记，把全部实质声明纳入同一依赖闭包。 -/
@[legal_model] def moduleJudgments :=
  (calcUnitIsSdr, convertAt, hoursElapsed, outranks, periodElapsed, proRataNumerator,
   sdrToRmbFen, suspendedExpiry, totalWeight)

/-- 完整法律模型：法源、解释方法与须由外部认定的事实分层登记。
模型值是 `moduleJudgments` 登记的全部实质判断，因此法源与判断闭合于同一模型。 -/
@[legal_model] def statuteModel :=
  LegalModel.mk
    { source := statuteText, methods := [.literal, .systematic]
      conclusion := "本模块登记第三百零六条的计算单位定义与基准日换算、第二十八条的一年期间不得中止、第二十三条与第十九条的比例受偿、第三十条第三款的先于受偿关系"
      scopeNote := "只提供被多章共用的四类工具结构；各类请求的具体秩、具体限额与责任分配另属业务模块"
      supporting :=
        [⟨statuteText19, .relatedProvision, "第十九条第三项提供未登记抵押权按债权比例受偿的比例结构"⟩,
         ⟨statuteText23, .relatedProvision, "第二十三条第二款提供同一顺位内按比例受偿与不足受偿的比例结构"⟩,
         ⟨statuteText28, .relatedProvision, "第二十八条第一款第一项提供满一年期间的判据，第二款提供不得中止中断的硬约束"⟩,
         ⟨statuteText30, .relatedProvision, "第三十条第三款提供先于受偿的位次关系"⟩]
      assumptions := ["金额一律以「分」为单位的自然数记录", "比例以分子／分母保存精确整数，不做除法", "期间以起算日加期间不迟于该日表达「满」"]
      externalFacts := ["国际货币基金组织发布的特别提款权对人民币汇率", "法院判决之日、仲裁机构裁决之日或当事人协议之日的具体日期", "各权项的权重（债权额、获救价值、分摊价值等）"] }
    moduleJudgments

end LawModelRegistration

end CnLaw.Semantics.CivilCommercial.Maritime.MaritimeCore
