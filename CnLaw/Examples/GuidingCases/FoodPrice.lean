import CnLaw.Semantics.CivilCommercial.ConsumerProtection.FoodPurchaseBasis

/-!
指导案例 23 号，(2012) 江宁开民初字第 646 号。
https://www.court.gov.cn/shenpan/xiangqing/13326.html
2009 年食品安全法第 96 条第 2 款的原案只取价款十倍。另设适用 2025 年修正后
第 148 条第 2 款和法释〔2024〕9 号第 1、12 条的对照案，不对原案溯及适用。
金额单位为分。只比较增加赔偿，法院确定的责任事实与核入数量是外部输入。
-/
namespace CnLaw.Examples.GuidingCases.FoodPrice

open CnLaw.Semantics.FoodSafetyTenfold CnLaw.Semantics.FoodPurchaseBasis

/-- 法院认定经营者明知，食品过期。只请求价款十倍。 -/
def shop (price : Option Nat) : FoodSafetyCase :=
  ⟨.seller, true, true, false, .tenfoldPrice, price, none⟩

/-- 15 包中仅 14 包过期，已知的是这 14 包的合计价款。复用乘法分支，不引入后来的保底。 -/
def expired : Purchase := ⟨1, 1, 1, 14, by decide, some 55860⟩

theorem judgment23 :
    expired.units + 1 = 15 ∧
    rawPunitiveFen (shop expired.paidFen) = some 558600 ∧
    rawPunitiveFen { shop expired.paidFen with sellerKnowinglyOperated := false } = none := by
  decide

/-- 任意正价的第 15 包若被误计，都会多算其价款的十倍。 -/
theorem extra_pack (extra : Nat) (h : 0 < extra) :
    rawPunitiveFen (shop (some (55860 + extra))) = some (558600 + 10 * extra) ∧
    558600 < 558600 + 10 * extra := by
  change some (10 * (55860 + extra)) = some _ ∧ _
  constructor
  · congr 1
    omega
  · omega

/-- 对照案固定生活消费成立。购买者是否明知的证据状态独立于经营者明知。 -/
def review (buyer : CnLaw.Organization.FactStatus) (limit : Option Nat) (unit : Option Nat) : TenfoldBridge :=
  foodTenfoldBridgeModel.expected ⟨buyer, .established, .negated, limit⟩ expired [] (shop none) unit

theorem ordinary_and_pending (limit unit : Option Nat) :
    review .negated limit unit = .amount 55860 558600 ∧
    review .undetermined limit unit = .pendingFacts := by
  simp [review, tenfoldBridge_expected_eq, bridgeTenfold, shop, punitiveTriggered,
    expected_eq_assess, assess, totalFen, expired, increasedCompensationFen, rawPunitiveFen,
    minPunitiveFloorFen]

/-- 统一单价未查明时，核定量为零和未核定有别。即使支持全部，现有接口也保持待核。 -/
theorem missing_unit (limit : Option Nat) :
    review .established limit none =
      if limit = some 0 then .zeroSupportedQuantity else .pendingFacts := by
  cases limit with
  | none => rfl
  | some n =>
    cases n with
    | zero => rfl
    | succ n =>
      exact bridge_reasonable_missing_unit_price_pending
        ⟨.established, .established, .negated, some (n + 1)⟩ expired [] (shop none)
        ⟨14, some (min 14 (n + 1)), .negated, false⟩ (min 13 n) rfl rfl
        (single _ _ _ _) (by simp [Nat.succ_min_succ])

/-- 假设已核实每包实付 3990 分，任意数量上限都不能使计价件数超过 14。 -/
theorem uniform_award_iff (limit base award : Nat) :
    review .established (some limit) (some 3990) = .amount base award ↔
      0 < limit ∧ base = 3990 * min 14 limit ∧ award = max (10 * base) 100000 := by
  cases limit with
  | zero =>
    have h : review .established (some 0) (some 3990) = .zeroSupportedQuantity := rfl
    simp [h]
  | succ n =>
    have h := bridge_reasonable_pos_amount
      ⟨.established, .established, .negated, some (n + 1)⟩ expired [] (shop none)
      ⟨14, some (min 14 (n + 1)), .negated, false⟩ (min 13 n) 3990 rfl rfl
      (single _ _ _ _) (by simp [Nat.succ_min_succ])
    rw [review, tenfoldBridge_expected_eq, h, TenfoldBridge.amount.injEq]
    omega

/-- 仅在另有证据确认统一单价时，合计 55860 分才可换算成每包 3990 分。 -/
theorem uniform_price (unit : Nat) (hu : unit * 14 = 55860) :
    unit = 3990 ∧
    review .established (some 14) (some unit) = .amount 55860 558600 ∧
    review .established (some 13) (some unit) = .amount 51870 518700 ∧
    review .established (some 2) (some unit) = .amount 7980 100000 ∧
    review .established (some 3) (some unit) = .amount 11970 119700 := by
  have h : unit = 3990 := by omega
  subst unit
  decide +kernel

/-! 仅知道问题食品总价、总件数和核入件数时，考察所有分配到每件的正整数分价款。
这是收据能确定多少信息的测试。折赠、零价和法院如何选件须另查。 -/

def itemPrices (count total : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = count ∧ xs.sum = total ∧ ∀ x ∈ xs, 0 < x

theorem prices_iff (count total : Nat) :
    itemPrices count total ↔ count ≤ total ∧ (count = 0 → total = 0) := by
  constructor
  · rintro ⟨xs, rfl, rfl, h⟩
    constructor
    · induction xs with
      | nil => simp
      | cons a xs ih =>
        have ha := h a (by simp)
        have rest := ih (fun x hx => h x (by simp [hx]))
        simp only [List.length_cons, List.sum_cons]
        omega
    · simp
      rintro rfl
      rfl
  · rintro ⟨h, hz⟩
    cases count with
    | zero => exact ⟨[], rfl, (hz rfl).symm, by simp⟩
    | succ n =>
      refine ⟨(total - n) :: List.replicate n 1, by simp, ?_, ?_⟩
      · simp
        omega
      · simp
        omega

/-- 两组商品各有逐件价格，合计与收据一致。核入哪几件不作预设。 -/
def possible (count kept total base : Nat) : Prop :=
  kept ≤ count ∧ ∃ rest, total = base + rest ∧
    itemPrices kept base ∧ itemPrices (count - kept) rest

/-- 区间内每一分都有可实现的明细，零件与全部核入分别锁定两个端点。 -/
theorem possible_iff (count kept total base : Nat) :
    possible count kept total base ↔
      kept ≤ count ∧ kept ≤ base ∧ base + (count - kept) ≤ total ∧
      (kept = 0 → base = 0) ∧ (kept = count → base = total) := by
  simp only [possible, prices_iff]
  constructor
  · rintro ⟨_, rest, _, _, _⟩
    omega
  · intro h
    exact ⟨h.1, total - base, by omega⟩

/-- 至少核入一件、确有可行明细，且所有明细按现行增加赔偿模型算出同一金额。 -/
def fixedAward (count kept total award : Nat) : Prop :=
  0 < kept ∧ (∃ b, possible count kept total b) ∧
    ∀ b, possible count kept total b → increasedCompensationFen (shop (some b)) = some award

/-- 全部核入、每件只能取一分、或所有可能基数都落在千元保底区，恰好穷尽金额唯一的情形。 -/
theorem fixed_award_iff (count kept total award : Nat) :
    fixedAward count kept total award ↔
      0 < kept ∧ kept ≤ count ∧ count ≤ total ∧
      (kept = count ∨ count = total ∨ total ≤ (count - kept) + 10000) ∧
      award = max (10 * (total - (count - kept))) 100000 := by
  have compute (b : Nat) : increasedCompensationFen (shop (some b)) =
      some (max (10 * b) 100000) := rfl
  simp only [fixedAward, possible_iff, compute, Option.some.injEq]
  constructor
  · rintro ⟨hp, ⟨b, hb⟩, all⟩
    have high := all (total - (count - kept)) (by omega)
    by_cases e : kept = count
    · omega
    have low := all kept (by omega)
    omega
  · intro h
    refine ⟨h.1, ⟨total - (count - kept), by omega⟩, ?_⟩
    intro b hb
    omega

/-- 全收时总价足够。仅核入 13 包时，均价能整除也无法唯一复原应计价款。
两份可能明细只差一分，增加赔偿相差十分。 -/
theorem full_vs_partial :
    fixedAward 14 14 55860 558600 ∧
    review .established (some 14) none = .pendingFacts ∧
    possible 14 13 55860 51870 ∧ possible 14 13 55860 51869 ∧
    increasedCompensationFen (shop (some 51870)) = some 518700 ∧
    increasedCompensationFen (shop (some 51869)) = some 518690 ∧
    ¬ ∃ a, fixedAward 14 13 55860 a := by
  simp only [fixed_award_iff, possible_iff, missing_unit]
  simp [shop, increasedCompensationFen, rawPunitiveFen, punitiveTriggered, minPunitiveFloorFen]

/-- 同样是两件只核入一件，合计价款差一分即可改变增加赔偿能否唯一确定。 -/
theorem floor_one_fen :
    fixedAward 2 1 10001 100000 ∧ ¬ ∃ a, fixedAward 2 1 10002 a := by
  simp [fixed_award_iff]

end CnLaw.Examples.GuidingCases.FoodPrice
