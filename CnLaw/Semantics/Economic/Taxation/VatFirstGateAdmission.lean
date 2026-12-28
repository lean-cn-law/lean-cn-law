import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders

/-! 《中华人民共和国增值税法》第二十四条第一款第九项、第三十八条；
《中华人民共和国增值税法实施条例》第三十一条；财政部 税务总局公告
2026年第25号第五、十一条。仅核验单笔首道大门门票收入的项目条件。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html
https://fgk.chinatax.gov.cn/zcfgk/c102416/c5252024/content.html
-/
namespace CnLaw.Semantics.VatFirstGateAdmission
open CnLaw CnLaw.LawSource

@[legal_source] def art24Item9 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "1.9"⟩
  quotation := "（九）纪念馆、博物馆、文化馆、文物保护单位管理机构、美术馆、展览馆、书画院、图书馆举办文化活动的门票收入，宗教场所举办文化、宗教活动的门票收入。"

@[legal_source] def art24Para2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 24, "2"⟩
  quotation := "前款规定的免税项目具体标准由国务院规定。"

@[legal_source] def art38 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_067", "2024-12-25", .ordinary 38, "1"⟩
  quotation := "本法自2026年1月1日起施行。《中华人民共和国增值税暂行条例》同时废止。"

/-- 纪念馆、博物馆、文化馆、文物保护单位管理机构、美术馆、展览馆、书画院、图书馆。 -/
@[legal_model] inductive Institution
  | memorialHall | museum | culturalCenter | protectedRelicSiteAdministration
  | artMuseum | exhibitionHall | calligraphyAndPaintingAcademy | library
  deriving DecidableEq

/-- Actual organizer, not merely a ticket agent, site owner or venue lessor. -/
@[legal_model] inductive Organizer
  | listed (institution : Institution)
  | religiousVenue
  | otherOrUnknown
  deriving DecidableEq

@[legal_model] inductive Activity | cultural | religious | otherOrUnknown deriving DecidableEq

/-- Entry through the first gate, not the first ticket sold or first paid
activity. An unresolved bundle is not an isolated admission receipt. -/
@[legal_model] inductive Charge
  | firstGate | internalSpecialExhibition | internalPerformance | internalTemporaryEvent
  | ancillary | mixedOrUnknown
  deriving DecidableEq

/-- Verified common namespace. Event ID identifies the dated event.
Venue ID identifies the admitted site, not the point of sale. -/
@[legal_model] structure Key where
  organizer : Nat
  venue : Nat
  event : Nat
  deriving DecidableEq

@[legal_model] structure Case where
  year : Nat
  month : Nat
  unprocessedAtTransition : Option Bool
  currentRulesConfirmed : Option Bool
  host : Organizer
  activity : Activity
  /-- Only events at the organizer's verified venue are modeled.
      This conservative scope is not a statutory ban on off-site events. -/
  atOrganizersVenue : Option Bool
  eventKey : Key
  receiptKey : Key
  /-- Confirmed attributable to this organizer and this isolated receipt. -/
  receiptAttributionConfirmed : Option Bool
  charge : Charge

@[legal_model] inductive Ground | institutionCulture | venueCulture | venueReligion deriving DecidableEq

@[legal_model] def classify : Organizer → Activity → Option Ground
  | .listed _, .cultural => some .institutionCulture
  | .religiousVenue, .cultural => some .venueCulture
  | .religiousVenue, .religious => some .venueReligion
  | _, _ => none

/-- Item XI: already handled early matters are not reclassified here. -/
@[legal_model] def Covered (c : Case) : Prop :=
  2026 ≤ c.year ∧ 1 ≤ c.month ∧ c.month ≤ 12 ∧ c.currentRulesConfirmed = some true ∧
  (2026 < c.year ∨ 9 ≤ c.month ∨ c.unprocessedAtTransition = some true)

instance (c : Case) : Decidable (Covered c) := by unfold Covered; infer_instance

@[legal_model] def Matched (c : Case) : Prop :=
  0 < c.eventKey.organizer ∧ 0 < c.eventKey.venue ∧ 0 < c.eventKey.event ∧
  c.eventKey = c.receiptKey ∧ c.atOrganizersVenue = some true ∧
  c.receiptAttributionConfirmed = some true ∧ c.charge = .firstGate

instance (c : Case) : Decidable (Matched c) := by unfold Matched; infer_instance

/-- A ground under this item alone. None is no conclusion. No determination
of separate accounting, waiver, final exemption, rate or tax due. -/
@[legal_model] def ground? (c : Case) : Option Ground :=
  if Covered c ∧ Matched c then classify c.host c.activity else none

theorem ground_iff (c : Case) (g : Ground) :
    ground? c = some g ↔ Covered c ∧ Matched c ∧ classify c.host c.activity = some g := by
  by_cases h : Covered c <;> by_cases m : Matched c <;> simp [ground?, h, m]

theorem none_iff (c : Case) :
    ground? c = none ↔ ¬ Covered c ∨ ¬ Matched c ∨ classify c.host c.activity = none := by
  by_cases h : Covered c <;> by_cases m : Matched c <;> simp [ground?, h, m]

theorem institution_iff (c : Case) :
    ground? c = some .institutionCulture ↔ Covered c ∧ Matched c ∧
      (∃ i, c.host = .listed i) ∧ c.activity = .cultural := by
  rw [ground_iff]
  cases c.host <;> cases c.activity <;> simp [classify]

theorem venue_culture_iff (c : Case) :
    ground? c = some .venueCulture ↔ Covered c ∧ Matched c ∧
      c.host = .religiousVenue ∧ c.activity = .cultural := by
  rw [ground_iff]
  cases c.host <;> cases c.activity <;> simp [classify]

theorem venue_religion_iff (c : Case) :
    ground? c = some .venueReligion ↔ Covered c ∧ Matched c ∧
      c.host = .religiousVenue ∧ c.activity = .religious := by
  rw [ground_iff]
  cases c.host <;> cases c.activity <;> simp [classify]

theorem first_gate_required (c : Case) (h : c.charge ≠ .firstGate) : ground? c = none := by
  simp [ground?, Matched, h]

theorem mismatch (c : Case) (h : c.eventKey ≠ c.receiptKey) : ground? c = none := by
  simp [ground?, Matched, h]

theorem site_required (c : Case) (h : c.atOrganizersVenue ≠ some true) : ground? c = none := by
  simp [ground?, Matched, h]

theorem early_transition (c : Case) (hy : c.year = 2026) (hm : 1 ≤ c.month)
    (ha : c.month ≤ 8) (hv : c.currentRulesConfirmed = some true) :
    Covered c ↔ c.unprocessedAtTransition = some true := by
  simp [Covered, hy, hm, hv, show c.month ≤ 12 by omega, show ¬ 9 ≤ c.month by omega]

@[legal_auxiliary "回归算例的首道门票输入"] private def x : Case := ⟨2026, 9, none, some true, .listed .museum, .cultural,
  some true, ⟨1, 2, 3⟩, ⟨1, 2, 3⟩, some true, .firstGate⟩

example : ground? x = some .institutionCulture := by decide
example : ground? {x with host := .religiousVenue} = some .venueCulture := by decide
example : ground? {x with host := .religiousVenue, activity := .religious} =
    some .venueReligion := by decide
example : ground? {x with activity := .religious} = none := by decide
example : ground? {x with host := .otherOrUnknown} = none := by decide
example : ground? {x with month := 8} = none := by decide
example : ground? {x with month := 8, unprocessedAtTransition := some true} =
    some .institutionCulture := by decide
example : ground? {x with charge := .internalSpecialExhibition} = none := by decide
example : ground? {x with charge := .internalPerformance} = none := by decide
example : ground? {x with charge := .internalTemporaryEvent} = none := by decide
example : ground? {x with charge := .ancillary} = none := by decide
example : ground? {x with charge := .mixedOrUnknown} = none := by decide
example : ground? {x with receiptKey.venue := 7} = none := by decide
example : ground? {x with atOrganizersVenue := some false} = none := by decide
example : ground? {x with receiptAttributionConfirmed := none} = none := by decide


/-- 第24条第一款第九项的项目级模型绑定。仅判断单笔首道大门门票
收入的该项项目条件，不判断单独核算、放弃优惠、最终免税、税率或
应纳税额；无结论（none）不等于应税。 -/
@[legal_model] def groundModel : LegalModel (Case → Option Ground) :=
  LegalModel.literal art24Item9
    "纪念馆、博物馆、文化馆、文物保护单位管理机构、美术馆、展览馆、书画院、图书馆举办文化活动的门票收入，宗教场所举办文化、宗教活动的门票收入属免税项目；门票收入限于第一道门票收入，即观众进入首道大门收取的门票收入，不含场馆内部特别展览、专场演出、临时活动等门票收入。"
    "仅核验单笔首道大门门票收入；实际举办者、活动性质、场所、票据归属与适用规则由外部核定。2026年1月1日至8月31日已发生未处理事项按2026年第25号公告执行，已处理事项不由本模型重新分类。"
    ground?
    (supporting := [
      ⟨⟨⟨.pending "vat-regulation-826" "中华人民共和国增值税法实施条例", "2026-01-01", 31, "1"⟩,
        "增值税法第二十四条第一款第九项所称门票收入，是指第一道门票收入。"⟩,
        .companionNorm, "国务院依第24条第二款规定门票收入限于第一道门票。"⟩,
      ⟨⟨⟨.pending "caishui-2026-25" "财政部 税务总局关于明确非应税交易等增值税有关事项的公告",
          "2026-08-27", 5, "1"⟩,
        "免征增值税政策中的第一道门票收入，是指观众进入首道大门收取的门票收入，不包括在场馆内部特定区域举办特别展览、专场演出、临时活动等收取的门票收入。"⟩,
        .companionNorm, "公告第五条：首道大门与场馆内部收费的区分。"⟩,
      ⟨⟨⟨.pending "caishui-2026-25" "财政部 税务总局关于明确非应税交易等增值税有关事项的公告",
          "2026-08-27", 11, "1"⟩,
        "本公告自2026年9月1日起施行。"⟩,
        .companionNorm, "公告第十一条施行日；同条另定2026年1月1日至8月31日期间已发生未处理的事项按照本公告规定执行。"⟩,
      ⟨art24Para2, .relatedProvision, "免税项目具体标准由国务院规定，实施条例据此细化。"⟩,
      ⟨art38, .relatedProvision, "增值税法自2026年1月1日起施行，模型年份下限据此。"⟩])
    (externalFacts := ["实际举办者身份、活动性质、举办场所、首道大门收费性质、票据与举办者及单笔收入的归属、过渡期事项处理状态。"])

end CnLaw.Semantics.VatFirstGateAdmission
