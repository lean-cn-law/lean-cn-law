import CnLaw.Semantics.Administrative.RoadTraffic.Facilities
import CnLaw.Semantics.Administrative.RoadTraffic.Junction
import CnLaw.Kernel.LegalModel.Attributes

/-! Law 25–28, 38 and Regulations 41–43. Each test concerns one applicable
signal, user and approach. A negative test on one ground grants no permission. -/
namespace CnLaw.Semantics.RoadTrafficSignalAcceptance

open RoadTrafficBorrowing (Fact)
open RoadTrafficIndications RoadTrafficFacilities
open RoadTrafficJunction (DirectionSource directionSource)

@[legal_auxiliary "三值逻辑合取引理"] private theorem bothYes (a b : Fact) :
    a.both b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑析取引理"] private theorem eitherYes (a b : Fact) :
    a.either b = .yes ↔ a = .yes ∨ b = .yes := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定引理"] private theorem negYes (a : Fact) :
    a.negate = .yes ↔ a = .no := by cases a <;> decide

@[legal_auxiliary "三值逻辑析取为否引理"] private theorem eitherNo (a b : Fact) :
    a.either b = .no ↔ a = .no ∧ b = .no := by
  cases a <;> cases b <;> decide

/-- Law 25(1–2). National uniformity applies to every family. Conformity to
the unified system is assessed separately from installation standards. -/
@[legal_model] def uniformityBreach (_ : Signal) (conformsNationalSystem : Fact) :=
  conformsNationalSystem.negate

theorem national_scope (s : Signal) (f : Fact) :
    (uniformityBreach s f = .yes ↔ f = .no) ∧
    installationRulesApply s = (match s with | .officer _ => false | _ => true) := by
  cases s <;> exact ⟨negYes f, rfl⟩

theorem installation_iff (safety flow standard clear visible accurate intact : Fact) :
    installationCompliant (safety.both flow) standard clear visible accurate intact = .yes ↔
    safety = .yes ∧ flow = .yes ∧ standard = .yes ∧ clear = .yes ∧ visible = .yes ∧
    accurate = .yes ∧ intact = .yes := by
  simp only [installationCompliant, bothYes, and_assoc]

/-- For a proposed change, notice precedes the change. The text sets
no numeric lead time for this provision or publicity deadline. -/
@[legal_model] def changeBreaches (c : Change) (needed restrictive timely publicNoticeBefore broadPublicity : Fact) :=
  let (implement, notify, publicize) := changeDuties c needed restrictive
  (implement.both timely.negate, notify.both publicNoticeBefore.negate,
   publicize.both broadPublicity.negate)

theorem change_iff (c : Change) (n r t a p : Fact) :
    let (late, noNotice, noPublicity) := changeBreaches c n r t a p
    (late = .yes ↔ n = .yes ∧ t = .no) ∧
    (noNotice = .yes ↔ r = .yes ∧ a = .no) ∧
    (noPublicity = .yes ↔ r = .yes ∧ p = .no) := by
  simp [changeBreaches, changeDuties, bothYes, negYes]

theorem colour_meanings (c : Colour) :
    (basicMeaning c = .prohibit ↔ c = .red) ∧
    (basicMeaning c = .permit ↔ c = .green) ∧
    (basicMeaning c = .warn ↔ c = .yellow) := by cases c <;> decide

/-- Law 27. The advance sign input includes the required setback.
A warning sign is not presumed to have the required setback. -/
theorem rail_protection_iff (lamp sign protection unattended advance : Fact) :
    railProtection lamp sign protection unattended advance = .yes ↔
    (lamp = .yes ∨ sign = .yes ∨ protection = .yes) ∧
    (unattended = .no ∨ advance = .yes) := by
  simp only [railProtection, bothYes, eitherYes, negYes]

@[legal_model, legal_non_action] inductive Actor where
  | organisation | individual
  deriving DecidableEq, Repr

@[legal_model] def unauthorized28 (_ : Actor) (s : Signal) (a : Intervention) (authorized : Fact) :=
  interventionBan s a authorized

theorem intervention_iff (actor : Actor) (s : Signal) (a : Intervention) (auth : Fact) :
    unauthorized28 actor s a auth = .yes ↔ installationRulesApply s = true ∧ auth = .no := by
  cases s <;> simp [unauthorized28, interventionBan, installationRulesApply, negYes]

/-- Article 28(2). Each listed object or comparable object, and either
roadside or a divider. Adequate distance is from traffic facilities. -/
@[legal_model, legal_non_action] inductive Object28 where
  | tree | otherPlant | billboard | pipeline | comparable
  deriving DecidableEq, Repr

attribute [legal_auxiliary "道交法第28条第2款“等”字可比物体兜底类别"] Object28.comparable

@[legal_model] def placement28 (_ : Object28) (side divider distance streetLamp signal sign sight passage : Fact) :=
  (side.either divider).both (roadsideCompliant distance streetLamp signal sign sight passage).negate

theorem placement_iff (o : Object28) (s d k l t b v p : Fact) :
    placement28 o s d k l t b v p = .yes ↔
      (s = .yes ∨ d = .yes) ∧
      (k = .no ∨ l = .yes ∨ t = .yes ∨ b = .yes ∨ v = .yes ∨ p = .yes) := by
  have h (x y : Fact) : x.both y.negate = .no ↔ x = .no ∨ y = .yes := by
    cases x <;> cases y <;> decide
  simp only [placement28, roadsideCompliant, bothYes, negYes, h, eitherYes]

theorem facility_controls :
    uniformityBreach (.officer .gesture) .unknown = .unknown ∧
    installationCompliant .yes .yes .yes .yes .yes .unknown = .unknown ∧
    changeBreaches .update .no .yes .no .yes .no = (.no,.no,.yes) ∧
    changeBreaches .add .yes .unknown .no .no .yes = (.yes,.unknown,.no) ∧
    (none : Option Colour).map basicMeaning = none ∧
    railProtection .yes .no .no .yes .unknown = .unknown ∧
    railProtection .no .no .yes .yes .yes = .yes ∧
    unauthorized28 .individual (.marking .warning) .damage .unknown = .unknown ∧
    placement28 .tree .no .yes .yes .no .no .yes .no .no = .yes ∧
    placement28 .pipeline .yes .no .unknown .no .no .no .no .no = .unknown := by decide

@[legal_model, legal_non_action] inductive User where
  | vehicle | pedestrian
  deriving DecidableEq, Repr

/-- Law 38. Inputs identify a direction governing the assessed user on
this approach. Unknown applicability is never treated as absence. -/
@[legal_model] def direction38 (_ : User) (officer lights signs markings : Fact) : DirectionSource :=
  match officer, lights.either (signs.either markings) with
  | .yes, _ => .officer
  | .no, .yes => .trafficSignals
  | .no, .no => .safeAndUnimpeded
  | _, _ => .unknown

theorem direction_iff (u : User) (o l s m : Fact) :
    (direction38 u o l s m = .officer ↔ o = .yes) ∧
    (direction38 u o l s m = .trafficSignals ↔ o = .no ∧
      (l = .yes ∨ s = .yes ∨ m = .yes)) ∧
    (direction38 u o l s m = .safeAndUnimpeded ↔
      o = .no ∧ l = .no ∧ s = .no ∧ m = .no) := by
  rw [← eitherYes s m, ← eitherYes, ← eitherNo s m, ← eitherNo]
  unfold direction38
  cases o <;> cases l.either (s.either m) <;> decide

/-- Same inputs as the existing junction model, grouping signs with
markings and using the final slot for the applicable flashing warning. -/
theorem junction_alignment (u : User) (c : RoadTrafficJunction.ControlFacts) :
    direction38 u c.officerDirectsHere c.lightsControl c.signsOrMarkingsControl
      c.flashingWarningSignalPresent = directionSource c := by
  rfl

@[legal_model] def follows38 (source : DirectionSource) (obeysOfficer obeysSignals safe unimpeded : Fact) :=
  match source with
  | .officer => obeysOfficer
  | .trafficSignals => obeysSignals
  | .safeAndUnimpeded => safe.both unimpeded
  | .unknown => Fact.unknown

theorem compliance38 (u : User) (o s a b : Fact) :
    follows38 (direction38 u .yes .yes .yes .yes) o s a b = o ∧
    follows38 (direction38 u .no .no .yes .unknown) o s a b = s ∧
    (follows38 (direction38 u .no .no .no .no) o s a b = .yes ↔ a = .yes ∧ b = .yes) ∧
    follows38 (direction38 u .unknown .yes .yes .yes) o s a b = .unknown := by
  exact ⟨rfl,rfl,bothYes a b,rfl⟩

theorem arrows_complete (a : Option Arrow) :
    (a.map indicated = some .leftTurn ↔ a = some .left) ∧
    (a.map indicated = some .straight ↔ a = some .up) ∧
    (a.map indicated = some .rightTurn ↔ a = some .right) ∧
    (a.map indicated = none ↔ a = none) := by
  cases a with
  | none => decide
  | some a => cases a <;> decide

/-- Regulation 42. Missing precautions on passage. Continuous flashing
and yellow colour are distinct inputs. -/
@[legal_model] def warning42 (_ : User) (yellow continuous looked safeBefore : Fact) :=
  (yellow.both continuous).both (flashingYellowPrecautions looked safeBefore).negate

theorem warning_iff (u : User) (y c l s : Fact) :
    warning42 u y c l s = .yes ↔ y = .yes ∧ c = .yes ∧ (l = .no ∨ s = .no) := by
  have h : l.both s = .no ↔ l = .no ∨ s = .no := by cases l <;> cases s <;> decide
  simp only [warning42, flashingYellowPrecautions, bothYes, negYes, h, and_assoc]

/-- Regulation 43. One road/rail level crossing with a governing display.
Absence of an installed light is outside the display domain. -/
@[legal_model] def rail43 (_ : User) (light : RailDisplay) := railPassage light

theorem rail_complete (u : User) (light : RailDisplay) :
    (rail43 u light = .no ↔ light = .alternatingRed ∨ light = .singleRed) ∧
    (rail43 u light = .yes ↔ light = .redExtinguished) ∧
    (rail43 u light = .unknown ↔ light = .unknown) := by
  unfold rail43; cases light <;> decide

theorem warning_controls (u : User) :
    warning42 u .yes .yes .yes .no = .yes ∧
    warning42 u .yes .no .no .no = .no ∧
    warning42 u .yes .yes .unknown .yes = .unknown ∧
    direction38 u .no .unknown .no .no = .unknown := by
  exact ⟨rfl,rfl,rfl,rfl⟩

@[legal_source] def sourceLaw25 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 25, "1-4"⟩
  quotation := "全国实行统一的道路交通信号。交通信号包括交通信号灯、交通标志、交通标线和交通警察的指挥。交通信号灯、交通标志、交通标线的设置应当符合道路交通安全、畅通的要求和国家标准，并保持清晰、醒目、准确、完好。根据通行需要，应当及时增设、调换、更新道路交通信号。增设、调换、更新限制性的道路交通信号，应当提前向社会公告，广泛进行宣传。"

@[legal_source] def sourceLaw28 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 28, "1-2"⟩
  quotation := "任何单位和个人不得擅自设置、移动、占用、损毁交通信号灯、交通标志、交通标线。道路两侧及隔离带上种植的树木或者其他植物，设置的广告牌、管线等，应当与交通设施保持必要的距离，不得遮挡路灯、交通信号灯、交通标志，不得妨碍安全视距，不得影响通行。"

@[legal_source] def sourceLaw38 : LawSource.SourceText where
  provision := ⟨.registered "cn_04_044", "2021-04-29", ArticleId.ordinary 38, "1"⟩
  quotation := "车辆、行人应当按照交通信号通行；遇有交通警察现场指挥时，应当按照交通警察的指挥通行；在没有交通信号的道路上，应当在确保安全、畅通的原则下通行。"

@[legal_source] def sourceReg42 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 42, "1"⟩
  quotation := "闪光警告信号灯为持续闪烁的黄灯，提示车辆、行人通行时注意瞭望，确认安全后通过。"

@[legal_source] def sourceReg43 : LawSource.SourceText where
  provision := ⟨.pending "road_traffic_safety_law_impl" "中华人民共和国道路交通安全法实施条例",
    "2017-10-07", ArticleId.ordinary 43, "1"⟩
  quotation := "道路与铁路平面交叉道口有两个红灯交替闪烁或者一个红灯亮时，表示禁止车辆、行人通行；红灯熄灭时，表示允许车辆、行人通行。"

@[legal_model] def law25AcceptanceBinding :
    LegalModel ((Signal → Fact → Fact) ×
      (Change → Fact → Fact → Fact → Fact → Fact → Fact × Fact × Fact)) :=
  ⟨{ source := sourceLaw25
     methods := [.literal]
     conclusion := "验收道交法第25条全国统一信号要求及限制性信号变更前的及时实施、提前公告与广泛宣传违背。"
     scopeNote := "未对本条提前公告设定额外数字天数阈值。"
     externalFacts := ["信号类别、是否符合全国统一标准及变更及时性/公告/宣传事实。"] },
   (uniformityBreach, changeBreaches)⟩

@[legal_model] def law28AcceptanceBinding :
    LegalModel ((Actor → Signal → Intervention → Fact → Fact) ×
      (Object28 → Fact → Fact → Fact → Fact → Fact → Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw28
     methods := [.literal]
     conclusion := "验收道交法第28条单位与个人擅自干预交通设施禁令及两侧/隔离带植物、广告牌、管线遮挡违背。"
     scopeNote := "仅针对信号设施设置与道路两侧/隔离带遮挡事实独立判定。"
     externalFacts := ["行为主体、设施类别、授权状态、物体类别、位置及遮挡/视距影响事实。"] },
   (unauthorized28, placement28)⟩

@[legal_model] def actorScope : LegalModel (List Actor) :=
  ⟨law28AcceptanceBinding.reading, [.organisation, .individual]⟩

@[legal_model] def actorMapping : LegalModel.EnumerationMapping actorScope :=
  { entries :=
      [("单位", [.organisation]),
       ("个人", [.individual])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def object28Scope : LegalModel (List Object28) :=
  ⟨law28AcceptanceBinding.reading, [.tree, .otherPlant, .billboard, .pipeline]⟩

@[legal_model] def object28Mapping : LegalModel.EnumerationMapping object28Scope :=
  { entries :=
      [("树木", [.tree]),
       ("其他植物", [.otherPlant]),
       ("广告牌", [.billboard]),
       ("管线", [.pipeline])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def law38AcceptanceBinding :
    LegalModel ((User → Fact → Fact → Fact → Fact → DirectionSource) ×
      (DirectionSource → Fact → Fact → Fact → Fact → Fact)) :=
  ⟨{ source := sourceLaw38
     methods := [.literal]
     conclusion := "验收道交法第38条交警现场指挥优先、交通信号次之、无信号确保安全畅通的三级通行依据及遵守判定。"
     scopeNote := "未知适用性永不视作无交通信号。"
     externalFacts := ["主体类别、交警现场指挥、信号灯/标志/标线存在性及遵守事实。"] },
   (direction38, follows38)⟩

@[legal_model] def userScope : LegalModel (List User) :=
  ⟨law38AcceptanceBinding.reading, [.vehicle, .pedestrian]⟩

@[legal_model] def userMapping : LegalModel.EnumerationMapping userScope :=
  { entries :=
      [("车辆", [.vehicle]),
       ("行人", [.pedestrian])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def reg4243AcceptanceBinding :
    LegalModel ((User → Fact → Fact → Fact → Fact → Fact) × (User → RailDisplay → Fact)) :=
  ⟨{ source := sourceReg42
     supporting := [⟨sourceReg43, .relatedProvision, "道路与铁路平面交叉道口信号灯含义"⟩]
     methods := [.literal]
     conclusion := "验收实施条例第42条闪光警告信号灯瞭望确认安全违背与第43条铁路道口红灯禁行/熄灭放行。"
     scopeNote := "持续闪烁与黄灯作为独立前提；无信号设施不在第43条显示域内。"
     externalFacts := ["主体类别、黄灯与持续闪烁事实、瞭望确认安全事实及铁路道口红灯显示。"] },
   (warning42, rail43)⟩

end CnLaw.Semantics.RoadTrafficSignalAcceptance
