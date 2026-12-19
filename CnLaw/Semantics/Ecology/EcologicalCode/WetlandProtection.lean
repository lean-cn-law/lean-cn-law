import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生态环境法典》湿地保护核心规则

2026-08-15 施行（全国现行法律目录 `cn_07_001`，本模块仅取该版）。
官方文本见生态环境部公布文本
https://www.mee.gov.cn/ywgz/fgbz/fl/202603/t20260313_1146496.shtml

本专题核对第728条第2、3款，第730条，第731条和第732条第2款。
第728条第1款关于占用湿地依照《中华人民共和国湿地保护法》办理手续的规定
属于转致该法的程序要求，本模块不替被转致法律判断手续是否合法。

- 第728条分别核对临时使用的三项义务与占用重要湿地的恢复、重建或缴费两路径；
  河道管理范围及蓄滞洪区内的水工程占用是明文除外，模型保留其阻却效果。
- 第730条列明五类破坏行为，保留第（二）项“擅自”要件与第（五）项兜底，
  并单列擅自采伐湿地林木的许可证要求。
- 第731条区分红树林湿地的绝对禁止与科研、医药、保护等需要并经依法办理的例外，
  以及泥炭沼泽湿地开采泥炭、擅自开采地下水和向外排水的禁止与防灾减灾例外。
- 第732条第2款保留栖息地两类范围、四项明列活动与“等”开放兜底，
  并把明列行为是否须另证危及水鸟生存、繁衍的两种读法并列；
  观鸟、科学研究及科普活动等的安全距离与避免影响义务另行核对。

所有事实使用三值 `FactStatus`：未核实或证据冲突保留 `undetermined`，
不由未知事实推定违法或合法；开放概念由外部核定，不设具体数值或阈值。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.WetlandProtection
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值否定与合取的通用引理，与具体法条及事实内容无关"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定与合取的通用引理，与具体法条及事实内容无关"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值合取取否定的通用边界引理"]
private theorem and_not_eq_established_iff (a b : FactStatus) :
    (FactStatus.and a b).not = .established ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取为否定的通用边界引理"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    FactStatus.and a b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值析取成立的通用引理，供有限列举展开复用"]
private theorem or_eq_established_iff (a b : FactStatus) :
    FactStatus.or a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取的结合律，供嵌套条件证明复用"]
private theorem and_assoc_fact (a b c : FactStatus) :
    FactStatus.and (FactStatus.and a b) c = FactStatus.and a (FactStatus.and b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## 第728条第2款 · 临时使用湿地的程序、禁建永久性建筑物与期满恢复 -/

/-- 临时使用湿地的三项义务是否违反。输入依次为：需要临时使用湿地、已依法办理
相关手续、在临时使用中修建永久性建筑物、临时使用期满、已恢复湿地面积、
已恢复生态条件。输出依次为程序欠缺、修建永久性建筑物、期满未恢复。 -/
@[legal_model] def temporaryUse :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 728 "2"
        "需要临时使用湿地的，应当依法办理相关手续，并不得修建永久性建筑物。临时使用湿地期满后，用地单位或者个人应当恢复湿地面积和生态条件。"
     methods := [.literal]
     conclusion := "需要临时使用湿地即触发办理手续、不得修建永久性建筑物两项要求；期满后须恢复湿地面积和生态条件，二者均为恢复义务的组成部分。"
     scopeNote := "只判断本款三项要求是否欠缺或违反，不判断相关手续在《湿地保护法》等法下的实体合法性；修建永久性建筑物按临时使用语境核定。"
     externalFacts := ["是否需要临时使用湿地、是否已依法办理相关手续、临时使用期间是否修建永久性建筑物、是否期满、湿地面积和生态条件是否分别恢复。"] },
   fun needed procedure permanent expired areaRestored ecologyRestored =>
     (FactStatus.and needed (FactStatus.not procedure),
      FactStatus.and needed permanent,
      FactStatus.and (FactStatus.and needed expired)
        (FactStatus.not (FactStatus.and areaRestored ecologyRestored)))⟩

theorem temporary_use_iff (needed procedure permanent expired area ecology : FactStatus) :
    let r := temporaryUse.expected needed procedure permanent expired area ecology
    (r.1 = .established ↔ needed = .established ∧ procedure = .negated) ∧
    (r.2.1 = .established ↔ needed = .established ∧ permanent = .established) ∧
    (r.2.2 = .established ↔ needed = .established ∧ expired = .established ∧
      (area = .negated ∨ ecology = .negated)) := by
  simp [temporaryUse, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, and_assoc]

/-- 事实未核实时不能确认违反：永久性建筑物未定，或期满但仅一项恢复情况未定。 -/
theorem temporary_use_pending (needed procedure permanent expired area ecology : FactStatus)
    (hn : needed = .established) (hp : permanent = .undetermined)
    (he : expired = .established) (ha : area = .established)
    (hq : ecology = .undetermined) :
    (temporaryUse.expected needed procedure permanent expired area ecology).2.1 = .undetermined ∧
    (temporaryUse.expected needed procedure permanent expired area ecology).2.2 = .undetermined := by
  rw [hn, hp, he, ha, hq]
  simp [temporaryUse, FactStatus.and, FactStatus.not]

/-! ## 第728条第3款 · 占用重要湿地的恢复重建或缴纳恢复费 -/

/-- 占用重要湿地的两条恢复责任路径。输入依次为：经依法批准、占用重要湿地、
落入水工程占用河道管理范围及蓄滞洪区的除外情形、具备恢复重建条件、
已按当地自然条件恢复或重建面积和质量相当的湿地、已缴纳湿地恢复费。
输出依次为未履行恢复重建义务、未缴纳恢复费。 -/
@[legal_model] def importantOccupation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 728 "3"
        "除因防洪、航道、港口或者其他水工程占用河道管理范围及蓄滞洪区内的湿地外，经依法批准占用重要湿地的单位应当根据当地自然条件恢复或者重建与所占用湿地面积和质量相当的湿地；没有条件恢复、重建的，应当缴纳湿地恢复费。"
     methods := [.literal, .systematic]
     conclusion := "依法批准且占用重要湿地是基础要件；因防洪、航道、港口或者其他水工程占用河道管理范围及蓄滞洪区内的湿地时，本款两项义务均被排除。具备条件时须恢复或重建，没有条件时才转为缴纳湿地恢复费，二者按条件状态分流。"
     scopeNote := "不判断批准手续在《湿地保护法》或其他法律法规下的合法性；除外原因、河道管理范围及蓄滞洪区空间范围、“当地自然条件”和“没有条件”均需外部核定。"
     externalFacts := ["是否经依法批准、是否占用重要湿地、是否属于法定水工程占用除外情形、是否具备恢复重建条件、是否已恢复或重建相当湿地、是否已缴纳湿地恢复费。"] },
   fun approved important excluded feasible restored feePaid =>
     let base := FactStatus.and (FactStatus.and approved important) (FactStatus.not excluded)
     (FactStatus.and (FactStatus.and base feasible) (FactStatus.not restored),
      FactStatus.and (FactStatus.and base (FactStatus.not feasible)) (FactStatus.not feePaid))⟩

theorem important_occupation_iff (approved important excluded feasible restored feePaid :
    FactStatus) :
    let r := importantOccupation.expected approved important excluded feasible restored feePaid
    (r.1 = .established ↔ approved = .established ∧ important = .established ∧
      excluded = .negated ∧ feasible = .established ∧ restored = .negated) ∧
    (r.2 = .established ↔ approved = .established ∧ important = .established ∧
      excluded = .negated ∧ feasible = .negated ∧ feePaid = .negated) := by
  simp [importantOccupation, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_assoc]

/-- 法定除外一旦成立，两条责任路径均被排除；除外事实未定时，不能确认任何一条责任成立。 -/
theorem water_project_exception_iff (approved important feasible restored feePaid : FactStatus) :
    importantOccupation.expected approved important .established feasible restored feePaid =
      (.negated, .negated) ∧
    (importantOccupation.expected approved important .undetermined feasible restored feePaid).1 ≠
      .established ∧
    (importantOccupation.expected approved important .undetermined feasible restored feePaid).2 ≠
      .established := by
  cases approved <;> cases important <;> cases feasible <;> cases restored <;>
    cases feePaid <;> simp [importantOccupation, FactStatus.and, FactStatus.not]

/-! ## 第730条 · 禁止破坏湿地及其生态功能与湿地林木采伐 -/

/-- 第730条第1款所列破坏湿地行为，按明列项拆分；第（五）项为明示兜底。 -/
@[legal_model, legal_action] inductive HarmKind where
  | reclaimDrain | cutOffWater
  | fill | extract
  | pollute | overuse
  | other
  deriving DecidableEq

@[legal_model] def harmKinds : LegalModel (List HarmKind) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 730 "1"
        "禁止下列破坏湿地及其生态功能的行为：\n（一）开（围）垦、排干自然湿地，永久性截断自然湿地水源；\n（二）擅自填埋自然湿地，擅自采砂、采矿、取土；\n（三）排放不符合水污染物排放标准的工业废水、生活污水及其他污染湿地的废水、污水，倾倒、堆放、丢弃、抛撒、遗撒固体废物；\n（四）过度放牧或者滥采野生植物，过度捕捞或者灭绝式捕捞，过度施肥、投药、投饵等污染湿地的种植养殖行为；\n（五）其他破坏湿地及其生态功能的行为。"
     methods := [.literal]
     conclusion := "第（一）至（四）项列明具体破坏类型，第（五）项以其他破坏湿地及其生态功能的行为兜底；第（二）项含擅自要件。"
     scopeNote := "逐项核对清单，不把未经明列的普通利用行为纳入本款；第（一）至（四）项中的自然湿地、排放标准、过度等要素由外部核定。"
     externalFacts := ["各明列行为的事实、对象属性及法定标准，其他破坏行为的兜底评价。"] },
   [.reclaimDrain, .cutOffWater, .fill, .extract, .pollute, .overuse, .other]⟩

@[legal_model] def harmTerms : LegalModel.EnumerationMapping harmKinds where
  entries := [("开（围）垦、排干自然湿地", [.reclaimDrain]),
              ("永久性截断自然湿地水源", [.cutOffWater]),
              ("擅自填埋自然湿地", [.fill]),
              ("擅自采砂、采矿、取土", [.extract]),
              ("排放不符合水污染物排放标准的工业废水", [.pollute]),
              ("过度放牧或者滥采野生植物", [.overuse]),
              ("其他破坏湿地及其生态功能的行为", [.other])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def harmActions : LegalModel (HarmKind → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 730 "1"
        "禁止下列破坏湿地及其生态功能的行为：\n（一）开（围）垦、排干自然湿地，永久性截断自然湿地水源；\n（二）擅自填埋自然湿地，擅自采砂、采矿、取土；\n（三）排放不符合水污染物排放标准的工业废水、生活污水及其他污染湿地的废水、污水，倾倒、堆放、丢弃、抛撒、遗撒固体废物；\n（四）过度放牧或者滥采野生植物，过度捕捞或者灭绝式捕捞，过度施肥、投药、投饵等污染湿地的种植养殖行为；\n（五）其他破坏湿地及其生态功能的行为。"
     methods := [.literal]
     conclusion := "五类明列及兜底行为均属于主体实施的破坏行为，统一归入共享行为概念 conduct；具体类型仍由本条区分。"
     scopeNote := "共享 conduct 不表示各项同义，不决定处罚、许可或例外。" },
   fun _ => [.conduct]⟩

/-- 第730条第1款破坏行为是否成立。`occurred` 输入各类型行为的事实发生情况；
`approved` 仅对第（二）项填埋、采砂采矿取土的“擅自”要件起作用，已依法取得
相应批准时排除该行为。第（五）项作为开放兜底单独输入。 -/
@[legal_model] def harmBreach :
    LegalModel ((HarmKind → FactStatus) → (HarmKind → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 730 "1"
        "禁止下列破坏湿地及其生态功能的行为：\n（一）开（围）垦、排干自然湿地，永久性截断自然湿地水源；\n（二）擅自填埋自然湿地，擅自采砂、采矿、取土；\n（三）排放不符合水污染物排放标准的工业废水、生活污水及其他污染湿地的废水、污水，倾倒、堆放、丢弃、抛撒、遗撒固体废物；\n（四）过度放牧或者滥采野生植物，过度捕捞或者灭绝式捕捞，过度施肥、投药、投饵等污染湿地的种植养殖行为；\n（五）其他破坏湿地及其生态功能的行为。"
     methods := [.literal]
     conclusion := "任一明列行为或第（五）项兜底行为成立即触及本款禁止；仅第（二）项填埋、采砂采矿取土须欠缺相应批准，其余各项不附加“擅自”要件。"
     scopeNote := "只判断本款禁止是否成立，不判断相应批准是否符合其他法律，也不推断处罚。"
     externalFacts := ["各明列行为发生事实、第（二）项相应批准的效力与范围、第（五）项其他破坏湿地及其生态功能行为的兜底认定。"] },
   fun occurred approved =>
     harmKinds.expected.foldr (fun k acc =>
       let item := match k with
         | .fill | .extract => FactStatus.and (occurred k) (FactStatus.not (approved k))
         | _ => occurred k
       FactStatus.or item acc) .negated⟩

theorem harm_breach_iff (occurred approved : HarmKind → FactStatus) :
    harmBreach.expected occurred approved = .established ↔
      occurred .reclaimDrain = .established ∨ occurred .cutOffWater = .established ∨
      (occurred .fill = .established ∧ approved .fill = .negated) ∨
      (occurred .extract = .established ∧ approved .extract = .negated) ∨
      occurred .pollute = .established ∨ occurred .overuse = .established ∨
      occurred .other = .established := by
  simp [harmBreach, harmKinds, or_eq_established_iff,
    FactStatus.and_eq_established_iff, not_eq_established_iff]

/-- 只有第（二）项填埋发生且批准情况未定时，该项既不能确认违反，也不能排除违反。 -/
theorem harm_authorization_pending (approval : FactStatus) :
    harmBreach.expected (fun k => if k = .fill then .established else .negated)
      (fun _ => approval) = approval.not := by
  cases approval <;> simp [harmBreach, harmKinds, FactStatus.and, FactStatus.not, FactStatus.or]

/-- 第730条第2款湿地林木采伐的许可证要求。 -/
@[legal_model] def wetlandLogging :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 730 "2"
        "不得擅自采伐湿地上生长的林木，确需采伐的应当依法办理采伐许可证。"
     methods := [.literal]
     conclusion := "采伐湿地上生长的林木而未依法取得采伐许可证，构成擅自采伐；“确需采伐”仍须办理采伐许可证，不是免证事由。"
     scopeNote := "只判断本款采伐许可证要求；许可证的申请条件、权限和效力由相应法律法规核定，不判断其他采伐规定。"
     externalFacts := ["是否采伐湿地上生长的林木、是否依法取得采伐许可证及其范围。"] },
   fun harvested permit => FactStatus.and harvested (FactStatus.not permit)⟩

theorem wetland_logging_iff (harvested permit : FactStatus) :
    wetlandLogging.expected harvested permit = .established ↔
      harvested = .established ∧ permit = .negated := by
  simp [wetlandLogging, FactStatus.and_eq_established_iff, not_eq_established_iff]

/-! ## 第731条 · 红树林湿地与泥炭沼泽湿地的禁止及例外 -/

/-- 第731条第1款红树林湿地的行为类型。 -/
@[legal_model, legal_action] inductive MangroveAct where
  | pondDigging
  | harvest | dig | transplant | pickSeeds
  | introduceHarmful | plantHarmful
  deriving DecidableEq

@[legal_model] def mangroveActs : LegalModel (List MangroveAct) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 731 "1"
        "在红树林湿地禁止挖塘，禁止采伐、采挖、移植红树林或者过度采摘红树林种子，禁止投放、种植危害红树林生长的物种。因科研、医药或者红树林湿地保护等需要采伐、采挖、移植、采摘的，应当依照有关法律法规办理。"
     methods := [.literal, .systematic]
     conclusion := "挖塘、采伐采挖移植红树林、过度采摘红树林种子、投放或种植危害物种均列入禁止；采伐、采挖、移植、采摘另设因科研、医药或者红树林湿地保护等需要并依法办理的例外。"
     scopeNote := "实行绝对禁止的挖塘与投放、种植危害物种不适用该例外；“等”需要及“依照有关法律法规办理”由外部核定。"
     externalFacts := ["各行为发生事实、红树林湿地身份、科研医药保护等需要、依照有关法律法规办理的情况。"] },
   [.pondDigging, .harvest, .dig, .transplant, .pickSeeds,
    .introduceHarmful, .plantHarmful]⟩

@[legal_model] def mangroveTerms : LegalModel.EnumerationMapping mangroveActs where
  entries := [("挖塘", [.pondDigging]),
              ("采伐、采挖、移植", [.harvest, .dig, .transplant]),
              ("过度采摘红树林种子", [.pickSeeds]),
              ("投放", [.introduceHarmful]),
              ("种植", [.plantHarmful])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def mangroveActions :
    LegalModel (MangroveAct → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 731 "1"
        "在红树林湿地禁止挖塘，禁止采伐、采挖、移植红树林或者过度采摘红树林种子，禁止投放、种植危害红树林生长的物种。因科研、医药或者红树林湿地保护等需要采伐、采挖、移植、采摘的，应当依照有关法律法规办理。"
     methods := [.literal]
     conclusion := "各明列行为均属于主体实施的行为，统一映射到共享概念 conduct；具体类型与例外仍由本条决定。"
     scopeNote := "共享 conduct 不表示各类行为同义，不决定科研等例外。" },
   fun _ => [.conduct]⟩

/-- 第731条第1款红树林湿地禁止是否成立。`occurred` 输入各类行为发生情况；
对采伐、采挖、移植、采摘，只有同时具备科研、医药或者红树林湿地保护等需要
并已依照有关法律法规办理时，才排除该行为。挖塘与投放、种植危害物种不适用例外。 -/
@[legal_model] def mangroveBreach :
    LegalModel (FactStatus → (MangroveAct → FactStatus) → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 731 "1"
        "在红树林湿地禁止挖塘，禁止采伐、采挖、移植红树林或者过度采摘红树林种子，禁止投放、种植危害红树林生长的物种。因科研、医药或者红树林湿地保护等需要采伐、采挖、移植、采摘的，应当依照有关法律法规办理。"
     methods := [.literal, .systematic]
     conclusion := "位于红树林湿地且实施任一禁止行为即成立；仅采伐、采挖、移植、采摘可因法定需要并依法办理而排除，挖塘和投放、种植危害物种仍一律禁止。"
     scopeNote := "不判断“依照有关法律法规办理”在其他法下的实体合法性；“科研、医药或者红树林湿地保护等需要”中的等保持开放，外部核定。"
     externalFacts := ["红树林湿地身份、各行为发生情况、科研医药或保护等需要是否成立、是否依照有关法律法规办理。"] },
   fun mangrove occurred purpose procedure =>
     let exceptionMet := FactStatus.and purpose procedure
     let exceptActs := FactStatus.or (occurred .harvest)
       (FactStatus.or (occurred .dig)
         (FactStatus.or (occurred .transplant) (occurred .pickSeeds)))
     let absoluteActs := FactStatus.or (occurred .pondDigging)
       (FactStatus.or (occurred .introduceHarmful) (occurred .plantHarmful))
     let actBreach := FactStatus.or absoluteActs
       (FactStatus.and exceptActs (FactStatus.not exceptionMet))
     FactStatus.and mangrove actBreach⟩

theorem mangrove_breach_iff (mangrove : FactStatus) (occurred : MangroveAct → FactStatus)
    (purpose procedure : FactStatus) :
    mangroveBreach.expected mangrove occurred purpose procedure = .established ↔
      mangrove = .established ∧
      (occurred .pondDigging = .established ∨
       occurred .introduceHarmful = .established ∨
       occurred .plantHarmful = .established ∨
       ((occurred .harvest = .established ∨ occurred .dig = .established ∨
         occurred .transplant = .established ∨ occurred .pickSeeds = .established) ∧
        (purpose = .negated ∨ procedure = .negated))) := by
  simp [mangroveBreach, or_eq_established_iff, or_assoc,
    FactStatus.and_eq_established_iff, not_eq_established_iff, and_eq_negated_iff]

/-- 同一项采伐红树林行为：科研等需要成立时，已依法办理则不违反，未办理或办理未定
分别成立违反或保持未定；该例外不适用于其他绝对禁止行为。 -/
theorem mangrove_exception_boundary (procedure : FactStatus) :
    mangroveBreach.expected .established
      (fun k => if k = .harvest then .established else .negated)
      .established procedure = procedure.not := by
  cases procedure <;> simp [mangroveBreach, FactStatus.and,
    FactStatus.not, FactStatus.or]

/-- 第731条第2款泥炭沼泽湿地的禁止。输入依次为：泥炭沼泽湿地、开采泥炭、
开采地下水、已取得地下水开采的合法依据、将蓄水向外排放、因防灾减灾需要。
输出依次为开采泥炭或擅自开采地下水、向外排水。 -/
@[legal_model] def peatSwamp :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 731 "2"
        "禁止在泥炭沼泽湿地开采泥炭或者擅自开采地下水；禁止将泥炭沼泽湿地蓄水向外排放，因防灾减灾需要的除外。"
     methods := [.literal, .systematic]
     conclusion := "泥炭沼泽湿地内开采泥炭绝对禁止，开采地下水仅在擅自即欠缺合法依据时禁止；向外排放蓄水以因防灾减灾需要为唯一明示例外，且该例外不适用于开采泥炭或地下水。"
     scopeNote := "仅判断本条禁止及防灾减灾除外；“擅自”的合法依据、防灾减灾需要由外部核定，不推定许可效力。"
     externalFacts := ["是否为泥炭沼泽湿地、是否开采泥炭、是否开采地下水及是否具备合法依据、是否向外排放蓄水、是否因防灾减灾需要。"] },
   fun wetland minePeat groundwater groundwaterAuthorized discharge disasterRelief =>
     (FactStatus.and wetland
        (FactStatus.or minePeat
          (FactStatus.and groundwater (FactStatus.not groundwaterAuthorized))),
      FactStatus.and (FactStatus.and wetland discharge)
        (FactStatus.not disasterRelief))⟩

theorem peat_swamp_iff (wetland minePeat groundwater groundwaterAuthorized discharge
    disasterRelief : FactStatus) :
    let r := peatSwamp.expected wetland minePeat groundwater groundwaterAuthorized
      discharge disasterRelief
    (r.1 = .established ↔ wetland = .established ∧
      (minePeat = .established ∨
        (groundwater = .established ∧ groundwaterAuthorized = .negated))) ∧
    (r.2 = .established ↔ wetland = .established ∧ discharge = .established ∧
      disasterRelief = .negated) := by
  simp [peatSwamp, FactStatus.and_eq_established_iff, or_eq_established_iff,
    not_eq_established_iff, and_assoc]

/-! ## 第732条第2款 · 水鸟栖息地禁止与观鸟等活动安全距离 -/

/-- 第732条第2款明列的四项水鸟栖息地活动；“等危及水鸟生存、繁衍的活动”
作为开放兜底另行输入，不冒充第五个明列项。 -/
@[legal_model, legal_action] inductive BirdHarm where
  | fishing | benthos | eggs | nest
  deriving DecidableEq

@[legal_model] def birdHarms : LegalModel (List BirdHarm) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 732 "2"
        "禁止在以水鸟为保护对象的自然保护地及其他重要栖息地从事捕鱼、挖捕底栖生物、捡拾鸟蛋、破坏鸟巢等危及水鸟生存、繁衍的活动。开展观鸟、科学研究以及科普活动等应当保持安全距离，避免影响鸟类正常觅食和繁殖。"
     methods := [.literal]
     conclusion := "捕鱼、挖捕底栖生物、捡拾鸟蛋、破坏鸟巢为明列活动，等危及水鸟生存、繁衍的活动为开放兜底；两类栖息地包括以水鸟为保护对象的自然保护地及其他重要栖息地。"
     scopeNote := "不把等字兜底当作封闭清单；其他重要栖息地和危及水鸟生存、繁衍的评价需外部核定。"
     externalFacts := ["栖息地是否属于两类法定范围、各明列活动发生情况、其他危及活动的兜底认定。"] },
   [.fishing, .benthos, .eggs, .nest]⟩

@[legal_model] def birdHarmTerms : LegalModel.EnumerationMapping birdHarms where
  entries := [("捕鱼", [.fishing]), ("挖捕底栖生物", [.benthos]),
              ("捡拾鸟蛋", [.eggs]), ("破坏鸟巢", [.nest])]
  termsPresent := by decide
  distinctTerms := by decide
  distinctValues := by decide
  complete := by decide

@[legal_model] def birdHarmActions :
    LegalModel (BirdHarm → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 732 "2"
        "禁止在以水鸟为保护对象的自然保护地及其他重要栖息地从事捕鱼、挖捕底栖生物、捡拾鸟蛋、破坏鸟巢等危及水鸟生存、繁衍的活动。开展观鸟、科学研究以及科普活动等应当保持安全距离，避免影响鸟类正常觅食和繁殖。"
     methods := [.literal]
     conclusion := "四项明列活动均为主体实施的危害水鸟栖息活动，统一映射到共享概念 conduct。"
     scopeNote := "共享 conduct 不表示各项同义，不决定兜底范围或安全距离。" },
   fun _ => [.conduct]⟩

/-- 第732条第2款前句水鸟栖息地禁止。`perSe` 为真表示明列四项行为本身
落入“危及水鸟生存、繁衍的活动”，为假表示须另行证明危及。两种读法并列保留，
未指定优先；`residual` 为明列四项之外的开放兜底活动，`endangering` 为该次活动
危及水鸟生存、繁衍的评价。输出为是否成立本条禁止。 -/
@[legal_model] def birdHabitat :
    LegalModel (Bool → FactStatus → (BirdHarm → FactStatus) → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 732 "2"
        "禁止在以水鸟为保护对象的自然保护地及其他重要栖息地从事捕鱼、挖捕底栖生物、捡拾鸟蛋、破坏鸟巢等危及水鸟生存、繁衍的活动。开展观鸟、科学研究以及科普活动等应当保持安全距离，避免影响鸟类正常觅食和繁殖。"
     methods := [.literal]
     conclusion := "在两类栖息地从事明列活动或开放兜底活动即受禁止；是否要求就明列四项另行证明危及水鸟生存、繁衍存在两种读法，以 perSe 并列。"
     scopeNote := "不选定解释读法，两种读法均保留待法学复核；其他重要栖息地、危及评价与兜底活动由外部核定。"
     externalFacts := ["栖息地类别、各明列活动是否发生、兜底活动是否发生、该活动是否危及水鸟生存和繁衍。"] },
   fun perSe habitat occurred residual endangering =>
     let named := birdHarms.expected.foldr
       (fun k acc => FactStatus.or (occurred k) acc) .negated
     let result := if perSe then
       FactStatus.or named (FactStatus.and residual endangering)
     else
       FactStatus.and (FactStatus.or named residual) endangering
     FactStatus.and habitat result⟩

theorem bird_habitat_iff (perSe : Bool) (habitat : FactStatus)
    (occurred : BirdHarm → FactStatus) (residual endangering : FactStatus) :
    birdHabitat.expected perSe habitat occurred residual endangering = .established ↔
      habitat = .established ∧
      (if perSe then
        occurred .fishing = .established ∨ occurred .benthos = .established ∨
        occurred .eggs = .established ∨ occurred .nest = .established ∨
        (residual = .established ∧ endangering = .established)
       else
        (occurred .fishing = .established ∨ occurred .benthos = .established ∨
         occurred .eggs = .established ∨ occurred .nest = .established ∨
         residual = .established) ∧ endangering = .established) := by
  cases perSe <;> simp [birdHabitat, birdHarms, FactStatus.and_eq_established_iff,
    or_eq_established_iff, or_assoc]

/-- 同一捕鱼场景下两种读法分歧：明列行为是否须另证危及由法学复核决定。 -/
theorem bird_habitat_readings_diverge :
    birdHabitat.expected true .established
      (fun k => if k = .fishing then .established else .negated)
      .negated .negated = .established ∧
    birdHabitat.expected false .established
      (fun k => if k = .fishing then .established else .negated)
      .negated .negated = .negated := by
  simp [birdHabitat, birdHarms, FactStatus.and, FactStatus.or]

/-- 第732条第2款后句观鸟、科学研究及科普活动等的安全距离与避免影响义务。
输入为：开展相关活动、保持安全距离、未影响鸟类正常觅食、未影响鸟类正常繁殖。
输出为是否违反该义务。 -/
@[legal_model] def birdWatching :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 732 "2"
        "禁止在以水鸟为保护对象的自然保护地及其他重要栖息地从事捕鱼、挖捕底栖生物、捡拾鸟蛋、破坏鸟巢等危及水鸟生存、繁衍的活动。开展观鸟、科学研究以及科普活动等应当保持安全距离，避免影响鸟类正常觅食和繁殖。"
     methods := [.literal]
     conclusion := "开展观鸟、科学研究、科普等活动等，须同时保持安全距离并避免影响鸟类正常觅食和繁殖；任一要求未达即构成本句义务违反。"
     scopeNote := "活动范围中的等保持开放；安全距离的具体数值、避免影响的认定标准由外部核定，不自行设定米数或阈值。"
     externalFacts := ["是否开展相关活动、是否保持安全距离、是否影响鸟类正常觅食、是否影响鸟类正常繁殖。"] },
   fun activity safeDistance noForagingImpact noBreedingImpact =>
     FactStatus.and activity
       (FactStatus.not
         (FactStatus.and (FactStatus.and safeDistance noForagingImpact)
           noBreedingImpact))⟩

theorem bird_watching_breach_iff (activity safeDistance noForagingImpact
    noBreedingImpact : FactStatus) :
    birdWatching.expected activity safeDistance noForagingImpact noBreedingImpact =
      .established ↔
      activity = .established ∧
      (safeDistance = .negated ∨ noForagingImpact = .negated ∨
       noBreedingImpact = .negated) := by
  simp [birdWatching, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, or_assoc]

/-- 安全距离未核定时，不能仅凭其余要求满足确认违反。 -/
theorem bird_watching_pending :
    birdWatching.expected .established .undetermined .established .established =
      .undetermined := by
  simp [birdWatching, FactStatus.and, FactStatus.not]

end CnLaw.Semantics.Ecology.EcologicalCode.WetlandProtection
