import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense

/-!
# 《最高人民法院关于审理未成年人刑事案件具体应用法律若干问题的解释》（法释〔2006〕1号）形式化模型

主法源：《最高人民法院关于审理未成年人刑事案件具体应用法律若干问题的解释》
（`法释〔2006〕1号`，2005年12月12日最高人民法院审判委员会第1373次会议通过，
2006年1月11日公布，2006年1月23日起施行，待登记键 `fashi_2006_1`）。
关联主法：《中华人民共和国刑法》（`cn_08_001`，2024-03-01 施行）第17条、第37条、第72条、
第236条第2款、第237条、第269条；桥接仓库现成模块 `PersonalRightsAndSelfDefense`。

阅读与核验导航：
1. **第1至4条（适用范围、公历周岁“生日次日起算”、年龄存疑双向推定）**：
   精确刻画 `14 ≤ age < 18` 案件边界、公历年月日 `(year, month, day)` 周岁起算规则
   （周岁生日当日尚未满该周岁，次日起算满该周岁），以及“无法查明推定未达龄 / 确已达龄但生日不明仍认定达龄”的双向举证规则。
2. **第5条与第10条（14至16周岁相对责任年龄边界与转化抢劫限制）**：
   按《刑法》第17条第2款明列8类行为（故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投毒/投放危险物质），
   注明《刑法修正案（十一）》（2021-03-01 施行）新增第17条第3款12至14周岁核准追诉条款属后续修法增量、不在2006年解释字面范围内；
   同时刻画第10条14至16周岁盗窃/诈骗/抢夺当场使用暴力不转化抢劫罪、16至18周岁情节轻微可不以抢劫罪定罪处罚。
3. **第6条“两小无猜”近龄性行为出罪条款 × 《刑法》第236条第2款跨法张力定理**：
   逐字建模第6条“已满十四周岁不满十六周岁的人偶尔与幼女发生性行为，情节轻微、未造成严重后果的，不认为是犯罪”，
   证明两项核心规范张力：
   - **16周岁单日断崖定理**：其余全部事实相同（偶发、情节轻微、无严重后果），仅因跨过16周岁生日次日，
     第6条出罪门禁由 `.established` 翻转为 `.negated`，直接落入主干 `PersonalRightsAndSelfDefense` 第236条第2款强奸论从重档；
   - **文义性别/罪名不对称定理**：第6条字面限定“与幼女发生性行为”，不直接涵盖非性交的猥亵儿童（第237条）或男童被害情形。
4. **第7、8、9条（校园轻微强拿硬要、寻衅滋事与盗窃轻微出罪）**：
   区分14至16周岁与16至18周岁轻微强拿硬要的出罪力度，以及16至18周岁盗窃未超过三次、如实供述并积极退赃叠加三类情形可不出罪规则。
5. **第12、13、15、16、17条（跨龄追责切分、无期徒刑限制、罚金500元底线、应当缓刑与应当免刑）**：
   罚金金额统一以人民币整数分（`Nat`，500元 = `50_000` 分）零浮点表示；三值事实 `FactStatus` 全程保留 `.undetermined`。

模型边界：本模块忠实刻画 `法释〔2006〕1号` 原文规则，不替代司法机关对“情节轻微”“严重后果”“如实供述”“确实不致再危害社会”等个案裁量；
闰年2月29日出生之公历次日换算交由外部历法工具核定；`scopeNote` 显式区分2006年原文与2021年《刑法修正案（十一）》后续增订。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.JuvenileCriminalCasesInterp

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense

@[legal_auxiliary "《最高人民法院关于审理未成年人刑事案件具体应用法律若干问题的解释》（法释〔2006〕1号，2006-01-23施行）待登记法源构造辅助"]
private def fashi2006_1Provision (article : Nat) (paragraph : String) : Provision :=
  ⟨.pending "fashi_2006_1" "最高人民法院关于审理未成年人刑事案件具体应用法律若干问题的解释",
   "2006-01-23", .ordinary article, paragraph⟩

@[legal_auxiliary "公历年月日三元组，仅用于第2条周岁生日次日起算精确比较"]
structure CalendarDate where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

/-! ## 一、第1至4条：适用年龄范围、周岁生日次日起算与年龄存疑双向规则 -/

/-- 第2条：按公历年月日计算，在目标周岁生日的第二天起算满该周岁。
当 `checkDate.year > birthDate.year + targetYears` 时已满；等于时须满足 `(month, day)` 严格晚于生日月日。 -/
@[legal_model] def reachedFullAge : LegalModel (CalendarDate → CalendarDate → Nat → Bool) :=
  ⟨{ source := ⟨fashi2006_1Provision 2 "1",
       "刑法第十七条规定的“周岁”，按照公历的年、月、日计算，从周岁生日的第二天起算。"⟩
     methods := [.literal]
     conclusion := "公历周岁自周岁生日第二天起算：生日当日尚未满该周岁，生日次日始满该周岁。"
     scopeNote := "输入须为合法公历日期且 `birthDate` 不晚于 `checkDate`；闰年2月29日出生者在平年对应的生日认定交由外部历法核定。"
     externalFacts := ["被告人公历出生年月日与实施被指控犯罪的公历年月日。"] },
   fun birthDate checkDate targetYears =>
     let annivYear := birthDate.year + targetYears
     if checkDate.year > annivYear then true
     else if checkDate.year < annivYear then false
     else if checkDate.month > birthDate.month then true
     else if checkDate.month < birthDate.month then false
     else decide (checkDate.day > birthDate.day)⟩

theorem reachedFullAge_anchor :
    reachedFullAge.provision.article = .ordinary 2 ∧
    reachedFullAge.provision.paragraph = "1" := ⟨rfl, rfl⟩

theorem art2_birthday_vs_next_day_boundaries :
    reachedFullAge.expected ⟨2010, 5, 10⟩ ⟨2024, 5, 10⟩ 14 = false ∧
    reachedFullAge.expected ⟨2010, 5, 10⟩ ⟨2024, 5, 11⟩ 14 = true ∧
    reachedFullAge.expected ⟨2010, 5, 10⟩ ⟨2026, 5, 10⟩ 16 = false ∧
    reachedFullAge.expected ⟨2010, 5, 10⟩ ⟨2026, 5, 11⟩ 16 = true ∧
    reachedFullAge.expected ⟨2010, 5, 10⟩ ⟨2028, 5, 10⟩ 18 = false ∧
    reachedFullAge.expected ⟨2010, 5, 10⟩ ⟨2028, 5, 11⟩ 18 = true := by
  decide

theorem reachedFullAge_year_month_exact (b c : CalendarDate) (n : Nat) :
    reachedFullAge.expected b c n = true ↔
      b.year + n < c.year ∨
      (b.year + n = c.year ∧ b.month < c.month) ∨
      (b.year + n = c.year ∧ b.month = c.month ∧ b.day < c.day) := by
  unfold reachedFullAge
  simp only
  by_cases hy1 : c.year > b.year + n <;>
    by_cases hy2 : c.year < b.year + n <;>
    by_cases hm1 : c.month > b.month <;>
    by_cases hm2 : c.month < b.month <;>
    by_cases hd : c.day > b.day <;>
    simp [hy1, hy2, hm1, hm2, hd] <;> omega

/-- 第1条：未成年人刑事案件指被告人实施被指控犯罪时已满14周岁不满18周岁的案件。 -/
@[legal_model] def isJuvenileCriminalCase : LegalModel (Nat → Bool) :=
  ⟨{ source := ⟨fashi2006_1Provision 1 "1",
       "本解释所称未成年人刑事案件，是指被告人实施被指控的犯罪时已满十四周岁不满十八周岁的案件。"⟩
     methods := [.literal]
     conclusion := "被告人实施被指控犯罪时实足周岁满足 14 ≤ age < 18 的，属本解释所称未成年人刑事案件。"
     scopeNote := "《刑法修正案（十一）》自2021年3月1日起新增第17条第3款已满12不满14周岁核准追诉情形，不在本2006年解释字面范围内。"
     externalFacts := ["被告人实施被指控犯罪时的实足周岁。"] },
   fun ageYears => decide (14 ≤ ageYears ∧ ageYears < 18)⟩

theorem isJuvenileCriminalCase_anchor_and_edges :
    isJuvenileCriminalCase.provision.article = .ordinary 1 ∧
    isJuvenileCriminalCase.provision.paragraph = "1" ∧
    isJuvenileCriminalCase.expected 13 = false ∧
    isJuvenileCriminalCase.expected 14 = true ∧
    isJuvenileCriminalCase.expected 17 = true ∧
    isJuvenileCriminalCase.expected 18 = false := by
  decide

/-- 第4条：年龄证据存疑时的双向推定规则。 -/
@[legal_model, legal_non_action] inductive AgeProofState where
  | insufficientAndUnascertainable
  | sufficientAgeExactDateUnknown
  | sufficientExactDateKnown
  deriving DecidableEq, Repr

@[legal_model] def art4AgeProofStates : LegalModel (List AgeProofState) :=
  ⟨{ source := ⟨fashi2006_1Provision 4 "1",
       "对于没有充分证据证明被告人实施被指控的犯罪时已经达到法定刑事责任年龄且确实无法查明的，应当推定其没有达到相应法定刑事责任年龄。"⟩
     supporting := [
       ⟨⟨fashi2006_1Provision 4 "2",
         "相关证据足以证明被告人实施被指控的犯罪时已经达到法定刑事责任年龄，但是无法准确查明被告人具体出生日期的，应当认定其达到相应法定刑事责任年龄。"⟩,
        .relatedProvision, "第4条第2款规定确已达龄但无法准确查明具体出生日期时仍认定达龄。"⟩]
     methods := [.literal]
     conclusion := "第4条区分无法查明推定未达龄、达龄明确但具体出生日期不明仍认定达龄，以及证据充分且出生日期查明三类证明状态。"
     scopeNote := "证据是否充分及是否确实无法查明属外部证据审查结论。" },
   [.insufficientAndUnascertainable, .sufficientAgeExactDateUnknown, .sufficientExactDateKnown]⟩

@[legal_model] def art4AgeProofStateTerms : LegalModel.EnumerationMapping art4AgeProofStates :=
  { entries := [
      ("确实无法查明", [.insufficientAndUnascertainable]),
      ("无法准确查明被告人具体出生日期", [.sufficientAgeExactDateUnknown]),
      ("已经达到法定刑事责任年龄", [.sufficientExactDateKnown])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art4DeterminesReachedAge : LegalModel (AgeProofState → Bool → FactStatus) :=
  ⟨{ source := art4AgeProofStates.reading.source
     supporting := art4AgeProofStates.reading.supporting
     methods := [.literal]
     conclusion := "确实无法查明时推定未达到相应法定刑事责任年龄（.negated）；虽不知具体出生日期但相关证据足以证明达龄时仍认定达龄（.established）；日期已查明时依实际比较结果确定。"
     scopeNote := "仅处理刑事责任年龄达标认定，不替代具体罪名其他构成要件审查。" },
   fun state computedReached =>
     match state with
     | .insufficientAndUnascertainable => .negated
     | .sufficientAgeExactDateUnknown => .established
     | .sufficientExactDateKnown => FactStatus.ofBool computedReached⟩

theorem art4_anchor_and_cases :
    art4AgeProofStates.provision.article = .ordinary 4 ∧
    art4DeterminesReachedAge.provision.article = .ordinary 4 ∧
    art4DeterminesReachedAge.expected .insufficientAndUnascertainable true = .negated ∧
    art4DeterminesReachedAge.expected .sufficientAgeExactDateUnknown false = .established ∧
    art4DeterminesReachedAge.expected .sufficientExactDateKnown true = .established ∧
    art4DeterminesReachedAge.expected .sufficientExactDateKnown false = .negated := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 二、第5条与第10条：14至16周岁相对刑事责任年龄8类罪与转化抢劫限制 -/

/-- 第5条援引《刑法》第17条第2款之8类法定犯罪类型（14至16周岁负刑事责任范围）。 -/
@[legal_model, legal_non_action] inductive Art17Para2Offence where
  | intentionalHomicide
  | intentionalInjurySeriousOrDeath
  | rape
  | robbery
  | drugTrafficking
  | arson
  | explosion
  | poisoningOrDangerousSubstance
  deriving DecidableEq, Repr

@[legal_model] def art17Para2Offences : LegalModel (List Art17Para2Offence) :=
  ⟨{ source := .inEdition ⟨"cn_08_001", "2024-03-01"⟩ 17 "2"
       "已满十四周岁不满十六周岁的人，犯故意杀人、故意伤害致人重伤或者死亡、强奸、抢劫、贩卖毒品、放火、爆炸、投放危险物质罪的，应当负刑事责任。"
     supporting := [
       ⟨⟨fashi2006_1Provision 5 "1",
         "已满十四周岁不满十六周岁的人实施刑法第十七条第二款规定以外的行为，如果同时触犯了刑法第十七条第二款规定的，应当依照刑法第十七条第二款的规定确定罪名，定罪处罚。"⟩,
        .companionNorm, "《法释〔2006〕1号》第5条援引《刑法》第17条第2款8类罪名。"⟩]
     methods := [.literal, .systematic]
     conclusion := "14至16周岁行为人仅就《刑法》第17条第2款明列的8类犯罪负刑事责任；其他行为仅在同时触犯该8类规定时按对应罪名追责。"
     scopeNote := "不含2021年《刑法修正案（十一）》新增的第17条第3款12至14周岁核准追诉条款，仅刻画14至16周岁相对刑事责任范围。" },
   [.intentionalHomicide, .intentionalInjurySeriousOrDeath, .rape, .robbery,
    .drugTrafficking, .arson, .explosion, .poisoningOrDangerousSubstance]⟩

@[legal_model] def art17Para2OffenceTerms : LegalModel.EnumerationMapping art17Para2Offences :=
  { entries := [
      ("故意杀人", [.intentionalHomicide]),
      ("致人重伤或者死亡", [.intentionalInjurySeriousOrDeath]),
      ("强奸", [.rape]),
      ("抢劫", [.robbery]),
      ("贩卖毒品", [.drugTrafficking]),
      ("放火", [.arson]),
      ("爆炸", [.explosion]),
      ("投放危险物质", [.poisoningOrDangerousSubstance])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第5条：14至16周岁行为人是否按《刑法》第17条第2款负刑事责任。 -/
@[legal_model] def art5LiableAge14To16 :
    LegalModel (Nat → Option Art17Para2Offence → FactStatus) :=
  ⟨{ source := ⟨fashi2006_1Provision 5 "1",
       "已满十四周岁不满十六周岁的人实施刑法第十七条第二款规定以外的行为，如果同时触犯了刑法第十七条第二款规定的，应当依照刑法第十七条第二款的规定确定罪名，定罪处罚。"⟩
     supporting := art17Para2Offences.reading.supporting
     methods := [.literal, .systematic]
     conclusion := "在14≤age<16区间内，同时触犯第17条第2款8类罪名之一者负刑事责任；未触犯8类罪名者（如一般强制猥亵、一般猥亵儿童、未致重伤死亡之伤害等）不负该款刑责。"
     scopeNote := "若存在第6条“两小无猜”等出罪条款，另按第6条独立排除犯罪成立。"
     externalFacts := ["行为人实足周岁与是否同时触犯8类法定罪名之一。"] },
   fun ageYears touched =>
     if 14 ≤ ageYears ∧ ageYears < 16 then
       match touched with
       | some _ => .established
       | none => .negated
     else .undetermined⟩

theorem art5_anchor_and_iff (age : Nat) (touched : Option Art17Para2Offence) :
    art5LiableAge14To16.provision.article = .ordinary 5 ∧
    art17Para2Offences.provision.article = .ordinary 17 ∧
    art17Para2Offences.expected.length = 8 ∧
    (art5LiableAge14To16.expected age touched = .established ↔
      14 ≤ age ∧ age < 16 ∧ ∃ o, touched = some o) ∧
    (art5LiableAge14To16.expected age touched = .negated ↔
      14 ≤ age ∧ age < 16 ∧ touched = none) := by
  refine ⟨rfl, rfl, by decide, ?_, ?_⟩
  · unfold art5LiableAge14To16
    by_cases h : 14 ≤ age ∧ age < 16
    · cases touched <;> simp [h]
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h
  · unfold art5LiableAge14To16
    by_cases h : 14 ≤ age ∧ age < 16
    · cases touched <;> simp [h]
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro h1 h2; exact absurd ⟨h1, h2⟩ h

theorem art5_undetermined_outside_14_16 :
    art5LiableAge14To16.expected 16 (some .rape) = .undetermined ∧
    art5LiableAge14To16.expected 15 (some .rape) = .established ∧
    art5LiableAge14To16.expected 15 none = .negated := by
  decide

/-- 第10条：转化抢劫罪年龄界分结果。 -/
@[legal_auxiliary "第10条两款转化抢劫年龄界分结果输出分类，非单一法条封闭枚举"] inductive Art10ConversionOutcome where
  | noConversionNotSevere
  | intentionalInjury234
  | intentionalHomicide232
  | robberyArt269
  | mayExemptRobberyMinor
  deriving DecidableEq, Repr

@[legal_model] def art10EvaluateConversion :
    LegalModel (Nat → Bool → Bool → Bool → Option Art10ConversionOutcome) :=
  ⟨{ source := ⟨fashi2006_1Provision 10 "1",
       "已满十四周岁不满十六周岁的人盗窃、诈骗、抢夺他人财物，为窝藏赃物、抗拒抓捕或者毁灭罪证，当场使用暴力，故意伤害致人重伤或者死亡，或者故意杀人的，应当分别以故意伤害罪或者故意杀人罪定罪处罚。"⟩
     supporting := [
       ⟨⟨fashi2006_1Provision 10 "2",
         "已满十六周岁不满十八周岁的人犯盗窃、诈骗、抢夺罪，为窝藏赃物、抗拒抓捕或者毁灭罪证而当场使用暴力或者以暴力相威胁的，应当依照刑法第二百六十九条的规定定罪处罚；情节轻微的，可不以抢劫罪定罪处罚。"⟩,
        .relatedProvision, "第10条第2款规定16至18周岁适用第269条转化抢劫及轻微例外。"⟩]
     methods := [.literal]
     conclusion := "14至16周岁盗窃/诈骗/抢夺当场使用暴力不转化为抢劫罪，仅在故意伤害致重伤死亡或故意杀人时分别按故意伤害罪或故意杀人罪追责；16至18周岁原则适用第269条，情节轻微可不以抢劫罪论处；超出14至18周岁返回 none。"
     scopeNote := "假设已成立第10条所称盗窃、诈骗、抢夺及当场使用暴力或暴力威胁前置条件。" },
   fun ageYears causedSeriousInjuryOrDeath killedIntentionally minorPlot =>
     if 14 ≤ ageYears ∧ ageYears < 16 then
       if killedIntentionally then some .intentionalHomicide232
       else if causedSeriousInjuryOrDeath then some .intentionalInjury234
       else some .noConversionNotSevere
     else if 16 ≤ ageYears ∧ ageYears < 18 then
       if minorPlot then some .mayExemptRobberyMinor
       else some .robberyArt269
     else none⟩

theorem art10_anchor_and_exact_branches :
    art10EvaluateConversion.provision.article = .ordinary 10 ∧
    art10EvaluateConversion.expected 13 false false false = none ∧
    art10EvaluateConversion.expected 14 false false false = some .noConversionNotSevere ∧
    art10EvaluateConversion.expected 15 false false false = some .noConversionNotSevere ∧
    art10EvaluateConversion.expected 15 true false false = some .intentionalInjury234 ∧
    art10EvaluateConversion.expected 15 false true false = some .intentionalHomicide232 ∧
    art10EvaluateConversion.expected 16 false false false = some .robberyArt269 ∧
    art10EvaluateConversion.expected 16 false false true = some .mayExemptRobberyMinor ∧
    art10EvaluateConversion.expected 18 false false false = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 三、第6条“两小无猜”近龄出罪条款 × 《刑法》第236条第2款跨法张力定理 -/

/-- 第6条输入事实：行为人公历出生日期、行为日、是否偶发与幼女发生性行为、情节轻微、未造成严重后果，以及是否属非性交猥亵/男童被害等第6条字面未覆盖情形。 -/
@[legal_model] structure Art6CloseAgeFacts where
  actorBirthDate : CalendarDate
  actDate : CalendarDate
  victimIsGirlUnder14 : FactStatus
  isSexualIntercourseWithGirl : FactStatus
  isOccasional : FactStatus
  minorCircumstances : FactStatus
  noSeriousConsequence : FactStatus
  deriving DecidableEq, Repr

/-- 第6条：“已满十四周岁不满十六周岁的人偶尔与幼女发生性行为，情节轻微、未造成严重后果的，不认为是犯罪。” -/
@[legal_model] def art6CloseAgeSexExemption :
    LegalModel (Art6CloseAgeFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2006_1Provision 6 "1",
       "已满十四周岁不满十六周岁的人偶尔与幼女发生性行为，情节轻微、未造成严重后果的，不认为是犯罪。"⟩
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ 236 "2"
         "奸淫不满十四周岁的幼女的，以强奸论，从重处罚。",
        .relatedProvision, "第236条第2款不满14周岁幼女保护一般条款，衔接主干 PersonalRightsAndSelfDefense。"⟩,
       ⟨⟨fashi2006_1Provision 2 "1",
         "刑法第十七条规定的“周岁”，按照公历的年、月、日计算，从周岁生日的第二天起算。"⟩,
        .companionNorm, "结合第2条精确确定14周岁与16周岁生日次日分界。"⟩]
     methods := [.literal, .systematic]
     conclusion := "唯有行为人已满14周岁且不满16周岁、对象为不满14周岁幼女且发生性行为、属偶发、情节轻微且未造成严重后果时，第6条不认为是犯罪（.established）；任一要件明确否定即不适用第6条（.negated）；未决要件传递 .undetermined。"
     scopeNote := "第6条字面仅针对“与幼女发生性行为”，不直接涵盖非性交猥亵儿童（第237条）或被害人为男童的情形；是否属“偶尔”“情节轻微”“未造成严重后果”属外部事实核定。"
     externalFacts := ["双方出生年月日与行为日、是否偶发、是否情节轻微、是否造成严重后果。"] },
   fun f =>
     let ageOk := FactStatus.ofBool
       (reachedFullAge.expected f.actorBirthDate f.actDate 14 &&
        !reachedFullAge.expected f.actorBirthDate f.actDate 16)
     FactStatus.all
       [ageOk, f.victimIsGirlUnder14, f.isSexualIntercourseWithGirl,
        f.isOccasional, f.minorCircumstances, f.noSeriousConsequence]⟩

theorem art6_anchor :
    art6CloseAgeSexExemption.provision.article = .ordinary 6 ∧
    art6CloseAgeSexExemption.provision.paragraph = "1" := ⟨rfl, rfl⟩

theorem art6_established_iff (f : Art6CloseAgeFacts) :
    art6CloseAgeSexExemption.expected f = .established ↔
      reachedFullAge.expected f.actorBirthDate f.actDate 14 = true ∧
      reachedFullAge.expected f.actorBirthDate f.actDate 16 = false ∧
      f.victimIsGirlUnder14 = .established ∧
      f.isSexualIntercourseWithGirl = .established ∧
      f.isOccasional = .established ∧
      f.minorCircumstances = .established ∧
      f.noSeriousConsequence = .established := by
  unfold art6CloseAgeSexExemption
  simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]
  cases h1 : reachedFullAge.expected f.actorBirthDate f.actDate 14 <;>
    cases h2 : reachedFullAge.expected f.actorBirthDate f.actDate 16 <;>
    simp [FactStatus.ofBool]

theorem art6_negated_iff (f : Art6CloseAgeFacts) :
    art6CloseAgeSexExemption.expected f = .negated ↔
      reachedFullAge.expected f.actorBirthDate f.actDate 14 = false ∨
      reachedFullAge.expected f.actorBirthDate f.actDate 16 = true ∨
      f.victimIsGirlUnder14 = .negated ∨
      f.isSexualIntercourseWithGirl = .negated ∨
      f.isOccasional = .negated ∨
      f.minorCircumstances = .negated ∨
      f.noSeriousConsequence = .negated := by
  unfold art6CloseAgeSexExemption
  simp only [FactStatus.all, FactStatus.and_eq_negated_iff]
  cases h1 : reachedFullAge.expected f.actorBirthDate f.actDate 14 <;>
    cases h2 : reachedFullAge.expected f.actorBirthDate f.actDate 16 <;>
    simp [FactStatus.ofBool]

theorem art6_undetermined_witness :
    art6CloseAgeSexExemption.expected
      ⟨⟨2011, 5, 10⟩, ⟨2026, 5, 10⟩, .established, .established,
       .undetermined, .established, .established⟩ = .undetermined := by
  decide

/-- 核心学术发现定理 1（16周岁单日断崖 × 主干 `PersonalRightsAndSelfDefense` 第236条第2款桥接）：
同一对少年（行为人 2010-05-10 出生），其余全部要件完全相同（偶发、情节轻微、无严重后果）：
- 在 2026-05-10（16周岁生日当日），依第2条尚未满16周岁，第6条返回 `.established`（不认为是犯罪）；
- 仅隔一天到 2026-05-11（16周岁生日次日），依第2条已满16周岁，第6条瞬间翻转为 `.negated`，
  并且被害幼女（如12周岁）在主干 `classifySexualOffenceAgeBand` 下恒落入 `.tenToUnderFourteenChild`（以强奸论且从重处罚）。 -/
theorem art6_sixteen_year_single_day_cliff_bridge :
    let onBirthday : Art6CloseAgeFacts :=
      ⟨⟨2010, 5, 10⟩, ⟨2026, 5, 10⟩, .established, .established,
       .established, .established, .established⟩
    let nextDay : Art6CloseAgeFacts :=
      ⟨⟨2010, 5, 10⟩, ⟨2026, 5, 11⟩, .established, .established,
       .established, .established, .established⟩
    art6CloseAgeSexExemption.expected onBirthday = .established ∧
    art6CloseAgeSexExemption.expected nextDay = .negated ∧
    classifySexualOffenceAgeBand.expected 12 = .tenToUnderFourteenChild ∧
    classifySexualOffenceAgeBand.expected 13 = .tenToUnderFourteenChild ∧
    (∃ disp,
      evaluateArt236And236_1SexualAssault.expected
        ⟨.established, .established, 12, .negated, none, .negated,
         false, false, false, false, false, false, false⟩ = some disp ∧
      disp.route = .art236RapeOrChildRape ∧
      disp.band.mandatoryHeavierWithinTier = true) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  exact ⟨_, rfl, rfl, rfl⟩

/-- 核心学术发现定理 2（第6条文义性别与行为类型不对称）：
同样在14至16周岁、偶发、情节轻微、无严重后果下，一旦被害对象不是幼女或行为不是性交（如非性交猥亵），
第6条字面出罪直接翻转为 `.negated`。 -/
theorem art6_literal_girl_intercourse_asymmetry :
    let nonFemaleVictim : Art6CloseAgeFacts :=
      ⟨⟨2011, 5, 10⟩, ⟨2026, 5, 10⟩, .negated, .established,
       .established, .established, .established⟩
    let nonIntercourse : Art6CloseAgeFacts :=
      ⟨⟨2011, 5, 10⟩, ⟨2026, 5, 10⟩, .established, .negated,
       .established, .established, .established⟩
    art6CloseAgeSexExemption.expected nonFemaleVictim = .negated ∧
    art6CloseAgeSexExemption.expected nonIntercourse = .negated := by
  decide

/-! ## 四、第7、8、9条：校园轻微强拿硬要、寻衅滋事与盗窃轻微出罪 -/

/-- 第7条轻微强拿硬要结果的年龄分层。 -/
@[legal_auxiliary "第7条两款轻微强拿硬要结果输出分类，非单一法条封闭枚举"] inductive Art7MinorDemandOutcome where
  | notCrime
  | generallyNotCrime
  | outsideRule
  deriving DecidableEq, Repr

@[legal_model] def art7EvaluateMinorDemand :
    LegalModel (Nat → Bool → Art7MinorDemandOutcome) :=
  ⟨{ source := ⟨fashi2006_1Provision 7 "1",
       "已满十四周岁不满十六周岁的人使用轻微暴力或者威胁，强行索要其他未成年人随身携带的生活、学习用品或者钱财数量不大，且未造成被害人轻微伤以上或者不敢正常到校学习、生活等危害后果的，不认为是犯罪。"⟩
     supporting := [
       ⟨⟨fashi2006_1Provision 7 "2",
         "已满十六周岁不满十八周岁的人具有前款规定情形的，一般也不认为是犯罪。"⟩,
        .relatedProvision, "第7条第2款对16至18周岁设为“一般也不认为是犯罪”。"⟩]
     methods := [.literal]
     conclusion := "满足第7条第1款事实前提时，14至16周岁为不认为是犯罪，16至18周岁为一般也不认为是犯罪，其余情形或超出年龄段为不落入本条。"
     scopeNote := "是否“数量不大”“未造成危害后果”属外部事实核定。" },
   fun ageYears meetsMinorConditions =>
     if !meetsMinorConditions then .outsideRule
     else if 14 ≤ ageYears ∧ ageYears < 16 then .notCrime
     else if 16 ≤ ageYears ∧ ageYears < 18 then .generallyNotCrime
     else .outsideRule⟩

theorem art7_anchor_and_boundaries :
    art7EvaluateMinorDemand.provision.article = .ordinary 7 ∧
    art7EvaluateMinorDemand.expected 13 true = .outsideRule ∧
    art7EvaluateMinorDemand.expected 14 true = .notCrime ∧
    art7EvaluateMinorDemand.expected 15 true = .notCrime ∧
    art7EvaluateMinorDemand.expected 16 true = .generallyNotCrime ∧
    art7EvaluateMinorDemand.expected 15 false = .outsideRule ∧
    art7EvaluateMinorDemand.expected 18 true = .outsideRule := by
  decide

/-- 第9条第1款：16至18周岁盗窃未超过三次、如实供述并积极退赃叠加法定三类情形之一，可认定情节显著轻微危害不大。 -/
@[legal_model, legal_non_action] inductive Art9TheftMitigationFactor where
  | deafMuteOrBlind
  | secondaryOrCoerced
  | otherMinorPlot
  deriving DecidableEq, Repr

@[legal_model] def art9TheftMitigationFactors : LegalModel (List Art9TheftMitigationFactor) :=
  ⟨{ source := ⟨fashi2006_1Provision 9 "1",
       "已满十六周岁不满十八周岁的人实施盗窃行为未超过三次，盗窃数额虽已达到“数额较大”标准，但案发后能如实供述全部盗窃事实并积极退赃，且具有下列情形之一的，可以认定为“情节显著轻微危害不大”，不认为是犯罪："⟩
     supporting := [
       ⟨⟨fashi2006_1Provision 9 "1.1", "（一）系又聋又哑的人或者盲人；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨fashi2006_1Provision 9 "1.2", "（二）在共同盗窃中起次要或者辅助作用，或者被胁迫；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨fashi2006_1Provision 9 "1.3", "（三）具有其他轻微情节的。"⟩, .relatedProvision, "第3项。"⟩]
     methods := [.literal]
     conclusion := "16至18周岁盗窃不超过3次、如实供述并积极退赃且具备3类法定情形之一的，可认定不认为是犯罪。"
     scopeNote := "第9条第2款盗窃未遂/中止及第3款盗窃家庭或亲属财物另行规定；“可以”表示司法裁量权限。" },
   [.deafMuteOrBlind, .secondaryOrCoerced, .otherMinorPlot]⟩

@[legal_model] def art9TheftMitigationFactorTerms :
    LegalModel.EnumerationMapping art9TheftMitigationFactors :=
  { entries := [
      ("又聋又哑的人或者盲人", [.deafMuteOrBlind]),
      ("起次要或者辅助作用", [.secondaryOrCoerced]),
      ("其他轻微情节", [.otherMinorPlot])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art9TheftExemptionEligible :
    LegalModel (Nat → Nat → FactStatus → FactStatus → Option Art9TheftMitigationFactor → FactStatus) :=
  ⟨{ source := art9TheftMitigationFactors.reading.source
     supporting := art9TheftMitigationFactors.reading.supporting
     methods := [.literal]
     conclusion := "16≤age<18、次数≤3、如实供述全部事实、积极退赃且具备法定三项情形之一时，可认定不认为是犯罪（.established）；任一要件明确否定即不适用（.negated）。"
     scopeNote := "次数门槛为“未超过三次”，即含3次本数（`≤ 3`）；第4次即超出适用范围。" },
   fun ageYears theftCount truthfulConfession activeRefund factor =>
     let baseOk := FactStatus.ofBool (decide (16 ≤ ageYears ∧ ageYears < 18 ∧ theftCount ≤ 3))
     let factorOk := match factor with | some _ => FactStatus.established | none => .negated
     FactStatus.all [baseOk, truthfulConfession, activeRefund, factorOk]⟩

theorem art9_anchor_and_iff (age count : Nat) (conf ref : FactStatus)
    (fac : Option Art9TheftMitigationFactor) :
    art9TheftExemptionEligible.provision.article = .ordinary 9 ∧
    (art9TheftExemptionEligible.expected age count conf ref fac = .established ↔
      16 ≤ age ∧ age < 18 ∧ count ≤ 3 ∧
      conf = .established ∧ ref = .established ∧ ∃ f, fac = some f) ∧
    (art9TheftExemptionEligible.expected age count conf ref fac = .negated ↔
      ¬(16 ≤ age ∧ age < 18 ∧ count ≤ 3) ∨
      conf = .negated ∨ ref = .negated ∨ fac = none) := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold art9TheftExemptionEligible
    simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]
    by_cases h : 16 ≤ age ∧ age < 18 ∧ count ≤ 3
    · cases fac <;> simp [FactStatus.ofBool, h]
    · cases fac <;> simp only [FactStatus.ofBool, h, decide_false, reduceCtorEq, false_and,
        false_iff, not_and]
      · intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ h
      · intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ h
  · unfold art9TheftExemptionEligible
    simp only [FactStatus.all, FactStatus.and_eq_negated_iff]
    by_cases h : 16 ≤ age ∧ age < 18 ∧ count ≤ 3 <;> cases fac <;> simp [FactStatus.ofBool, h]

theorem art9_three_times_boundary_and_undetermined :
    art9TheftExemptionEligible.expected 17 3 .established .established (some .secondaryOrCoerced) = .established ∧
    art9TheftExemptionEligible.expected 17 4 .established .established (some .secondaryOrCoerced) = .negated ∧
    art9TheftExemptionEligible.expected 17 2 .undetermined .established (some .otherMinorPlot) = .undetermined := by
  decide

/-! ## 五、第15、16、17条：罚金500元底线、应当缓刑与应当免予刑事处罚 -/

/-- 第15条第2款：未成年罪犯罚金最低数额不得少于500元人民币（`50_000` 分，零浮点）。 -/
@[legal_model] def art15FineFloorFen : LegalModel Nat :=
  ⟨{ source := ⟨fashi2006_1Provision 15 "2",
       "对未成年罪犯判处罚金刑时，应当依法从轻或者减轻判处，并根据犯罪情节，综合考虑其缴纳罚金的能力，确定罚金数额。但罚金的最低数额不得少于五百元人民币。"⟩
     methods := [.literal]
     conclusion := "对未成年罪犯判处罚金刑时，最低数额不少于人民币五百元（50,000分）。"
     scopeNote := "单位以分表示（1元 = 100分）；第15条第1款“可以并处”罚金一般不判处。" },
   50_000⟩

@[legal_model] def art15FineValidFen : LegalModel (Nat → Bool) :=
  ⟨{ source := art15FineFloorFen.reading.source
     methods := [.literal]
     conclusion := "拟判罚金数额（分）满足 ≥ 50,000 时符合第15条第2款最低数额下限。"
     scopeNote := "不替代结合犯罪情节与缴纳能力的具体裁量。" },
   fun fineFen => decide (art15FineFloorFen.expected ≤ fineFen)⟩

theorem art15_anchor_and_floor_boundary :
    art15FineFloorFen.provision.article = .ordinary 15 ∧
    art15FineFloorFen.expected = 50_000 ∧
    art15FineValidFen.expected 49_999 = false ∧
    art15FineValidFen.expected 50_000 = true ∧
    (∀ f, art15FineValidFen.expected f = true ↔ 50_000 ≤ f) := by
  refine ⟨rfl, rfl, by decide, by decide, ?_⟩
  intro f
  change decide (50_000 ≤ f) = true ↔ 50_000 ≤ f
  exact decide_eq_true_iff

/-- 第16条：符合《刑法》第72条第1款、确实不致再危害社会且具3项情形之一，应当宣告缓刑。 -/
@[legal_model, legal_non_action] inductive Art16MandatoryProbationGround where
  | firstTimeOffence
  | activeRestitutionOrCompensation
  | guardianshipAndAssistanceAvailable
  deriving DecidableEq, Repr

@[legal_model] def art16MandatoryProbationGrounds :
    LegalModel (List Art16MandatoryProbationGround) :=
  ⟨{ source := ⟨fashi2006_1Provision 16 "1",
       "对未成年罪犯符合刑法第七十二条第一款规定的，可以宣告缓刑。如果同时具有下列情形之一，对其适用缓刑确实不致再危害社会的，应当宣告缓刑："⟩
     supporting := [
       ⟨⟨fashi2006_1Provision 16 "1.1", "（一） 初次犯罪；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨fashi2006_1Provision 16 "1.2", "（二） 积极退赃或赔偿被害人经济损失；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨fashi2006_1Provision 16 "1.3", "（三） 具备监护、帮教条件。"⟩, .relatedProvision, "第3项。"⟩]
     methods := [.literal]
     conclusion := "符合刑法第72条第1款且确实不致再危害社会，并具初次犯罪、积极退赃或赔偿、具备监护帮教条件之一的，应当宣告缓刑。"
     scopeNote := "不包含2011年《刑法修正案（八）》修订后第72条第1款关于未成年人“应当宣告缓刑”的交叉口径比较。" },
   [.firstTimeOffence, .activeRestitutionOrCompensation, .guardianshipAndAssistanceAvailable]⟩

@[legal_model] def art16MandatoryProbationTerms :
    LegalModel.EnumerationMapping art16MandatoryProbationGrounds :=
  { entries := [
      ("初次犯罪", [.firstTimeOffence]),
      ("积极退赃或赔偿", [.activeRestitutionOrCompensation]),
      ("具备监护、帮教条件", [.guardianshipAndAssistanceAvailable])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art16ShallGrantProbation :
    LegalModel (FactStatus → FactStatus → Option Art16MandatoryProbationGround → FactStatus) :=
  ⟨{ source := art16MandatoryProbationGrounds.reading.source
     supporting := art16MandatoryProbationGrounds.reading.supporting
     methods := [.literal]
     conclusion := "刑法第72条第1款条件成立、确实不致再危害社会成立且具第16条三项情形之一时，应当宣告缓刑。"
     scopeNote := "任一前提明确否定即不触发应当缓刑（不排除一般裁量缓刑）。" },
   fun art72Ok noFurtherHarm ground =>
     let gOk := match ground with | some _ => FactStatus.established | none => .negated
     FactStatus.all [art72Ok, noFurtherHarm, gOk]⟩

theorem art16_anchor_and_iff (a72 noHarm : FactStatus) (g : Option Art16MandatoryProbationGround) :
    art16ShallGrantProbation.provision.article = .ordinary 16 ∧
    (art16ShallGrantProbation.expected a72 noHarm g = .established ↔
      a72 = .established ∧ noHarm = .established ∧ ∃ x, g = some x) ∧
    (art16ShallGrantProbation.expected a72 noHarm g = .negated ↔
      a72 = .negated ∨ noHarm = .negated ∨ g = none) := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold art16ShallGrantProbation
    simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]
    cases g <;> simp
  · unfold art16ShallGrantProbation
    simp only [FactStatus.all, FactStatus.and_eq_negated_iff]
    cases g <;> simp

theorem art16_undetermined_witness :
    art16ShallGrantProbation.expected .established .undetermined (some .firstTimeOffence) = .undetermined := by
  decide

/-- 第17条：可能被判处拘役、三年以下有期徒刑，悔罪表现好且具6项情形之一，应当免予刑事处罚。 -/
@[legal_model, legal_non_action] inductive Art17ExemptionGround where
  | deafMuteOrBlind
  | excessiveDefenseOrNecessity
  | preparationDiscontinuanceAttempt
  | accompliceOrCoerced
  | surrenderOrMerit
  | otherMinorNoPenaltyNeeded
  deriving DecidableEq, Repr

@[legal_model] def art17ExemptionGrounds : LegalModel (List Art17ExemptionGround) :=
  ⟨{ source := ⟨fashi2006_1Provision 17 "1",
       "未成年罪犯根据其所犯罪行，可能被判处拘役、三年以下有期徒刑，如果悔罪表现好，并具有下列情形之一的，应当依照刑法第三十七条的规定免予刑事处罚："⟩
     supporting := [
       ⟨⟨fashi2006_1Provision 17 "1.1", "（一） 系又聋又哑的人或者盲人；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨fashi2006_1Provision 17 "1.2", "（二） 防卫过当或者避险过当；"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨fashi2006_1Provision 17 "1.3", "（三） 犯罪预备、中止或者未遂；"⟩, .relatedProvision, "第3项。"⟩,
       ⟨⟨fashi2006_1Provision 17 "1.4", "（四）共同犯罪中从犯、胁从犯；"⟩, .relatedProvision, "第4项。"⟩,
       ⟨⟨fashi2006_1Provision 17 "1.5", "（五）犯罪后自首或者有立功表现；"⟩, .relatedProvision, "第5项。"⟩,
       ⟨⟨fashi2006_1Provision 17 "1.6", "(六) 其他犯罪情节轻微不需要判处刑罚的。"⟩, .relatedProvision, "第6项。"⟩]
     methods := [.literal]
     conclusion := "可能判处拘役或3年以下有期徒刑、悔罪表现好且具6项法定情形之一的，应当免予刑事处罚。"
     scopeNote := "仅核法定触发条件，不替代具体宣告刑预估与悔罪表现事实认定。" },
   [.deafMuteOrBlind, .excessiveDefenseOrNecessity, .preparationDiscontinuanceAttempt,
    .accompliceOrCoerced, .surrenderOrMerit, .otherMinorNoPenaltyNeeded]⟩

@[legal_model] def art17ExemptionTerms :
    LegalModel.EnumerationMapping art17ExemptionGrounds :=
  { entries := [
      ("又聋又哑的人或者盲人", [.deafMuteOrBlind]),
      ("防卫过当或者避险过当", [.excessiveDefenseOrNecessity]),
      ("犯罪预备、中止或者未遂", [.preparationDiscontinuanceAttempt]),
      ("从犯、胁从犯", [.accompliceOrCoerced]),
      ("自首或者有立功表现", [.surrenderOrMerit]),
      ("不需要判处刑罚", [.otherMinorNoPenaltyNeeded])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def art17ShallExemptPunishment :
    LegalModel (FactStatus → FactStatus → Option Art17ExemptionGround → FactStatus) :=
  ⟨{ source := art17ExemptionGrounds.reading.source
     supporting := art17ExemptionGrounds.reading.supporting
     methods := [.literal]
     conclusion := "可能判处拘役或3年以下有期徒刑、悔罪表现好且具6项情形之一时应当免予刑事处罚；任一要件明确否定时不触发应当免刑。"
     scopeNote := "不替代《刑法》第37条其他非未成年人免刑条件。" },
   fun within3YearsOrDetention goodRemorse ground =>
     let gOk := match ground with | some _ => FactStatus.established | none => .negated
     FactStatus.all [within3YearsOrDetention, goodRemorse, gOk]⟩

theorem art17_anchor_and_iff (w r : FactStatus) (g : Option Art17ExemptionGround) :
    art17ShallExemptPunishment.provision.article = .ordinary 17 ∧
    art17ExemptionGrounds.expected.length = 6 ∧
    (art17ShallExemptPunishment.expected w r g = .established ↔
      w = .established ∧ r = .established ∧ ∃ x, g = some x) ∧
    (art17ShallExemptPunishment.expected w r g = .negated ↔
      w = .negated ∨ r = .negated ∨ g = none) := by
  refine ⟨rfl, by decide, ?_, ?_⟩
  · unfold art17ShallExemptPunishment
    simp only [FactStatus.all, FactStatus.and_eq_established_iff, and_true]
    cases g <;> simp
  · unfold art17ShallExemptPunishment
    simp only [FactStatus.all, FactStatus.and_eq_negated_iff]
    cases g <;> simp

theorem art17_undetermined_witness :
    art17ShallExemptPunishment.expected .established .undetermined (some .surrenderOrMerit) = .undetermined := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.JuvenileCriminalCasesInterp
