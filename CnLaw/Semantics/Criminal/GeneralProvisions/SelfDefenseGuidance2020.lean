import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense
import CnLaw.Semantics.Criminal.GeneralProvisions.Necessity
import CnLaw.Semantics.Criminal.GeneralProvisions.CapacityLeniency
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilCodeDefenses

/-!
# 《最高人民法院、最高人民检察院、公安部关于依法适用正当防卫制度的指导意见》（法发〔2020〕31号）形式化模型

主法源：《最高人民法院 最高人民检察院 公安部关于依法适用正当防卫制度的指导意见》
（`法发〔2020〕31号`，2020年8月28日印发，全文5部分共22条；待登记标识 `fafa_2020_31`）。
关联主法与跨法桥接：
- 《中华人民共和国刑法》（`cn_08_001`）第18条（`CriminalCapacityLeniency`）、第20条（`PersonalRightsAndSelfDefense`）、第21条（`CriminalNecessity`）；
- 《中华人民共和国民法典》（`cn_03_001`）第181条（`CivilCodeDefenses`）；
- 注：2025年修订《治安管理处罚法》第19条正当防卫条款另由上游独立议题处理，本模块不重复建模。

阅读与核验导航：
1. **第1至4条（总体要求）**：捍卫“法不能向不法让步”，禁止以事后冷静理性标准苛求防卫人。
2. **第5至7项（起因、紧迫性时间条件与无/限制责任能力人防卫附加退避门槛）**：
   刻画第6项“现实紧迫危险/暂时中断仍有继续可能/财产追赶阻击”三类正在进行边界；
   证明第7项明知侵害人系无或限制刑事责任能力人且严重人身危险被排除时，附加退避门槛在预设刑法第21条
   其余七项输入与同一“不得已”编码下的**局部门槛一维切片点态相等**（呈现与紧急避险相似的补充性，
   不推论两项制度正当化根据或全部适用条件相同），并附反例证伪无条件等价。
3. **第8至10项（意图、互殴典型正面路径与滥用防卫权排除）**：
   刻画防卫挑拨与第10项两类滥用防卫权排除；将第9项三类情形作为通常支持防卫的正面路径（未命中时返回
   `.undetermined` 交回第8项积极保护目的与全案综合判断，绝不强行坍缩为 `.negated`）；第2路径显式拆分
   “一方先动手 + 对方努力避免冲突 + 仍继续侵害”三元合取；证明事先防卫准备不作为独立否决事由。
4. **第11至13项（防卫过当双要件合取与“重大损害”下限）**：
   绑定 `PersonalRightsAndSelfDefense.evaluateArt20SelfDefense`，仅就已定级且可归因于防卫行为的不法侵害人伤情，
   明确轻伤及以下不属于“重大损害”。
5. **第15与18项（条件性一般防卫兜底关系）**：
   第15项仅作条文引据（非从凶器事实自动推导“行凶”之函数）；第18项形式化：在一般防卫基础条件已经成立、
   非特殊防卫且未明显超过必要限度的前提下，即使造成伤亡，仍构成一般正当防卫且不负刑事责任。
6. **最高人民法院入库典型/指导性案例背景回归示例（8件）与独立合成对照回归**：
   区分官方案例背景定值回归（其中第7案杨建平修正为保护胞弟 `.otherPersonRights`）与不挂真实案名的
   合成单因素边界/消融回归（第13项轻伤阈值移入合成测试），不作为全案端到端事实认定证明或经验准确率。

模型边界：本模块对 `法发〔2020〕31号` 第5–10、13、18项部分规则作形式化表达并与既有模型作条件性连接
（第15项仅条文引据），不替代司法机关对“社会公众一般认知”“综合判断”等个案评价性事实的实质审查。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.SelfDefenseGuidance2020

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense
open CnLaw.Semantics.CriminalNecessity
open CnLaw.Semantics.CriminalCapacityLeniency
open CnLaw.Semantics.CivilCommercial.CivilCodeDefenses

@[legal_auxiliary "法发〔2020〕31号（2020-08-28印发）待登记法源构造辅助"]
private def fafa2020_31Provision (article : Nat) (paragraph : String) : Provision :=
  ⟨.pending "fafa_2020_31"
     "最高人民法院、最高人民检察院、公安部关于依法适用正当防卫制度的指导意见",
   "2020-08-28", .ordinary article, paragraph⟩

/-! ## 一、第5至6条：起因范围与紧迫性时间条件 -/

/-- 第5条：不法侵害覆盖生命健康、人身自由、公私财产及危害公共安全等违法与犯罪行为。 -/
@[legal_model] structure Art5InfringementOriginInput where
  protectsLifeOrHealth : FactStatus
  protectsLibertyOrHome : FactStatus
  protectsProperty : FactStatus
  preventsPublicSafetyHarm : FactStatus
  isCrime : FactStatus
  isUnlawfulViolation : FactStatus

@[legal_model] def art5QualifiesUnlawfulInfringement :
    LegalModel (Art5InfringementOriginInput → FactStatus) :=
  ⟨{ source := ⟨fafa2020_31Provision 5 "1",
       "不法侵害既包括侵犯生命、健康权利的行为，也包括侵犯人身自由、公私财产等权利的行为；既包括犯罪行为，也包括违法行为。不应将不法侵害不当限缩为暴力侵害或者犯罪行为。"⟩
     methods := [.literal]
     conclusion := "只要侵犯所列保护权益之一且构成犯罪或一般违法行为，即满足正当防卫起因条件，不得不当限缩为暴力犯罪。"
     scopeNote := "仅作列举四类权益的正向识别器，未列举之国家及其他公共利益、以及成年人对未成年人侵害其他未成年人须先劝阻制止的特殊规则，不在本局部切片否定范围内。" },
   fun x =>
     let rightHit := x.protectsLifeOrHealth.or
       (x.protectsLibertyOrHome.or (x.protectsProperty.or x.preventsPublicSafetyHarm))
     let unlawfulness := x.isCrime.or x.isUnlawfulViolation
     rightHit.and unlawfulness⟩

/-- 第6条：正在进行的不法侵害时间条件三值模型（含现实紧迫危险、暂时中断仍有继续可能与财产追赶阻击）。 -/
@[legal_model] structure Art6TimingInput where
  imminentRealisticDanger : FactStatus
  temporarilyInterruptedWithContinuationRisk : FactStatus
  propertyCrimePursuitRecoverable : FactStatus
  assailantClearlyIncapacitatedOrAbandoned : FactStatus

@[legal_model] def art6IsOngoingInfringement :
    LegalModel (Art6TimingInput → FactStatus) :=
  ⟨{ source := ⟨fafa2020_31Provision 6 "1",
       "对于不法侵害已经形成现实、紧迫危险的，应当认定为不法侵害已经开始；对于不法侵害虽然暂时中断或者被暂时制止，但不法侵害人仍有继续实施侵害的现实可能性的，应当认定为不法侵害仍在进行；在财产犯罪中，不法侵害人虽已取得财物，但通过追赶、阻击等措施能够追回财物的，可以视为不法侵害仍在进行；对于不法侵害人确已失去侵害能力或者确已放弃侵害的，应当认定为不法侵害已经结束。"⟩
     methods := [.literal]
     conclusion := "不法侵害人未确已丧失能力或放弃侵害，且具备现实紧迫危险、暂时中断仍有继续可能或财产追赶可追回任一项时，在本局部时间门控中输出 `.established`。"
     scopeNote := "财产犯罪追赶阻击属原文“可以视为”之允许认定路径；须立足防卫人当时情境按社会公众一般认知判断，禁止事后苛求。关于误认侵害开始或结束的处理，依主客观相统一原则另行审查。" },
   fun x =>
     let active := x.imminentRealisticDanger.or
       (x.temporarilyInterruptedWithContinuationRisk.or x.propertyCrimePursuitRecoverable)
     x.assailantClearlyIncapacitatedOrAbandoned.not.and active⟩

theorem art5_art6_iff (o : Art5InfringementOriginInput) (t : Art6TimingInput) :
    (art5QualifiesUnlawfulInfringement.expected o = .established ↔
      (o.protectsLifeOrHealth = .established ∨ o.protectsLibertyOrHome = .established ∨
       o.protectsProperty = .established ∨ o.preventsPublicSafetyHarm = .established) ∧
      (o.isCrime = .established ∨ o.isUnlawfulViolation = .established)) ∧
    (art5QualifiesUnlawfulInfringement.expected o = .negated ↔
      (o.protectsLifeOrHealth = .negated ∧ o.protectsLibertyOrHome = .negated ∧
       o.protectsProperty = .negated ∧ o.preventsPublicSafetyHarm = .negated) ∨
      (o.isCrime = .negated ∧ o.isUnlawfulViolation = .negated)) ∧
    (art6IsOngoingInfringement.expected t = .established ↔
      t.assailantClearlyIncapacitatedOrAbandoned = .negated ∧
      (t.imminentRealisticDanger = .established ∨
       t.temporarilyInterruptedWithContinuationRisk = .established ∨
       t.propertyCrimePursuitRecoverable = .established)) ∧
    (art6IsOngoingInfringement.expected t = .negated ↔
      t.assailantClearlyIncapacitatedOrAbandoned = .established ∨
      (t.imminentRealisticDanger = .negated ∧
       t.temporarilyInterruptedWithContinuationRisk = .negated ∧
       t.propertyCrimePursuitRecoverable = .negated)) := by
  simp only [art5QualifiesUnlawfulInfringement, art6IsOngoingInfringement,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-! ## 二、第7项：对无/限制责任能力人防卫附加退避门槛 × 刑法第21条局部门槛切片点态相等 -/

/-- 第7项（内部句群索引 `"2"`）：明知侵害人系无/限制刑事责任能力人时，判定该附加退避门槛是否阻却反击
（不替代一般防卫基础前提的另行审查）。 -/
@[legal_model] def art7CounterattackAgainstIncapableAllowed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fafa2020_31Provision 7 "2",
       "明知侵害人是无刑事责任能力人或者限制刑事责任能力人的，应当尽量使用其他方式避免或者制止侵害；没有其他方式可以避免、制止不法侵害，或者不法侵害严重危及人身安全的，可以进行反击。"⟩
     supporting := [
       ⟨⟨fafa2020_31Provision 7 "1",
         "对于多人共同实施不法侵害的，既可以针对直接实施不法侵害的人进行防卫，也可以针对在现场共同实施不法侵害的人进行防卫。"⟩,
        .relatedProvision, "第7项内部句群1引据共同侵害在场防卫对象范围（未作独立参数建模）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "明知侵害人系无/限制刑事责任能力人时，本函数仅判定第7项附加退避门槛是否阻却：无其他可行避免制止方式或侵害严重危及人身安全时返回不阻却（`.established`）。"
     scopeNote := "内部位置字段 `7 \"2\"` 为第7项内部句群索引（非正式款号）。`.established` 仅表示该附加门槛不阻却，不替代正在进行的不法侵害等一般防卫基础前提；与刑法第18条及第21条仅作条件性连接。" },
   fun knowsLacksCapacity noOtherWayToAvoid severelyEndangersPersonalSafety =>
     match knowsLacksCapacity with
     | .negated => .established
     | .established => noOtherWayToAvoid.or severelyEndangersPersonalSafety
     | .undetermined =>
       if noOtherWayToAvoid.or severelyEndangersPersonalSafety == .established then
         .established
       else .undetermined⟩

/-- 局部门槛一维切片点态相等定理：当明知侵害人无/限制刑事责任能力（`K = .established`）、
侵害未严重危及人身安全（`S = .negated`），且固定刑法第21条模型其余七项输入并对“不得已”采用同一编码 `noOtherWay` 时，
两模型输出在三种取值上逐点相等（呈现与紧急避险相似的补充性，不推论两项制度正当化根据或全部适用条件相同）。
同时附 `K = .established, S = .established, N = .negated` 反例，证伪两制度无条件等价。 -/
theorem art7_retreat_threshold_pointwise_matches_art21_necessity
    (noOtherWay : FactStatus) :
    art7CounterattackAgainstIncapableAllowed.expected .established noOtherWay .negated =
      art21Justification.expected
        ⟨.established, .established, noOtherWay, .established,
         .negated, .negated, .negated, .negated⟩ ∧
    (art7CounterattackAgainstIncapableAllowed.expected .established .negated .established = .established ∧
     art21Justification.expected
        ⟨.established, .established, .negated, .established,
         .negated, .negated, .negated, .negated⟩ = .negated) ∧
    (∀ k n s : FactStatus,
      (art7CounterattackAgainstIncapableAllowed.expected k n s = .established ↔
        k = .negated ∨ n = .established ∨ s = .established)) ∧
    (∀ k n s : FactStatus,
      (art7CounterattackAgainstIncapableAllowed.expected k n s = .negated ↔
        k = .established ∧ n = .negated ∧ s = .negated)) ∧
    art18NoLiability.expected ⟨.established, .established, .negated, .established⟩ = .established := by
  refine ⟨?_, ⟨by decide, by decide⟩, ?_, ?_, by decide⟩
  · cases noOtherWay <;> decide
  · intro k n s; cases k <;> cases n <;> cases s <;> decide
  · intro k n s; cases k <;> cases n <;> cases s <;> decide

/-! ## 三、第8至10项：防卫挑拨、互殴典型正面路径与滥用防卫权排除 -/

/-- 第8至10项局部防卫性质输入。
其中第9项第2路径拆分为 `otherStruckFirst`、`victimTriedToAvoidConflict` 与 `otherContinuedInfringement` 三元合取；
第10项两排除字段须预先满足法定“可以辨识/故意”且“足以致人重伤或者死亡”之完整前提。 -/
@[legal_model] structure Art8_10IntentAndBrawlInput where
  isDefenseProvocation : FactStatus
  minorDisputeAggressorFirstStrikeOverreact : FactStatus
  otherStruckFirst : FactStatus
  victimTriedToAvoidConflict : FactStatus
  otherContinuedInfringement : FactStatus
  conflictEndedThenReattacked : FactStatus
  priorDefensePreparation : FactStatus
  trivialInfringementDirectLethal : FactStatus
  majorFaultAvoidableDirectLethal : FactStatus

/-- 第8至10项：防卫性质局部判定。
排除项确立时返回 `.negated`；无排除项且命中第9项任一通常正面路径时返回 `.established`；
无排除项但未命中第9项琐事互殴三路径时返回 `.undetermined`（交回第8项积极保护目的与全案主客观综合判断，
避免对普通突发陌生人侵害产生假阴性）。`priorDefensePreparation` 不作为本子模型的独立否决事由。 -/
@[legal_model] def art8_10ValidDefenseCharacter :
    LegalModel (Art8_10IntentAndBrawlInput → FactStatus) :=
  ⟨{ source := ⟨fafa2020_31Provision 9 "2",
       "因琐事发生争执，双方均不能保持克制而引发打斗，对于有过错的一方先动手且手段明显过激，或者一方先动手，在对方努力避免冲突的情况下仍继续侵害的，还击一方的行为一般应当认定为防卫行为。"⟩
     supporting := [
       ⟨⟨fafa2020_31Provision 8 "1",
         "对于故意以语言、行为等挑动对方侵害自己再予以反击的防卫挑拨，不应认定为防卫行为。"⟩,
        .relatedProvision, "第8项排除防卫挑拨（积极保护合法权益目的须另行审查）。"⟩,
       ⟨⟨fafa2020_31Provision 9 "3",
         "双方因琐事发生冲突，冲突结束后，一方又实施不法侵害，对方还击，包括使用工具还击的，一般应当认定为防卫行为。不能仅因行为人事先进行防卫准备，就影响对其防卫意图的认定。"⟩,
        .relatedProvision, "第9项第3段确认冲突结束后再侵害及事先防卫准备不作为独立否决事由。"⟩,
       ⟨⟨fafa2020_31Provision 10 "1",
         "对于显著轻微的不法侵害，行为人在可以辨识的情况下，直接使用足以致人重伤或者死亡的方式进行制止的，不应认定为防卫行为。不法侵害系因行为人的重大过错引发，行为人在可以使用其他手段避免侵害的情况下，仍故意使用足以致人重伤或者死亡的方式还击的，不应认定为防卫行为。"⟩,
        .relatedProvision, "第10项排除两类滥用防卫权行为。"⟩]
     methods := [.literal, .systematic]
     conclusion := "排除防卫挑拨与两类滥用防卫权后，命中第9项三类通常正面路径之一（第2路径须同时满足对方先动手、被害方努力避免及对方仍继续侵害）时返回 `.established`；未命中但无排除项时返回 `.undetermined`（交回综合判断，不作否定）。事先防卫准备不作为独立否决事由。"
     scopeNote := "第8项积极防卫保护目的未独立入参；准备工具、纠集及行为背景仍应在全案证据层综合考量，第10项字段须含完整主观与足以致重伤或死亡前提。" },
   fun x =>
     let noBar := x.isDefenseProvocation.not.and
       (x.trivialInfringementDirectLethal.not.and x.majorFaultAvoidableDirectLethal.not)
     let path2 := x.otherStruckFirst.and
       (x.victimTriedToAvoidConflict.and x.otherContinuedInfringement)
     let art9PositivePath := x.minorDisputeAggressorFirstStrikeOverreact.or
       (path2.or x.conflictEndedThenReattacked)
     match noBar with
     | .negated => .negated
     | .undetermined => .undetermined
     | .established =>
       match art9PositivePath with
       | .established => .established
       | .negated | .undetermined => .undetermined⟩

theorem art8_10_specs_and_prior_prep_non_veto (x : Art8_10IntentAndBrawlInput)
    (p1 p2 : FactStatus) :
    (art8_10ValidDefenseCharacter.expected x = .established ↔
      x.isDefenseProvocation = .negated ∧
      x.trivialInfringementDirectLethal = .negated ∧
      x.majorFaultAvoidableDirectLethal = .negated ∧
      (x.minorDisputeAggressorFirstStrikeOverreact = .established ∨
       (x.otherStruckFirst = .established ∧
        x.victimTriedToAvoidConflict = .established ∧
        x.otherContinuedInfringement = .established) ∨
       x.conflictEndedThenReattacked = .established)) ∧
    (art8_10ValidDefenseCharacter.expected x = .negated ↔
      x.isDefenseProvocation = .established ∨
      x.trivialInfringementDirectLethal = .established ∨
      x.majorFaultAvoidableDirectLethal = .established) ∧
    art8_10ValidDefenseCharacter.expected { x with priorDefensePreparation := p1 } =
      art8_10ValidDefenseCharacter.expected { x with priorDefensePreparation := p2 } := by
  have hnbEst :
      x.isDefenseProvocation.not.and
        (x.trivialInfringementDirectLethal.not.and x.majorFaultAvoidableDirectLethal.not) =
        .established ↔
      x.isDefenseProvocation = .negated ∧
      x.trivialInfringementDirectLethal = .negated ∧
      x.majorFaultAvoidableDirectLethal = .negated := by
    simp [FactStatus.and_eq_established_iff, FactStatus.not_eq_established_iff]
  have hnbNeg :
      x.isDefenseProvocation.not.and
        (x.trivialInfringementDirectLethal.not.and x.majorFaultAvoidableDirectLethal.not) =
        .negated ↔
      x.isDefenseProvocation = .established ∨
      x.trivialInfringementDirectLethal = .established ∨
      x.majorFaultAvoidableDirectLethal = .established := by
    simp [FactStatus.and_eq_negated_iff, FactStatus.not_eq_negated_iff]
  have hapEst :
      x.minorDisputeAggressorFirstStrikeOverreact.or
        ((x.otherStruckFirst.and
            (x.victimTriedToAvoidConflict.and x.otherContinuedInfringement)).or
          x.conflictEndedThenReattacked) = .established ↔
      x.minorDisputeAggressorFirstStrikeOverreact = .established ∨
      (x.otherStruckFirst = .established ∧
       x.victimTriedToAvoidConflict = .established ∧
       x.otherContinuedInfringement = .established) ∨
      x.conflictEndedThenReattacked = .established := by
    simp [FactStatus.or_eq_established_iff, FactStatus.and_eq_established_iff]
  refine ⟨?_, ?_, rfl⟩
  · rw [← hapEst]
    have hnb' :
        (x.isDefenseProvocation.not.and
          (x.trivialInfringementDirectLethal.not.and x.majorFaultAvoidableDirectLethal.not) =
          .established) ∧
        (x.minorDisputeAggressorFirstStrikeOverreact.or
          ((x.otherStruckFirst.and
              (x.victimTriedToAvoidConflict.and x.otherContinuedInfringement)).or
            x.conflictEndedThenReattacked) = .established) ↔
        x.isDefenseProvocation = .negated ∧
        x.trivialInfringementDirectLethal = .negated ∧
        x.majorFaultAvoidableDirectLethal = .negated ∧
        (x.minorDisputeAggressorFirstStrikeOverreact.or
          ((x.otherStruckFirst.and
              (x.victimTriedToAvoidConflict.and x.otherContinuedInfringement)).or
            x.conflictEndedThenReattacked) = .established) := by
      simp only [hnbEst, and_assoc]
    rw [← hnb']
    unfold art8_10ValidDefenseCharacter
    dsimp only
    cases x.isDefenseProvocation.not.and
        (x.trivialInfringementDirectLethal.not.and x.majorFaultAvoidableDirectLethal.not) <;>
    cases x.minorDisputeAggressorFirstStrikeOverreact.or
        ((x.otherStruckFirst.and
            (x.victimTriedToAvoidConflict.and x.otherContinuedInfringement)).or
          x.conflictEndedThenReattacked) <;> decide
  · rw [← hnbNeg]
    unfold art8_10ValidDefenseCharacter
    dsimp only
    cases x.isDefenseProvocation.not.and
        (x.trivialInfringementDirectLethal.not.and x.majorFaultAvoidableDirectLethal.not) <;>
    cases x.minorDisputeAggressorFirstStrikeOverreact.or
        ((x.otherStruckFirst.and
            (x.victimTriedToAvoidConflict.and x.otherContinuedInfringement)).or
          x.conflictEndedThenReattacked) <;> decide

/-! ## 四、第11至13项与第18项：重大损害下限、双要件合取及条件性一般防卫兜底关系 -/

/-- 第13项：已定级且可归因于防卫行为的不法侵害人损害后果分类标签。 -/
@[legal_auxiliary "第13项已定级损害后果分类标签（非制定法独立枚举模型）"]
inductive InjurySeverityGrade where
  | noneOrMinorSkin
  | slightInjury
  | seriousInjury
  | death
  deriving DecidableEq, Repr

@[legal_model] def art13IsMajorHarm : LegalModel (InjurySeverityGrade → FactStatus) :=
  ⟨{ source := ⟨fafa2020_31Provision 13 "1",
       "“造成重大损害”是指造成不法侵害人重伤、死亡。造成轻伤及以下损害的，不属于重大损害。防卫行为虽然明显超过必要限度但没有造成重大损害的，不应认定为防卫过当。"⟩
     methods := [.literal]
     conclusion := "就已定级且可归因于防卫行为的不法侵害人伤情而言，仅重伤或死亡构成“造成重大损害”；轻伤及以下严格为 `.negated`。"
     scopeNote := "仅适用于已明确鉴定定级且可归因于防卫行为的不法侵害人伤情；未定级伤情不得默认编码为轻伤，且不混入防卫人或无关第三人伤情。" },
   fun g =>
     match g with
     | .seriousInjury | .death => .established
     | .noneOrMinorSkin | .slightInjury => .negated⟩

/-- 第18项条件性桥接：在一般防卫基础条件已经成立（`hPre`）的前提下，
不符合特殊防卫起因条件的防卫行为未明显超过必要限度时，直连主干 `evaluateArt20SelfDefense` 判定一般正当防卫免责。 -/
@[legal_model] def art18GeneralDefenseFallbackBridge :
    LegalModel (Art20DefenseFacts → Option Art20DefenseEvaluation) :=
  ⟨{ source := ⟨fafa2020_31Provision 18 "1",
       "对于不符合特殊防卫起因条件的防卫行为，致不法侵害人伤亡的，如果没有明显超过必要限度，也应当认定为正当防卫，不负刑事责任。"⟩
     supporting := [
       ⟨⟨fafa2020_31Provision 11 "1",
         "根据刑法第二十条第二款的规定，认定防卫过当应当同时具备“明显超过必要限度”和“造成重大损害”两个条件，缺一不可。"⟩,
        .relatedProvision, "第11项双要件合取要求。"⟩,
       ⟨⟨fafa2020_31Provision 15 "1",
         "根据刑法第二十条第三款的规定，下列行为应当认定为“行凶”：（1）使用致命性凶器，严重危及他人人身安全的；（2）未使用凶器或者未使用致命性凶器，但是根据不法侵害的人数、打击部位和力度等情况，确已严重危及他人人身安全的。"⟩,
        .relatedProvision, "第15项“行凶”仅作条文引据（非从凶器等上游事实自动推导行凶的函数）。"⟩]
     methods := [.literal, .systematic]
     conclusion := "在一般防卫基础条件已经成立的前提下，即使不符合特殊防卫起因条件且造成重伤或死亡，只要未明显超过必要限度，仍构成一般正当防卫、零刑责。"
     scopeNote := "同时附一例《民法典》第181条固定输入回归样例（非跨法全称等价）；第15项仅作条文引据。" },
   fun f => evaluateArt20SelfDefense.expected f⟩

theorem art13_and_art18_core_theorems
    (f : Art20DefenseFacts)
    (hPre : qualifiesArt20DefensePrerequisite.expected f = .established)
    (hNotSpecial : f.isSpecialViolentCrime = .negated)
    (hWithinLimit : f.exceedsNecessaryLimitClearly = .negated) :
    art13IsMajorHarm.expected .noneOrMinorSkin = .negated ∧
    art13IsMajorHarm.expected .slightInjury = .negated ∧
    art13IsMajorHarm.expected .seriousInjury = .established ∧
    art13IsMajorHarm.expected .death = .established ∧
    art18GeneralDefenseFallbackBridge.expected f =
      some ⟨.ordinaryJustifiableDefenseExempt, .established, false⟩ ∧
    (art181SelfDefense.expected ⟨.established, .established, .negated, .established⟩).1 =
      .established := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, by decide⟩
  unfold art18GeneralDefenseFallbackBridge
  exact (art20Para2_excessiveDefense_strictly_conjunctive_singleProng_remains_exempt
    f hPre hNotSpecial (Or.inl hWithinLimit)).2

/-! ## 五、8件最高人民法院入库典型/指导性案例背景定值回归示例与独立合成边界对照 -/

/-- 基于公开官方入库标杆案例背景构造的 8 组局部定值回归示例（非盲测或全案端到端事实认定证明）：
1. 指导案例93号 于欢案（`(2017)鲁刑终151号`）：主干给定双要件成立，输出防卫过当；
2. 指导案例144号 张那木拉案（`(2018)津01刑终326号`）：主干给定行凶特殊防卫前提成立，输出特殊防卫免责；
3. 指导性案例225号 江某某案：防卫性质子门隔离第2路径（对方先动手＋努力避免＋继续侵害）；
4. 叶某朝案（`(1997)台法刑抗字第13号`）：防卫性质子门隔离第3路径（冲突结束后再侵害）与事先防卫准备；
5. 汪某佑案：防卫性质子门仅走第3路径（此前纠纷结束后再遭不法侵害）；
6. 陈某杰案：主干给定特殊暴力侵害前提成立，输出特殊防卫免责；
7. 杨建平案（最高法典型案例之四）：保护胞弟（`.otherPersonRights`），非明显超限且非重大损害，输出一般正当防卫免责；
8. 陈某浮案（`(2011)揭中法刑一终字第12号`）：时间子门单因素隔离“暂时中断仍有继续侵害现实可能”支。 -/
theorem eight_official_benchmark_cases_calibrated :
    -- 1. 于欢案（指导案例93号）
    evaluateArt20SelfDefense.expected
      ⟨some .selfRights, .established, .established, .established,
       .negated, none, .established, .established, .established⟩ =
      some ⟨.excessiveDefenseMandatoryMitigationOrExemption, .negated, true⟩ ∧
    -- 2. 张那木拉案（指导案例144号）
    evaluateArt20SelfDefense.expected
      ⟨some .selfRights, .established, .established, .established,
       .established, some .violentAssault, .undetermined, .established, .established⟩ =
      some ⟨.specialDefenseExempt, .established, false⟩ ∧
    -- 3. 江某某案（指导性案例225号：隔离第9项第2路径，不降格为双方琐事）
    art8_10ValidDefenseCharacter.expected
      ⟨.negated, .negated, .established, .established, .established, .negated, .established, .negated, .negated⟩ =
      .established ∧
    -- 4. 叶某朝案（隔离第9项第3路径与防卫准备）
    art8_10ValidDefenseCharacter.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .established, .established, .negated, .negated⟩ =
      .established ∧
    -- 5. 汪某佑案（仅走冲突结束后再侵害第3路径）
    art8_10ValidDefenseCharacter.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .established, .negated, .negated, .negated⟩ =
      .established ∧
    -- 6. 陈某杰案（严重危及人身安全特殊防卫）
    evaluateArt20SelfDefense.expected
      ⟨some .selfRights, .established, .established, .established,
       .established, some .violentAssault, .undetermined, .established, .established⟩ =
      some ⟨.specialDefenseExempt, .established, false⟩ ∧
    -- 7. 杨建平案（保护胞弟 .otherPersonRights，一般正当防卫免责）
    evaluateArt20SelfDefense.expected
      ⟨some .otherPersonRights, .established, .established, .established,
       .negated, none, .negated, .negated, .negated⟩ =
      some ⟨.ordinaryJustifiableDefenseExempt, .established, false⟩ ∧
    -- 8. 陈某浮案（单因素隔离“暂时中断仍有继续侵害现实可能”支）
    art6IsOngoingInfringement.expected
      ⟨.undetermined, .established, .negated, .negated⟩ = .established := by
  decide

/-- 独立合成边界与单因素消融回归（不挂真实案名，专测防假阳性、防假阴性及前提边界）：
1. 第13项轻伤阈值：明确轻伤不属重大损害，即使手段明显超限仍属一般正当防卫免责；
2. 第9项第2路径负向测试：仅有努力避免、无先动手与继续侵害时返回 `.undetermined`；
3. 第9项防假阴性测试：无排除项且未命中琐事互殴三路径（如突发陌生人侵害）时返回 `.undetermined` 而非 `.negated`；
4. 第18项前提隔离测试：一般前提成立、非特殊、重大损害真但未明显超限时免责；`hPre` 不成立时前提门返回 `.negated`；
5. 第6项终止优先反例：侵害人确已丧失能力或放弃侵害时，纵使前三项为真仍返回 `.negated`。 -/
theorem synthetic_boundary_and_ablation_regressions :
    -- 1. 合成第13项轻伤单要件测试
    art13IsMajorHarm.expected .slightInjury = .negated ∧
    evaluateArt20SelfDefense.expected
      ⟨some .selfRights, .established, .established, .established,
       .negated, none, .established, .negated, .negated⟩ =
      some ⟨.ordinaryJustifiableDefenseExempt, .established, false⟩ ∧
    -- 2. 合成第9项第2路径负向测试（缺先动手与继续侵害）
    art8_10ValidDefenseCharacter.expected
      ⟨.negated, .negated, .negated, .established, .negated, .negated, .negated, .negated, .negated⟩ =
      .undetermined ∧
    -- 3. 合成第9项防假阴性测试（突发陌生人侵害未落入三路径）
    art8_10ValidDefenseCharacter.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated, .negated⟩ =
      .undetermined ∧
    -- 4a. 合成第18项隔离测试（前提成立、非特殊、重大损害成立、未明显超限）
    art18GeneralDefenseFallbackBridge.expected
      ⟨some .selfRights, .established, .established, .established,
       .negated, none, .negated, .established, .negated⟩ =
      some ⟨.ordinaryJustifiableDefenseExempt, .established, false⟩ ∧
    -- 4b. 合成第18项前提失败反例（缺乏正在进行的不法侵害）
    qualifiesArt20DefensePrerequisite.expected
      ⟨some .selfRights, .negated, .established, .established,
       .negated, none, .negated, .established, .negated⟩ = .negated ∧
    -- 5. 合成第6项终止优先反例
    art6IsOngoingInfringement.expected
      ⟨.established, .established, .established, .established⟩ = .negated := by
  decide

theorem anchor_locations :
    art5QualifiesUnlawfulInfringement.provision.article = .ordinary 5 ∧
    art6IsOngoingInfringement.provision.article = .ordinary 6 ∧
    art7CounterattackAgainstIncapableAllowed.provision.article = .ordinary 7 ∧
    (art7CounterattackAgainstIncapableAllowed.supporting.map (fun s => s.provision.article)) =
      [.ordinary 7] ∧
    art8_10ValidDefenseCharacter.provision.article = .ordinary 9 ∧
    (art8_10ValidDefenseCharacter.supporting.map (fun s => s.provision.article)) =
      [.ordinary 8, .ordinary 9, .ordinary 10] ∧
    art13IsMajorHarm.provision.article = .ordinary 13 ∧
    art18GeneralDefenseFallbackBridge.provision.article = .ordinary 18 ∧
    (art18GeneralDefenseFallbackBridge.supporting.map (fun s => s.provision.article)) =
      [.ordinary 11, .ordinary 15] := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.SelfDefenseGuidance2020
