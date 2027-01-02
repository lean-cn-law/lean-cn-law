import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Procedural.CriminalProcedurePart1.CoerciveMeasuresPartA
import CnLaw.Semantics.Criminal.GeneralProvisions.PublicOrderAndJudicialIntegrity
import CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense

/-!
# 《刑诉法》第 84 条公民扭送 × 2025《袭警解释》× 《刑法》第 20 条轻量跨法桥接

复用既有已合入主干模块（不新建重复法条覆盖分片）：
1. `CoerciveMeasuresPartA`：《刑事诉讼法》（`cn_09_001`）第 84 条四项公民立即扭送情形；
2. `PublicOrderAndJudicialIntegrity`：2025 两高《关于办理袭警刑事案件适用法律若干问题的解释》
   （`fashi_2025_1`）第 1 条“暴力袭击”界定与第 8 条第 1 款警务辅助人员排除袭警罪规则；
3. `PersonalRightsAndSelfDefense`：《刑法》（`cn_08_001`）第 20 条正当防卫前提与评价主干。

阅读与核验导航：
1. **合法公民扭送与无权/超限私力拘禁门控（`citizenDeliveryLawfulness`）**；
2. **主体身份严格分轨与袭警罪排除（`citizenDeliveryResistanceRouting`）**；
3. **与《刑法》第 20 条正当防卫前提的双向联动定理**；
4. **执勤人民警察一般性抗拒排除“暴力袭击”对比回归**。

教义学中立声明：本模块仅刻画实定法条文与司法解释之间的主体分轨与防卫前提逻辑，
不对“公民扭送权性质属公权代行抑或私力救助”作单方学说预设。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.CitizenDeliveryAndResistanceBridge

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Procedural.CriminalProcedurePart1.CoerciveMeasuresPartA
open CnLaw.Semantics.Criminal.GeneralProvisions.PublicOrderAndJudicialIntegrity
open CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense

/-! ## 一、合法公民扭送与无权/超限私力拘禁二分门控 -/

/-- 合法扭送判定：须同时具备《刑诉法》第 84 条四项法定情形之一，且手段处于扭送必要限度内。 -/
@[legal_model] def citizenDeliveryLawfulness :
    LegalModel ((Art84CitizenDeliveryGround → FactStatus) → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_09_001", "2018-10-26"⟩ (.ordinary 84) "1"
       "对于有下列情形的人，任何公民都可以立即扭送公安机关、人民检察院或者人民法院处理："
     methods := [.literal, .systematic]
     conclusion := "满足第 84 条四项法定情形之一且手段处于扭送必要限度内方属合法扭送；无任一法定情形或手段超出扭送必要限度（明显超限实施严重暴力为其典型情形）则输出 `.negated`。"
     scopeNote := "桥接 `CoerciveMeasuresPartA.art84CitizenDeliveryModel`，不替代对“扭送必要限度”的个案事实认定。" },
   fun grounds withinNecessaryMeans =>
     (art84CitizenDeliveryModel.expected grounds).and withinNecessaryMeans⟩

theorem citizen_delivery_lawfulness_iff
    (g : Art84CitizenDeliveryGround → FactStatus) (m : FactStatus) :
    (citizenDeliveryLawfulness.expected g m = .established ↔
      art84CitizenDeliveryModel.expected g = .established ∧ m = .established) ∧
    (citizenDeliveryLawfulness.expected g m = .negated ↔
      art84CitizenDeliveryModel.expected g = .negated ∨ m = .negated) := by
  simp [citizenDeliveryLawfulness, FactStatus.and_eq_established_iff,
    FactStatus.and_eq_negated_iff]

/-! ## 二、主体身份分轨、袭警罪排除与防卫前提联动 -/

/-- 现场约束/扭送主体身份标签（`.auxiliaryPoliceOnly` 指现场仅有警务辅助人员、无人民警察在场）。 -/
@[legal_auxiliary "现场约束或扭送主体身份标签（非制定法独立枚举）"]
inductive RestraintActorKind where
  | ordinaryCitizen
  | auxiliaryPoliceOnly
  | onDutyPolice
  deriving DecidableEq, Repr

/-- 反抗行为的法律轨道分类输出标签。 -/
@[legal_auxiliary "反抗行为跨法分轨结果标签（非制定法独立枚举）"]
inductive ResistanceRoute where
  | lawfulRestraintBarsDefenseNoAssaultPolice
  | unlawfulRestraintEntersArt20Defense
  | auxiliaryNoAssaultPoliceTrack
  | policeAssaultRoute
  | nonViolentObstructionOrGeneralResistance
  | undeterminedRoute
  deriving DecidableEq, Repr

/-- 跨法主体分轨与防卫前提桥接函数：
1. 普通公民扭送：无论合法与否均不进入袭警罪轨道；合法扭送阻断第 20 条正当防卫前提，无权或超限扭送转为不法侵害而进入第 20 条防卫检验；
2. 现场仅有警务辅助人员（无人民警察在场）：直连 `policeAssaultRoutingModel` 排除袭警罪（第 8 条第 1 款明文针对正在依法配合人民警察执行职务的警务辅助人员；辅警本身不属《刑法》第 277 条第 5 款“人民警察”，故无警察在场时亦不进入袭警罪轨道）；
3. 依法执勤人民警察：直连 `violentAssaultModel`，一般性挣脱（危害不大）排除“暴力袭击”。 -/
@[legal_model] def citizenDeliveryResistanceRouting :
    LegalModel (RestraintActorKind → FactStatus → FactStatus → ResistanceRoute) :=
  ⟨{ source := ⟨⟨.pending "fashi_2025_1"
         "最高人民法院、最高人民检察院关于办理袭警刑事案件适用法律若干问题的解释",
       "2025-01-18", .ordinary 8, "1"⟩,
       "暴力袭击正在依法配合人民警察执行职务的警务辅助人员的，不构成袭警罪；符合刑法第二百七十七条第一款规定的，以妨害公务罪定罪处罚。"⟩
     supporting := [
       ⟨.inEdition ⟨"cn_08_001", "2024-03-01"⟩ (.ordinary 20) "1"
         "为了使国家、公共利益、本人或者他人的人身、财产和其他权利免受正在进行的不法侵害，而采取的制止不法侵害的行为，对不法侵害人造成损害的，属于正当防卫，不负刑事责任。",
        .relatedProvision, "衔接刑法第 20 条正当防卫前提检验。"⟩]
     methods := [.systematic]
     conclusion := "普通公民扭送与现场仅有警务辅助人员均排除袭警罪；合法公民扭送阻断正当防卫前提，无权或超限公民扭送转为不法侵害进入正当防卫评价。"
     scopeNote := "第 8 条第 1 款明文针对正在依法配合人民警察执行职务的警务辅助人员；辅警本身不属于袭警罪对象，故无人民警察在场时亦不进入袭警罪轨道。本模块仅作实定法主体分轨与防卫前提桥接，不对公民扭送权性质作单一学说预设。" },
   fun actor restraintLawful violentAssaultEstablished =>
     match actor with
     | .ordinaryCitizen =>
       match restraintLawful with
       | .established => .lawfulRestraintBarsDefenseNoAssaultPolice
       | .negated => .unlawfulRestraintEntersArt20Defense
       | .undetermined => .undeterminedRoute
     | .auxiliaryPoliceOnly => .auxiliaryNoAssaultPoliceTrack
     | .onDutyPolice =>
       match violentAssaultEstablished with
       | .established => .policeAssaultRoute
       | .negated => .nonViolentObstructionOrGeneralResistance
       | .undetermined => .undeterminedRoute⟩

theorem citizen_delivery_bridge_and_assault_police_exclusion :
    -- 1. 合法扭送（具备第 84 条情形且手段在必要限度内）阻断第 20 条正当防卫前提
    citizenDeliveryLawfulness.expected (fun _ => .established) .established = .established ∧
    qualifiesArt20DefensePrerequisite.expected
      ⟨some .selfRights, .negated, .established, .established,
       .negated, none, .negated, .negated, .negated⟩ = .negated ∧
    citizenDeliveryResistanceRouting.expected .ordinaryCitizen .established .established =
      .lawfulRestraintBarsDefenseNoAssaultPolice ∧
    -- 2. 无权扭送（四项法定情形全否）或超限暴力扭送转为不法侵害，进入第 20 条正当防卫轨道
    citizenDeliveryLawfulness.expected (fun _ => .negated) .established = .negated ∧
    citizenDeliveryLawfulness.expected (fun _ => .established) .negated = .negated ∧
    citizenDeliveryResistanceRouting.expected .ordinaryCitizen .negated .established =
      .unlawfulRestraintEntersArt20Defense ∧
    evaluateArt20SelfDefense.expected
      ⟨some .selfRights, .established, .established, .established,
       .negated, none, .negated, .negated, .negated⟩ =
      some ⟨.ordinaryJustifiableDefenseExempt, .established, false⟩ ∧
    -- 3. 单独袭击警务辅助人员排除袭警罪（对照主干 policeAssaultRoutingModel）
    citizenDeliveryResistanceRouting.expected .auxiliaryPoliceOnly .established .established =
      .auxiliaryNoAssaultPoliceTrack ∧
    policeAssaultRoutingModel.expected ⟨.auxiliaryPoliceOnly, true, true, false⟩ =
      some .obstructionOfDuty ∧
    -- 4. 依法执勤警察：一般性挣脱（危害不大）排除暴力袭击；撕咬致轻微伤以上进入袭警罪轨道
    violentAssaultModel.expected ⟨.generalEscapeResistance, .negated, .negated, .established⟩ =
      .negated ∧
    citizenDeliveryResistanceRouting.expected .onDutyPolice .established .negated =
      .nonViolentObstructionOrGeneralResistance ∧
    violentAssaultModel.expected ⟨.bitingSlappingKickingThrowing, .established, .negated, .negated⟩ =
      .established ∧
    citizenDeliveryResistanceRouting.expected .onDutyPolice .established .established =
      .policeAssaultRoute ∧
    -- 5. 待查状态保持待定
    citizenDeliveryResistanceRouting.expected .ordinaryCitizen .undetermined .established =
      .undeterminedRoute ∧
    citizenDeliveryResistanceRouting.expected .onDutyPolice .established .undetermined =
      .undeterminedRoute := by
  decide

theorem anchor_locations :
    citizenDeliveryLawfulness.provision.article = .ordinary 84 ∧
    citizenDeliveryResistanceRouting.provision.article = .ordinary 8 ∧
    (citizenDeliveryResistanceRouting.supporting.map (fun s => s.provision.article)) =
      [.ordinary 20] := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.CitizenDeliveryAndResistanceBridge
