import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Criminal.GeneralProvisions.OrganizingProstitutionCrimes
import CnLaw.Semantics.Criminal.GeneralProvisions.SolicitingProstitutionCrimes
import CnLaw.Semantics.Criminal.GeneralProvisions.VenerealDiseaseProstitutionCrime
import CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense

/-!
# 《最高人民法院、最高人民检察院关于办理组织、强迫、引诱、容留、介绍卖淫刑事案件适用法律若干问题的解释》（法释〔2017〕13号）形式化模型

主法源：《最高人民法院、最高人民检察院关于办理组织、强迫、引诱、容留、介绍卖淫刑事案件适用法律若干问题的解释》
（`法释〔2017〕13号`，2017年5月8日最高人民法院审判委员会第1716次会议、2017年7月4日最高人民检察院第十二届检察委员会第66次会议通过，
2017年7月21日公布，2017年7月25日起施行，待登记键 `fashi_2017_13`）。
关联主法：《中华人民共和国刑法》（`cn_08_001`，2024-03-01 施行）第95条、第234条第2款、第236条、第287条之一、第358条、第359条、第360条、第362条；
桥接仓库现成模块：`OrganizingProstitutionCrimes`、`SolicitingProstitutionCrimes`、`VenerealDiseaseProstitutionCrime`、`PersonalRightsAndSelfDefense`。

阅读与核验导航：
1. **第1至5条（组织卖淫3人门槛、协助组织一般劳务出罪与“情节严重”）**：
   金额统一以人民币整数分（`Nat`，1万元 = `1_000_000` 分、5万元 = `5_000_000` 分、50万元 = `50_000_000` 分、100万元 = `100_000_000` 分）零浮点表示。
2. **第6至7条（强迫卖淫情节严重、强迫幼女1人即升格与第358条第3款伴生强奸数罪并罚）**：
   直接对接 `OrganizingProstitutionCrimes.art358_3CombinedPunishmentRule` 与 `art358_2MinorAggravationRule`，
   刻画伴生杀害、伤害、强奸、绑架等犯罪行为强制实行数罪并罚及涉未成年人从重。
3. **第8至9条（引诱、容留、介绍卖淫门槛、引诱不满14周岁幼女独立并罚）**：
   精确区分引诱1人即入罪、容留介绍2人以上或特殊群体1人入罪，以及同时引诱幼女与其他人员时依第359条第2款、第1款分别定罪并罚。
4. **第11至13条（传播性病明知、艾滋病致染认定重伤转第234条第2款及2倍以上罚金底线）**：
   如实标注第11条原文所称“国家卫生与计划生育委员会”已于2018年机构改革更名为国家卫生健康委员会。

模型边界：本模块忠实刻画 `法释〔2017〕13号` 原文门槛与跨罪路由，不替代司法机关对“其他情节严重的情形”“正常薪酬”“根据本人的知识和经验能够知道”等评价性要件的个案认定。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.ProstitutionCrimesInterp

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.CriminalOrganizingProstitution
open CnLaw.Semantics.CriminalSolicitingProstitution
open CnLaw.Semantics.CriminalVenerealDiseaseProstitution

@[legal_auxiliary "法释〔2017〕13号（2017-07-25施行）待登记法源构造辅助"]
private def fashi2017_13Provision (article : Nat) (paragraph : String) : Provision :=
  ⟨.pending "fashi_2017_13"
     "最高人民法院、最高人民检察院关于办理组织、强迫、引诱、容留、介绍卖淫刑事案件适用法律若干问题的解释",
   "2017-07-25", .ordinary article, paragraph⟩

/-! ## 一、第1至5条：组织卖淫、协助组织卖淫入罪与“情节严重”门槛 -/

/-- 第1条：以招募、雇佣、纠集等手段管理或者控制他人卖淫，卖淫人员在三人以上的，认定为组织他人卖淫。 -/
@[legal_model] def art1OrganizingThreshold : LegalModel (Bool → Nat → Bool) :=
  ⟨{ source := ⟨fashi2017_13Provision 1 "1",
       "以招募、雇佣、纠集等手段，管理或者控制他人卖淫，卖淫人员在三人以上的，应当认定为刑法第三百五十八条规定的“组织他人卖淫”。"⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 1 "2",
         "组织卖淫者是否设置固定的卖淫场所、组织卖淫者人数多少、规模大小，不影响组织卖淫行为的认定。"⟩,
        .relatedProvision, "固定场所与规模大小不影响认定。"⟩]
     methods := [.literal]
     conclusion := "管理或控制他人卖淫且卖淫人员 ≥ 3 人时满足第1条“组织他人卖淫”人数门槛。"
     scopeNote := "仅核人数门槛与管理控制前提；是否具固定场所不影响认定。" },
   fun managesOrControls workerCount => managesOrControls && decide (3 ≤ workerCount)⟩

/-- 第2条：组织他人卖淫“情节严重”指标核定（金额单位：分，100万元 = `100_000_000` 分）。 -/
@[legal_model] structure Art2OrganizingSeriousFacts where
  totalWorkers : Nat
  specialGroupWorkers : Nat
  crossBorder : Bool
  illegalProfitFen : Nat
  causedSelfHarmOrSevere : FactStatus
  otherSerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2OrganizingSerious : LegalModel (Art2OrganizingSeriousFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2017_13Provision 2 "1",
       "组织他人卖淫，具有下列情形之一的，应当认定为刑法第三百五十八条第一款规定的“情节严重”："⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 2 "1.1", "（一）卖淫人员累计达十人以上的；"⟩, .relatedProvision, "10人以上。"⟩,
       ⟨⟨fashi2017_13Provision 2 "1.2", "（二）卖淫人员中未成年人、孕妇、智障人员、患有严重性病的人累计达五人以上的；"⟩, .relatedProvision, "特殊群体5人以上。"⟩,
       ⟨⟨fashi2017_13Provision 2 "1.3", "（三）组织境外人员在境内卖淫或者组织境内人员出境卖淫的；"⟩, .relatedProvision, "跨境组织。"⟩,
       ⟨⟨fashi2017_13Provision 2 "1.4", "（四）非法获利人民币一百万元以上的；"⟩, .relatedProvision, "非法获利100万元。"⟩,
       ⟨⟨fashi2017_13Provision 2 "1.5", "（五）造成被组织卖淫的人自残、自杀或者其他严重后果的；"⟩, .relatedProvision, "自残自杀或严重后果。"⟩,
       ⟨⟨fashi2017_13Provision 2 "1.6", "（六）其他情节严重的情形。"⟩, .relatedProvision, "兜底。"⟩]
     methods := [.literal]
     conclusion := "满足人数≥10、特殊群体≥5、跨境、非法获利≥100_000_000分、自残自杀或其他严重情节任一项即成立组织卖淫“情节严重”。"
     scopeNote := "任一客观指标达标即确证；未达客观指标且兜底无明确否定时保持待查明。" },
   fun f =>
     let quant :=
       decide (10 ≤ f.totalWorkers) ||
       decide (5 ≤ f.specialGroupWorkers) ||
       f.crossBorder ||
       decide (100_000_000 ≤ f.illegalProfitFen)
     if quant then .established else f.causedSelfHarmOrSevere.or f.otherSerious⟩

/-- 第3条：组织卖淫中伴随引诱、容留、介绍行为的处理分流（内部择一重 vs 组织外数罪并罚）。 -/
@[legal_auxiliary "第3条对组织内或组织外人员伴随引诱容留介绍行为的处理结果分类"]
inductive Art3ConcurrenceRoute where
  | heavierSingleCharge
  | combinedPunishment
  deriving DecidableEq, Repr

@[legal_model] def art3RouteOf : LegalModel (Bool → Art3ConcurrenceRoute) :=
  ⟨{ source := ⟨fashi2017_13Provision 3 "1",
       "在组织卖淫犯罪活动中，对被组织卖淫的人有引诱、容留、介绍卖淫行为的，依照处罚较重的规定定罪处罚。但是，对被组织卖淫的人以外的其他人有引诱、容留、介绍卖淫行为的，应当分别定罪，实行数罪并罚。"⟩
     methods := [.literal]
     conclusion := "对被组织卖淫者本身伴随引诱容留介绍时择一重罪；对被组织卖淫者以外的其他人实施时实行数罪并罚。"
     scopeNote := "参数 `targetsExternalPerson = false` 表示对象为被组织卖淫者，`true` 表示组织以外的人员。" },
   fun targetsExternalPerson =>
     if targetsExternalPerson then .combinedPunishment else .heavierSingleCharge⟩

/-- 第4条第2款：有营业执照场所一般保洁、收银、保安等仅领正常薪酬且无协助组织行为的，不认定为协助组织卖淫罪。 -/
@[legal_model] def art4OrdinaryStaffExcluded : LegalModel (Bool → Bool → Bool → Bool → Bool) :=
  ⟨{ source := ⟨fashi2017_13Provision 4 "2",
       "在具有营业执照的会所、洗浴中心等经营场所担任保洁员、收银员、保安员等，从事一般服务性、劳务性工作，仅领取正常薪酬，且无前款所列协助组织卖淫行为的，不认定为协助组织卖淫罪。"⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 4 "1",
         "明知他人实施组织卖淫犯罪活动而为其招募、运送人员或者充当保镖、打手、管账人等的，依照刑法第三百五十八条第四款的规定，以协助组织卖淫罪定罪处罚，不以组织卖淫罪的从犯论处。"⟩,
        .relatedProvision, "第1款排除按组织卖淫罪从犯论处，统一按协助组织卖淫罪定罪。"⟩]
     methods := [.literal]
     conclusion := "具营业执照场所内从事一般服务性劳务、仅领正常薪酬且无第1款协助行为四项齐备时，排除协助组织卖淫罪。"
     scopeNote := "是否属于“正常薪酬”属外部事实核定。" },
   fun licensedVenue generalService normalWageOnly noArt4Para1Act =>
     licensedVenue && generalService && normalWageOnly && noArt4Para1Act⟩

/-- 第5条：协助组织他人卖淫“情节严重”（非法获利50万元 = `50_000_000` 分）。 -/
@[legal_model] def art5AssistingSerious : LegalModel (Art2OrganizingSeriousFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2017_13Provision 5 "1",
       "协助组织他人卖淫，具有下列情形之一的，应当认定为刑法第三百五十八条第四款规定的“情节严重”："⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 5 "1.1", "（一）招募、运送卖淫人员累计达十人以上的；"⟩, .relatedProvision, "10人以上。"⟩,
       ⟨⟨fashi2017_13Provision 5 "1.2", "（二）招募、运送的卖淫人员中未成年人、孕妇、智障人员、患有严重性病的人累计达五人以上的；"⟩, .relatedProvision, "特殊群体5人以上。"⟩,
       ⟨⟨fashi2017_13Provision 5 "1.3", "（三）协助组织境外人员在境内卖淫或者协助组织境内人员出境卖淫的；"⟩, .relatedProvision, "跨境协助。"⟩,
       ⟨⟨fashi2017_13Provision 5 "1.4", "（四）非法获利人民币五十万元以上的；"⟩, .relatedProvision, "非法获利50万元。"⟩,
       ⟨⟨fashi2017_13Provision 5 "1.5", "（五）造成被招募、运送或者被组织卖淫的人自残、自杀或者其他严重后果的；"⟩, .relatedProvision, "严重后果。"⟩,
       ⟨⟨fashi2017_13Provision 5 "1.6", "（六）其他情节严重的情形。"⟩, .relatedProvision, "兜底。"⟩]
     methods := [.literal]
     conclusion := "协助组织卖淫情节严重的利润门槛为50万元（组织卖淫的一半），其余人数与跨境门槛与第2条同构。"
     scopeNote := "任一客观指标达标即确证；未达客观指标且兜底无明确否定时保持待查明。" },
   fun f =>
     let quant :=
       decide (10 ≤ f.totalWorkers) ||
       decide (5 ≤ f.specialGroupWorkers) ||
       f.crossBorder ||
       decide (50_000_000 ≤ f.illegalProfitFen)
     if quant then .established else f.causedSelfHarmOrSevere.or f.otherSerious⟩

theorem arts1_to_5_anchors_and_boundaries :
    art1OrganizingThreshold.provision.article = .ordinary 1 ∧
    art2OrganizingSerious.provision.article = .ordinary 2 ∧
    art3RouteOf.provision.article = .ordinary 3 ∧
    art4OrdinaryStaffExcluded.provision.article = .ordinary 4 ∧
    art5AssistingSerious.provision.article = .ordinary 5 ∧
    art1OrganizingThreshold.expected true 2 = false ∧
    art1OrganizingThreshold.expected true 3 = true ∧
    art3RouteOf.expected false = .heavierSingleCharge ∧
    art3RouteOf.expected true = .combinedPunishment ∧
    art4OrdinaryStaffExcluded.expected true true true true = true ∧
    art4OrdinaryStaffExcluded.expected true true true false = false ∧
    art2OrganizingSerious.expected ⟨9, 4, false, 99_999_999, .negated, .negated⟩ = .negated ∧
    art2OrganizingSerious.expected ⟨10, 0, false, 0, .negated, .negated⟩ = .established ∧
    art2OrganizingSerious.expected ⟨0, 5, false, 0, .negated, .negated⟩ = .established ∧
    art2OrganizingSerious.expected ⟨0, 0, true, 0, .negated, .negated⟩ = .established ∧
    art2OrganizingSerious.expected ⟨9, 4, false, 100_000_000, .negated, .negated⟩ = .established ∧
    art5AssistingSerious.expected ⟨9, 4, false, 49_999_999, .negated, .negated⟩ = .negated ∧
    art5AssistingSerious.expected ⟨10, 0, false, 0, .negated, .negated⟩ = .established ∧
    art5AssistingSerious.expected ⟨0, 5, false, 0, .negated, .negated⟩ = .established ∧
    art5AssistingSerious.expected ⟨0, 0, true, 0, .negated, .negated⟩ = .established ∧
    art5AssistingSerious.expected ⟨9, 4, false, 50_000_000, .negated, .negated⟩ = .established ∧
    art2OrganizingSerious.expected ⟨0, 0, false, 0, .undetermined, .negated⟩ = .undetermined := by
  decide

/-! ## 二、第6至7条：强迫卖淫情节严重（强迫幼女1人升格）与第358条第3款伴生强奸并罚桥接 -/

/-- 第6条第1款：强迫他人卖淫“情节严重”（强迫不满14周岁幼女1人即升格）。 -/
@[legal_model] structure Art6ForcingSeriousFacts where
  totalWorkers : Nat
  specialGroupWorkers : Nat
  forcedGirlUnder14 : Bool
  causedSelfHarmOrSevere : FactStatus
  otherSerious : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6ForcingSerious : LegalModel (Art6ForcingSeriousFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2017_13Provision 6 "1",
       "强迫他人卖淫，具有下列情形之一的，应当认定为刑法第三百五十八条第一款规定的“情节严重”："⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 6 "1.1", "（一）卖淫人员累计达五人以上的；"⟩, .relatedProvision, "5人以上。"⟩,
       ⟨⟨fashi2017_13Provision 6 "1.2", "（二）卖淫人员中未成年人、孕妇、智障人员、患有严重性病的人累计达三人以上的；"⟩, .relatedProvision, "特殊群体3人以上。"⟩,
       ⟨⟨fashi2017_13Provision 6 "1.3", "（三）强迫不满十四周岁的幼女卖淫的；"⟩, .relatedProvision, "强迫幼女1人即升格。"⟩,
       ⟨⟨fashi2017_13Provision 6 "1.4", "（四）造成被强迫卖淫的人自残、自杀或者其他严重后果的；"⟩, .relatedProvision, "严重后果。"⟩,
       ⟨⟨fashi2017_13Provision 6 "1.5", "（五）其他情节严重的情形。"⟩, .relatedProvision, "兜底。"⟩]
     methods := [.literal]
     conclusion := "强迫卖淫在一般累计≥5人、特殊群体≥3人或强迫不满14周岁幼女1人时即升格为“情节严重”。"
     scopeNote := "第6条第2款组织卖淫与强迫卖淫合并累计规则另作系统适用。" },
   fun f =>
     let quant :=
       decide (5 ≤ f.totalWorkers) ||
       decide (3 ≤ f.specialGroupWorkers) ||
       f.forcedGirlUnder14
     if quant then .established else f.causedSelfHarmOrSevere.or f.otherSerious⟩

/-- 第7条桥接定理：犯组织、强迫卖淫罪并有强奸等行为时，直连主干 `art358_3CombinedPunishmentRule` 强制数罪并罚；
涉未成年人时直连 `art358_2MinorAggravationRule` 从重处罚。 -/
@[legal_model] def art7CombinedWithRapeBridge :
    LegalModel (ProstitutionCombinedPunishmentFacts → FactStatus) :=
  ⟨{ source := ⟨fashi2017_13Provision 7 "1",
       "根据刑法第三百五十八条第三款的规定，犯组织、强迫卖淫罪，并有杀害、伤害、强奸、绑架等犯罪行为的，依照数罪并罚的规定处罚。协助组织卖淫行为人参与实施上述行为的，以共同犯罪论处。"⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 7 "2",
         "根据刑法第三百五十八条第二款的规定，组织、强迫未成年人卖淫的，应当从重处罚。"⟩,
        .relatedProvision, "涉未成年人从重。"⟩]
     methods := [.literal, .systematic]
     conclusion := "组织或强迫卖淫伴生杀害、伤害、强奸、绑架等犯罪行为时，严格依第358条第3款实行数罪并罚。"
     scopeNote := "未来重构性犯罪罪群时，须核校本接口所承接的严重性侵害范围，防止轻微违意行为溢出触发并罚。" },
   fun f => art358_3CombinedPunishmentRule.expected f⟩

theorem arts6_7_anchors_and_rape_joinder_bridge :
    art6ForcingSerious.provision.article = .ordinary 6 ∧
    art7CombinedWithRapeBridge.provision.article = .ordinary 7 ∧
    art6ForcingSerious.expected ⟨1, 1, true, .negated, .negated⟩ = .established ∧
    art6ForcingSerious.expected ⟨4, 2, false, .negated, .negated⟩ = .negated ∧
    art6ForcingSerious.expected ⟨5, 0, false, .negated, .negated⟩ = .established ∧
    art6ForcingSerious.expected ⟨0, 3, false, .negated, .negated⟩ = .established ∧
    art7CombinedWithRapeBridge.expected ⟨.established, .negated, .negated, .established, .negated, .negated⟩ = .established ∧
    art7CombinedWithRapeBridge.expected ⟨.established, .negated, .negated, .negated, .negated, .negated⟩ = .negated ∧
    art7CombinedWithRapeBridge.expected ⟨.established, .negated, .negated, .undetermined, .negated, .negated⟩ = .undetermined := by
  decide

/-! ## 三、第8至9条：引诱、容留、介绍卖淫门槛与引诱幼女独立并罚 -/

/-- 第8条第1款：引诱、容留、介绍他人卖淫入罪五档（非法获利1万元 = `1_000_000` 分）。 -/
@[legal_model] structure Art8SolicitingFacts where
  inducedCount : Nat
  harboredOrIntroducedCount : Nat
  harboredOrIntroducedSpecial : Nat
  priorAdminPenaltyWithinYear : Bool
  harboredOrIntroducedAgain : Bool
  illegalProfitFen : Nat
  deriving DecidableEq, Repr

@[legal_model] def art8SolicitingThreshold : LegalModel (Art8SolicitingFacts → Bool) :=
  ⟨{ source := ⟨fashi2017_13Provision 8 "1",
       "引诱、容留、介绍他人卖淫，具有下列情形之一的，应当依照刑法第三百五十九条第一款的规定定罪处罚："⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 8 "1.1", "（一）引诱他人卖淫的；"⟩, .relatedProvision, "引诱1人即入罪。"⟩,
       ⟨⟨fashi2017_13Provision 8 "1.2", "（二）容留、介绍二人以上卖淫的；"⟩, .relatedProvision, "容留介绍2人以上。"⟩,
       ⟨⟨fashi2017_13Provision 8 "1.3", "（三）容留、介绍未成年人、孕妇、智障人员、患有严重性病的人卖淫的；"⟩, .relatedProvision, "特殊群体1人即入罪。"⟩,
       ⟨⟨fashi2017_13Provision 8 "1.4", "（四）一年内曾因引诱、容留、介绍卖淫行为被行政处罚，又实施容留、介绍卖淫行为的；"⟩, .relatedProvision, "一年内再犯。"⟩,
       ⟨⟨fashi2017_13Provision 8 "1.5", "（五）非法获利人民币一万元以上的。"⟩, .relatedProvision, "非法获利1万元。"⟩]
     methods := [.literal]
     conclusion := "满足引诱≥1、容留介绍≥2、特殊群体≥1、一年内受行政处罚后再犯或非法获利≥10,000元任一条件即入第359条第1款。"
     scopeNote := "第8条第3款明定是否以营利为目的不影响犯罪成立。" },
   fun f =>
     decide (1 ≤ f.inducedCount) ||
     decide (2 ≤ f.harboredOrIntroducedCount) ||
     decide (1 ≤ f.harboredOrIntroducedSpecial) ||
     (f.priorAdminPenaltyWithinYear && f.harboredOrIntroducedAgain) ||
     decide (1_000_000 ≤ f.illegalProfitFen)⟩

/-- 第8条第4至5款：引诱幼女卖淫与引诱其他人员卖淫并存时的独立并罚路由。 -/
@[legal_auxiliary "第8条第4至5款引诱对象组合对应的定罪路由分类"]
inductive Art8GirlJoinderOutcome where
  | noArt359Inducing
  | art359_1Only
  | art359_2Only
  | art359_2And359_1Combined
  deriving DecidableEq, Repr

@[legal_model] def art8GirlJoinderRoute : LegalModel (Bool → Bool → Art8GirlJoinderOutcome) :=
  ⟨{ source := ⟨fashi2017_13Provision 8 "5",
       "被引诱卖淫的人员中既有不满十四周岁的幼女，又有其他人员的，分别以引诱幼女卖淫罪和引诱卖淫罪定罪，实行并罚。"⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 8 "4",
         "引诱不满十四周岁的幼女卖淫的，依照刑法第三百五十九条第二款的规定，以引诱幼女卖淫罪定罪处罚。"⟩,
        .relatedProvision, "单引诱幼女依第359条第2款。"⟩]
     methods := [.literal, .systematic]
     conclusion := "引诱对象含不满14周岁幼女及其他人员时分别定引诱幼女卖淫罪（第359条第2款）与引诱卖淫罪（第359条第1款）并罚。"
     scopeNote := "衔接主干 `SolicitingProstitutionCrimes.art359_2Elements`。" },
   fun inducedGirlUnder14 inducedOtherPerson =>
     match inducedGirlUnder14, inducedOtherPerson with
     | true, true => .art359_2And359_1Combined
     | true, false => .art359_2Only
     | false, true => .art359_1Only
     | false, false => .noArt359Inducing⟩

/-- 第9条：引诱、容留、介绍他人卖淫“情节严重”（获利5万元 = `5_000_000` 分）。 -/
@[legal_model] def art9SolicitingSerious : LegalModel (Nat → Nat → Nat → Nat → Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fashi2017_13Provision 9 "1",
       "引诱、容留、介绍他人卖淫，具有下列情形之一的，应当认定为刑法第三百五十九条第一款规定的“情节严重”："⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 9 "1.1", "（一）引诱五人以上或者引诱、容留、介绍十人以上卖淫的；"⟩, .relatedProvision, "引诱5人或合计10人。"⟩,
       ⟨⟨fashi2017_13Provision 9 "1.2", "（二）引诱三人以上的未成年人、孕妇、智障人员、患有严重性病的人卖淫，或者引诱、容留、介绍五人以上该类人员卖淫的；"⟩, .relatedProvision, "特殊群体引诱3人或合计5人。"⟩,
       ⟨⟨fashi2017_13Provision 9 "1.3", "（三）非法获利人民币五万元以上的；"⟩, .relatedProvision, "非法获利5万元。"⟩,
       ⟨⟨fashi2017_13Provision 9 "1.4", "（四）其他情节严重的情形。"⟩, .relatedProvision, "兜底。"⟩]
     methods := [.literal]
     conclusion := "满足第9条第1至3项任一数量或5万元获利门槛即构成情节严重；否则取决于其他情节严重兜底状态。"
     scopeNote := "不替代第1至3项之外的兜底裁量。" },
   fun induced total specialInduced specialTotal profitFen otherSerious =>
     let quant :=
       decide (5 ≤ induced) || decide (10 ≤ total) ||
       decide (3 ≤ specialInduced) || decide (5 ≤ specialTotal) ||
       decide (5_000_000 ≤ profitFen)
     if quant then .established else otherSerious⟩

theorem arts8_9_anchors_and_boundaries :
    art8SolicitingThreshold.provision.article = .ordinary 8 ∧
    art8GirlJoinderRoute.provision.article = .ordinary 8 ∧
    art9SolicitingSerious.provision.article = .ordinary 9 ∧
    art8SolicitingThreshold.expected ⟨0, 1, 0, false, false, 999_999⟩ = false ∧
    art8SolicitingThreshold.expected ⟨1, 0, 0, false, false, 0⟩ = true ∧
    art8SolicitingThreshold.expected ⟨0, 2, 0, false, false, 0⟩ = true ∧
    art8SolicitingThreshold.expected ⟨0, 0, 1, false, false, 0⟩ = true ∧
    art8SolicitingThreshold.expected ⟨0, 0, 0, true, true, 0⟩ = true ∧
    art8SolicitingThreshold.expected ⟨0, 0, 0, false, false, 1_000_000⟩ = true ∧
    art8GirlJoinderRoute.expected true true = .art359_2And359_1Combined ∧
    art8GirlJoinderRoute.expected true false = .art359_2Only ∧
    art8GirlJoinderRoute.expected false true = .art359_1Only ∧
    art8GirlJoinderRoute.expected false false = .noArt359Inducing ∧
    art9SolicitingSerious.expected 4 9 2 4 4_999_999 .negated = .negated ∧
    art9SolicitingSerious.expected 5 0 0 0 0 .negated = .established ∧
    art9SolicitingSerious.expected 0 10 0 0 0 .negated = .established ∧
    art9SolicitingSerious.expected 0 0 3 0 0 .negated = .established ∧
    art9SolicitingSerious.expected 0 0 0 5 0 .negated = .established ∧
    art9SolicitingSerious.expected 0 0 0 0 5_000_000 .negated = .established ∧
    art9SolicitingSerious.expected 0 0 0 0 0 .undetermined = .undetermined := by
  decide

/-! ## 四、第11至13条：传播性病明知、HIV 致染重伤转第234条第2款与2倍罚金底线 -/

/-- 第12条第2款：明知感染 HIV 而卖淫嫖娼或故意不采取防范措施发生性关系致人感染的，认定“重伤”并转依第234条第2款故意伤害罪定罪。 -/
@[legal_model] def art12HivTransmissionSeriousInjury :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fashi2017_13Provision 12 "2",
       "具有下列情形之一，致使他人感染艾滋病病毒的，认定为刑法第九十五条第三项“其他对于人身健康有重大伤害”所指的“重伤”，依照刑法第二百三十四条第二款的规定，以故意伤害罪定罪处罚："⟩
     supporting := [
       ⟨⟨fashi2017_13Provision 12 "2.1", "（一）明知自己感染艾滋病病毒而卖淫、嫖娼的；"⟩, .relatedProvision, "第1项。"⟩,
       ⟨⟨fashi2017_13Provision 12 "2.2", "（二）明知自己感染艾滋病病毒，故意不采取防范措施而与他人发生性关系的。"⟩, .relatedProvision, "第2项。"⟩,
       ⟨⟨fashi2017_13Provision 11 "3",
         "刑法第三百六十条规定所称的“严重性病”，包括梅毒、淋病等。其它性病是否认定为“严重性病”，应当根据《中华人民共和国传染病防治法》《性病防治管理办法》的规定，在国家卫生与计划生育委员会规定实行性病监测的性病范围内，依照其危害、特点与梅毒、淋病相当的原则，从严掌握。"⟩,
        .companionNorm, "第11条第3款所称“国家卫生与计划生育委员会”已于2018年更名为国家卫生健康委员会。"⟩]
     methods := [.literal, .systematic]
     conclusion := "明知自己感染艾滋病病毒，通过卖淫嫖娼或故意不采取防范措施发生性关系并致使他人感染的，按重伤依刑法第234条第2款故意伤害罪定罪。"
     scopeNote := "第11条第3款所载机构名“国家卫生与计划生育委员会”属2017年发布当时名称，2018年机构改革已更名为国家卫生健康委员会；衔接主干 `VenerealDiseaseProstitutionCrime.art360Elements`。" },
   fun knowsHiv prostitutionOrSolicit intentionalNoPrecaution transmitted =>
     FactStatus.all [knowsHiv, prostitutionOrSolicit.or intentionalNoPrecaution, transmitted]⟩

/-- 第13条第1款：犯组织、强迫、引诱、容留、介绍卖淫罪的，应当依法判处犯罪所得二倍以上的罚金（整数分）。 -/
@[legal_model] def art13FineFloorFen : LegalModel (Nat → Nat) :=
  ⟨{ source := ⟨fashi2017_13Provision 13 "1",
       "犯组织、强迫、引诱、容留、介绍卖淫罪的，应当依法判处犯罪所得二倍以上的罚金。共同犯罪的，对各共同犯罪人合计判处的罚金应当在犯罪所得的二倍以上。"⟩
     methods := [.literal]
     conclusion := "拟判罚金（共同犯罪为合计罚金）最低不少于犯罪所得的二倍（`2 * proceedsFen`）。"
     scopeNote := "金额单位为人民币整数分；第13条第2款另规定被判处无期徒刑的应当并处没收财产。" },
   fun proceedsFen => 2 * proceedsFen⟩

theorem art12_art13_anchors_and_edges (kh ps np tr : FactStatus) :
    art12HivTransmissionSeriousInjury.provision.article = .ordinary 12 ∧
    art13FineFloorFen.provision.article = .ordinary 13 ∧
    (art12HivTransmissionSeriousInjury.expected kh ps np tr = .established ↔
      kh = .established ∧ (ps = .established ∨ np = .established) ∧ tr = .established) ∧
    (art12HivTransmissionSeriousInjury.expected kh ps np tr = .negated ↔
      kh = .negated ∨ (ps = .negated ∧ np = .negated) ∨ tr = .negated) ∧
    art13FineFloorFen.expected 500_000 = 1_000_000 := by
  refine ⟨rfl, rfl, ?_, ?_, by decide⟩
  · unfold art12HivTransmissionSeriousInjury
    simp only [FactStatus.all, FactStatus.and_eq_established_iff,
      FactStatus.or_eq_established_iff, and_true]
  · unfold art12HivTransmissionSeriousInjury
    simp only [FactStatus.all, FactStatus.and_eq_negated_iff,
      FactStatus.or_eq_negated_iff, reduceCtorEq, or_false]

theorem art12_undetermined_witness_and_art360_bridge :
    art12HivTransmissionSeriousInjury.expected .established .established .negated .undetermined = .undetermined ∧
    art360Elements.expected ⟨.established, .established, .negated⟩ = .established := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.ProstitutionCrimesInterp
