import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Criminal.GeneralProvisions.AbuseOfFamilyMembersCrime
import CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense

/-!
# 《关于依法办理家庭暴力犯罪案件的意见》（法发〔2015〕4号）核心规则与跨法桥接

主法源：《最高人民法院 最高人民检察院 公安部 司法部关于依法办理家庭暴力犯罪案件的意见》
（`法发〔2015〕4号`，2015-03-02 印发，全文 25 项；待登记标识 `fafa_2015_4`，版本键 `"2015-03-02"`）。
官方原文：`https://www.spp.gov.cn/flfg/201503/t20150305_92175.shtml`。

避撞与桥接声明：与在审《反家庭暴力法》条文 PR 保持零重叠；
桥接仓库既有主干模块 `AbuseOfFamilyMembersCrime`（《刑法》第 260 条虐待罪）与
`PersonalRightsAndSelfDefense`（《刑法》第 20 条正当防卫与防卫过当）。

阅读与核验导航：
1. **第 6、9 项（刑治民三轨分流与弱势被害人代为告诉）**；
2. **第 17 项（虐待罪 vs 故意伤害/杀人 & 遗弃罪 vs 故意杀人精细分界）**；
3. **第 19–20 项（反家暴正当防卫、防卫过当与长期家暴“情节较轻”条件性从宽）**；
4. **第 22–23 项（告知申请撤销监护资格及违反人身安全保护裁定构成犯罪追刑责）**。

模型边界：本模块仅刻画《法发〔2015〕4号》文本结构、罪名分界与条件性主干桥接关系，
不替代司法机关对“手段残忍”“情节不是特别恶劣”及“既往家暴严重程度”等综合情节的事实认定。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.DomesticViolenceCriminalOpinion2015

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.CriminalAbuseOfFamilyMembers
open CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense

/-! ## 一、第 6、9 项：刑治民三轨分流与弱势被害人代为告诉 -/

/-- 第 6 项分流输出标签。 -/
@[legal_auxiliary "第6项家庭暴力案件三轨分流输出标签（非制定法独立枚举）"]
inductive DvTrackOutcome where
  | criminalProceeding
  | publicSecurityWithCivilAndMediationNotice
  | undeterminedTrack
  deriving DecidableEq, Repr

/-- 第 6 项：构成犯罪进入刑事程序；不构成犯罪而属违反治安管理行为的移送公安并告知调解与民事诉讼。 -/
@[legal_model] def art6DvTrackRouting :
    LegalModel (FactStatus → FactStatus → DvTrackOutcome) :=
  ⟨{ source := ⟨⟨.pending "fafa_2015_4" "最高人民法院、最高人民检察院、公安部、司法部关于依法办理家庭暴力犯罪案件的意见",
         "2015-03-02", .ordinary 6, "2"⟩,
       "经审查，对于家庭暴力行为尚未构成犯罪，但属于违反治安管理行为的，应当将案件移送公安机关，依照治安管理处罚法的规定进行处理，同时告知被害人可以向人民调解委员会提出申请，或者向人民法院提起民事诉讼，要求施暴人承担停止侵害、赔礼道歉、赔偿损失等民事责任。"⟩
     methods := [.literal]
     conclusion := "构成犯罪者走刑事轨道；尚未构成犯罪但属违反治安管理行为者移送公安并同步告知人民调解与民事诉讼救济。"
     scopeNote := "仅核第 6 项分流门控，不替代刑事立案实质审查。" },
   fun constitutesCrime isPublicSecurityViolation =>
     match constitutesCrime with
     | .established => .criminalProceeding
     | .negated =>
       match isPublicSecurityViolation with
       | .established => .publicSecurityWithCivilAndMediationNotice
       | .negated | .undetermined => .undeterminedTrack
     | .undetermined => .undeterminedTrack⟩

/-- 第 9 项：法定代理人/近亲属代为告诉与人民检察院代为告诉（无/限制行为能力人或告诉才处理案件受强制威吓）。 -/
@[legal_model] def art9ProxyProsecutionAllowed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fafa_2015_4" "最高人民法院、最高人民检察院、公安部、司法部关于依法办理家庭暴力犯罪案件的意见",
         "2015-03-02", .ordinary 9, "1"⟩,
       "对于家庭暴力犯罪自诉案件，被害人无法告诉或者不能亲自告诉的，其法定代理人、近亲属可以告诉或者代为告诉；被害人是无行为能力人、限制行为能力人，其法定代理人、近亲属没有告诉或者代为告诉的，人民检察院可以告诉；侮辱、暴力干涉婚姻自由等告诉才处理的案件，被害人因受强制、威吓无法告诉的，人民检察院也可以告诉。人民法院对告诉或者代为告诉的，应当依法受理。"⟩
     methods := [.literal]
     conclusion := "返回（法定代理人/近亲属可代为告诉，人民检察院可告诉）双输出；受强制威吓支路须合取“告诉才处理的案件”要件。"
     scopeNote := "不替代自诉案件范围界定。" },
   fun victimUnableToTell isIncapableOrLimited guardianNotTelling isTellOnlyCase coercedOrThreatened =>
     let relativeProxy := victimUnableToTell
     let procuratorProxy :=
       (isIncapableOrLimited.and guardianNotTelling).or (isTellOnlyCase.and coercedOrThreatened)
     (relativeProxy, procuratorProxy)⟩

theorem art6_art9_verified :
    art6DvTrackRouting.expected .established .negated = .criminalProceeding ∧
    art6DvTrackRouting.expected .negated .established = .publicSecurityWithCivilAndMediationNotice ∧
    art6DvTrackRouting.expected .negated .negated = .undeterminedTrack ∧
    art6DvTrackRouting.expected .undetermined .established = .undeterminedTrack ∧
    art9ProxyProsecutionAllowed.expected .established .negated .negated .negated .negated =
      (.established, .negated) ∧
    art9ProxyProsecutionAllowed.expected .negated .established .established .negated .negated =
      (.negated, .established) ∧
    art9ProxyProsecutionAllowed.expected .negated .negated .negated .established .established =
      (.negated, .established) ∧
    art9ProxyProsecutionAllowed.expected .negated .negated .negated .negated .established =
      (.negated, .negated) ∧
    art9ProxyProsecutionAllowed.expected .negated .established .negated .negated .negated =
      (.negated, .negated) := by
  decide

/-! ## 二、第 17 项：虐待罪 vs 故意伤害/杀人 & 遗弃罪 vs 故意杀人 -/

/-- 第 17 项虐待与遗弃定罪分界输出标签。 -/
@[legal_auxiliary "第17项虐待罪/遗弃罪与故意伤害杀人分界输出标签（非制定法独立枚举）"]
inductive Art17ChargeBoundary where
  | abuseAggravatedTier
  | intentionalInjuryOrHomicide
  | abandonmentCrime
  | intentionalHomicide
  | undeterminedCharge
  deriving DecidableEq, Repr

/-- 第 17 项虐待罪“情节恶劣”四类情形并桥接主干 `art260AbuseElements` 与 `art260PenaltyTiers`。 -/
@[legal_model] def art17AbuseAggravatedCircumstances :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fafa_2015_4" "最高人民法院、最高人民检察院、公安部、司法部关于依法办理家庭暴力犯罪案件的意见",
         "2015-03-02", .ordinary 17, "1"⟩,
       "采取殴打、冻饿、强迫过度劳动、限制人身自由、恐吓、侮辱、谩骂等手段，对家庭成员的身体和精神进行摧残、折磨，是实践中较为多发的虐待性质的家庭暴力。根据司法实践，具有虐待持续时间较长、次数较多；虐待手段残忍；虐待造成被害人轻微伤或者患较严重疾病；对未成年人、老年人、残疾人、孕妇、哺乳期妇女、重病患者实施较为严重的虐待行为等情形，属于刑法第二百六十条第一款规定的虐待“情节恶劣”，应当依法以虐待罪定罪处罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "具有长期多次、手段残忍、造成轻微伤或较重疾病、对弱势群体实施较严重虐待任一情形时，满足第 260 条第 1 款“情节恶劣”。"
     scopeNote := "桥接主干 `AbuseOfFamilyMembersCrime.art260AbuseElements`。" },
   fun longRepeated cruelMeans minorInjuryOrDisease vulnerableVictim =>
     longRepeated.or (cruelMeans.or (minorInjuryOrDisease.or vulnerableVictim))⟩

/-- 第 17 项第 2 段：虐待致重伤/死亡与故意伤害、故意杀人分界。 -/
@[legal_model] def art17AbuseVsIntentionalHarm :
    LegalModel (FactStatus → FactStatus → FactStatus → Art17ChargeBoundary) :=
  ⟨{ source := ⟨⟨.pending "fafa_2015_4" "最高人民法院、最高人民检察院、公安部、司法部关于依法办理家庭暴力犯罪案件的意见",
         "2015-03-02", .ordinary 17, "2"⟩,
       "准确区分虐待犯罪致人重伤、死亡与故意伤害、故意杀人犯罪致人重伤、死亡的界限，要根据被告人的主观故意、所实施的暴力手段与方式、是否立即或者直接造成被害人伤亡后果等进行综合判断。对于被告人主观上不具有侵害被害人健康或者剥夺被害人生命的故意，而是出于追求被害人肉体和精神上的痛苦，长期或者多次实施虐待行为，逐渐造成被害人身体损害，过失导致被害人重伤或者死亡的；或者因虐待致使被害人不堪忍受而自残、自杀，导致重伤或者死亡的，属于刑法第二百六十条第二款规定的虐待“致使被害人重伤、死亡”，应当以虐待罪定罪处罚。对于被告人虽然实施家庭暴力呈现出经常性、持续性、反复性的特点，但其主观上具有希望或者放任被害人重伤或者死亡的故意，持凶器实施暴力，暴力手段残忍，暴力程度较强，直接或者立即造成被害人重伤或者死亡的，应当以故意伤害罪或者故意杀人罪定罪处罚。"⟩
     methods := [.literal]
     conclusion := "希望/放任重伤或死亡且持凶器残忍暴力直接立即致伤亡定故意伤害/杀人；否则若系长期虐待过失致重伤死亡或不堪忍受自残自杀则归虐待罪加重档。"
     scopeNote := "仅在重伤或死亡结果已发生之评价切片内适用。" },
   fun intentHarmOrDeathWithWeapon negligentLongAbuse selfHarmOrSuicide =>
     match intentHarmOrDeathWithWeapon with
     | .established => .intentionalInjuryOrHomicide
     | .negated =>
       match negligentLongAbuse.or selfHarmOrSuicide with
       | .established => .abuseAggravatedTier
       | .negated | .undetermined => .undeterminedCharge
     | .undetermined => .undeterminedCharge⟩

/-- 第 17 项第 4 段：遗弃罪与故意杀人罪分界。 -/
@[legal_model] def art17AbandonmentVsHomicide :
    LegalModel (FactStatus → FactStatus → Art17ChargeBoundary) :=
  ⟨{ source := ⟨⟨.pending "fafa_2015_4" "最高人民法院、最高人民检察院、公安部、司法部关于依法办理家庭暴力犯罪案件的意见",
         "2015-03-02", .ordinary 17, "4"⟩,
       "准确区分遗弃罪与故意杀人罪的界限，要根据被告人的主观故意、所实施行为的时间与地点、是否立即造成被害人死亡，以及被害人对被告人的依赖程度等进行综合判断。对于只是为了逃避扶养义务，并不希望或者放任被害人死亡，将生活不能自理的被害人弃置在福利院、医院、派出所等单位或者广场、车站等行人较多的场所，希望被害人得到他人救助的，一般以遗弃罪定罪处罚。对于希望或者放任被害人死亡，不履行必要的扶养义务，致使被害人因缺乏生活照料而死亡，或者将生活不能自理的被害人带至荒山野岭等人迹罕至的场所扔弃，使被害人难以得到他人救助的，应当以故意杀人罪定罪处罚。"⟩
     methods := [.literal]
     conclusion := "希望或放任死亡或弃置人迹罕至处难以获救定故意杀人；仅逃避扶养义务且弃置易获救助场所一般定遗弃罪。"
     scopeNote := "“一般以遗弃罪定罪处罚”系一般规则，不排除个案另定他罪；不替代具体时间地点与依赖程度之综合事实认定。" },
   fun intentDeathOrRemotePlace evadeDutyAtPublicPlace =>
     match intentDeathOrRemotePlace with
     | .established => .intentionalHomicide
     | .negated =>
       match evadeDutyAtPublicPlace with
       | .established => .abandonmentCrime
       | .negated | .undetermined => .undeterminedCharge
     | .undetermined => .undeterminedCharge⟩

theorem art17_charge_boundaries_and_art260_bridge :
    art260AbuseElements.expected
      ⟨.established, art17AbuseAggravatedCircumstances.expected .established .negated .negated .negated⟩ =
      .established ∧
    (art260PenaltyTiers.expected ⟨.established, .established, .negated⟩).2 = .established ∧
    art17AbuseVsIntentionalHarm.expected .established .negated .negated = .intentionalInjuryOrHomicide ∧
    art17AbuseVsIntentionalHarm.expected .negated .established .negated = .abuseAggravatedTier ∧
    art17AbuseVsIntentionalHarm.expected .negated .negated .established = .abuseAggravatedTier ∧
    art17AbuseVsIntentionalHarm.expected .negated .negated .negated = .undeterminedCharge ∧
    art17AbandonmentVsHomicide.expected .established .negated = .intentionalHomicide ∧
    art17AbandonmentVsHomicide.expected .negated .established = .abandonmentCrime ∧
    art17AbandonmentVsHomicide.expected .negated .negated = .undeterminedCharge := by
  decide

/-! ## 三、第 19–20 项：反家暴正当防卫桥接与长期家暴“情节较轻”从宽 -/

/-- 第 19 项：在一般防卫基础前提成立下，桥接主干 `evaluateArt20SelfDefense`。 -/
@[legal_model] def art19DvSelfDefenseBridge :
    LegalModel (Art20DefenseFacts → Option Art20DefenseEvaluation) :=
  ⟨{ source := ⟨⟨.pending "fafa_2015_4" "最高人民法院、最高人民检察院、公安部、司法部关于依法办理家庭暴力犯罪案件的意见",
         "2015-03-02", .ordinary 19, "1"⟩,
       "准确认定对家庭暴力的正当防卫。为了使本人或者他人的人身权利免受不法侵害，对正在进行的家庭暴力采取制止行为，只要符合刑法规定的条件，就应当依法认定为正当防卫，不负刑事责任。防卫行为造成施暴人重伤、死亡，且明显超过必要限度，属于防卫过当，应当负刑事责任，但是应当减轻或者免除处罚。"⟩
     methods := [.literal, .systematic]
     conclusion := "在一般防卫前提成立下，未同时具备明显超限与重大损害者免责；双要件齐备属防卫过当，应当减轻或免除处罚。"
     scopeNote := "第 19 项第 2 段明确认定“明显超过必要限度”须结合既往家庭暴力严重程度等综合判断，不替代个案限度评估。" },
   fun f => evaluateArt20SelfDefense.expected f⟩

/-- 第 20 项：长期遭受家庭暴力反击案件的酌情从宽与刑法第 232 条“情节较轻”条件性认定门控。 -/
@[legal_model] def art20LongTermDvMitigation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fafa_2015_4" "最高人民法院、最高人民检察院、公安部、司法部关于依法办理家庭暴力犯罪案件的意见",
         "2015-03-02", .ordinary 20, "1"⟩,
       "充分考虑案件中的防卫因素和过错责任。对于长期遭受家庭暴力后，在激愤、恐惧状态下为了防止再次遭受家庭暴力，或者为了摆脱家庭暴力而故意杀害、伤害施暴人，被告人的行为具有防卫因素，施暴人在案件起因上具有明显过错或者直接责任的，可以酌情从宽处罚。对于因遭受严重家庭暴力，身体、精神受到重大损害而故意杀害施暴人；或者因不堪忍受长期家庭暴力而故意杀害施暴人，犯罪情节不是特别恶劣，手段不是特别残忍的，可以认定为刑法第二百三十二条规定的故意杀人“情节较轻”。在服刑期间确有悔改表现的，可以根据其家庭情况，依法放宽减刑的幅度，缩短减刑的起始时间与间隔时间；符合假释条件的，应当假释。被杀害施暴人的近亲属表示谅解的，在量刑、减刑、假释时应当予以充分考虑。"⟩
     methods := [.literal]
     conclusion := "返回（可以酌情从宽处罚，可以认定故意杀人“情节较轻”）双输出。"
     scopeNote := "参数 `abuserClearFaultOrDirectResp` 涵盖“明显过错或者直接责任”；“情节较轻”分支须同时合取“犯罪情节不是特别恶劣”与“手段不是特别残忍”。" },
   fun hasDefenseFactor abuserClearFaultOrDirectResp severeLongTermDv notEspeciallyBadCircumstances notEspeciallyCruel =>
     (hasDefenseFactor.and abuserClearFaultOrDirectResp,
      severeLongTermDv.and (notEspeciallyBadCircumstances.and notEspeciallyCruel))⟩

theorem art19_art20_verified :
    art19DvSelfDefenseBridge.expected
      ⟨some .selfRights, .established, .established, .established,
       .negated, none, .negated, .established, .negated⟩ =
      some ⟨.ordinaryJustifiableDefenseExempt, .established, false⟩ ∧
    art19DvSelfDefenseBridge.expected
      ⟨some .selfRights, .established, .established, .established,
       .negated, none, .established, .established, .established⟩ =
      some ⟨.excessiveDefenseMandatoryMitigationOrExemption, .negated, true⟩ ∧
    art20LongTermDvMitigation.expected .established .established .established .established .established =
      (.established, .established) ∧
    art20LongTermDvMitigation.expected .established .negated .established .established .negated =
      (.negated, .negated) ∧
    art20LongTermDvMitigation.expected .established .established .established .negated .established =
      (.established, .negated) ∧
    art20LongTermDvMitigation.expected .negated .established .established .established .established =
      (.negated, .established) := by
  decide

/-! ## 四、第 22–23 项：告知申请撤销监护资格与违抗人身安全保护裁定追责 -/

/-- 第 22–23 项保护令与监护资格撤销协同门控（不含第 21 项禁止令）。 -/
@[legal_model] def art22_23ProtectiveMeasuresAndGuardianshipRevocation :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.pending "fafa_2015_4" "最高人民法院、最高人民检察院、公安部、司法部关于依法办理家庭暴力犯罪案件的意见",
         "2015-03-02", .ordinary 23, "1"⟩,
       "充分运用人身安全保护措施。人民法院为了保护被害人的人身安全，避免其再次受到家庭暴力的侵害，可以根据申请，依照民事诉讼法等法律的相关规定，作出禁止施暴人再次实施家庭暴力、禁止接近被害人、迁出被害人的住所等内容的裁定。对于施暴人违反裁定的行为，如对被害人进行威胁、恐吓、殴打、伤害、杀害，或者未经被害人同意拒不迁出住所的，人民法院可以根据情节轻重予以罚款、拘留；构成犯罪的，应当依法追究刑事责任。"⟩
     supporting := [
       ⟨⟨⟨.pending "fafa_2015_4" "最高人民法院、最高人民检察院、公安部、司法部关于依法办理家庭暴力犯罪案件的意见",
            "2015-03-02", .ordinary 22, "1"⟩,
         "告知申请撤销施暴人的监护资格。人民法院、人民检察院、公安机关对于监护人实施家庭暴力，严重侵害被监护人合法权益的，在必要时可以告知被监护人及其他有监护资格的人员、单位，向人民法院提出申请，要求撤销监护人资格，依法另行指定监护人。"⟩,
        .relatedProvision, "第 22 项确立监护人严重家暴时告知申请撤销监护资格机制。"⟩]
     methods := [.literal]
     conclusion := "返回（可告知申请撤销监护资格，违反保护裁定构成犯罪追刑责）双输出。"
     scopeNote := "仅建模第 22–23 项对应输出（第 23 项罚款、拘留与第 21 项禁止令不在本函数内建模）；不替代《民法典》第 36 条监护撤销实质审查。" },
   fun guardianSevereHarm breachConstitutesCrime =>
     (guardianSevereHarm, breachConstitutesCrime)⟩

theorem art22_23_verified :
    art22_23ProtectiveMeasuresAndGuardianshipRevocation.expected .established .established =
      (.established, .established) ∧
    art22_23ProtectiveMeasuresAndGuardianshipRevocation.expected .negated .established =
      (.negated, .established) ∧
    art22_23ProtectiveMeasuresAndGuardianshipRevocation.expected .established .negated =
      (.established, .negated) := by
  decide

theorem anchor_locations :
    art6DvTrackRouting.provision.article = .ordinary 6 ∧
    art9ProxyProsecutionAllowed.provision.article = .ordinary 9 ∧
    art17AbuseAggravatedCircumstances.provision.article = .ordinary 17 ∧
    art17AbuseVsIntentionalHarm.provision.article = .ordinary 17 ∧
    art17AbandonmentVsHomicide.provision.article = .ordinary 17 ∧
    art19DvSelfDefenseBridge.provision.article = .ordinary 19 ∧
    art20LongTermDvMitigation.provision.article = .ordinary 20 ∧
    art22_23ProtectiveMeasuresAndGuardianshipRevocation.provision.article = .ordinary 23 ∧
    (art22_23ProtectiveMeasuresAndGuardianshipRevocation.supporting.map (fun s => s.provision.article)) =
      [.ordinary 22] := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.DomesticViolenceCriminalOpinion2015
