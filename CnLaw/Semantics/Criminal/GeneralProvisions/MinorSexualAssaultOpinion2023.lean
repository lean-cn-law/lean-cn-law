import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense
import CnLaw.Semantics.Social.MinorsProtectionLaw.LegalLiability

/-!
# 《最高人民法院、最高人民检察院、公安部、司法部关于办理性侵害未成年人刑事案件的意见》（2023年）形式化模型

主法源：《最高人民法院 最高人民检察院 公安部 司法部关于办理性侵害未成年人刑事案件的意见》
（2023年5月24日四部委联合印发，2023年5月25日最高人民检察院官网发布，2023年6月1日起施行，
同时废止2013年《关于依法惩治性侵害未成年人犯罪的意见》`法发〔2013〕12号`；待登记标识 `fayan_2023_minor_sexual`）。
官方文本来源：`https://www.spp.gov.cn/spp/xwfbh/wsfbt/202305/t20230525_614843.shtml`（全6部分共40条）。

阅读与核验导航：
1. **第1至4条（总则：罪名范围、三大基本原则与专业化办案）**：
   精确刻画第1条列举的9项典型性侵害未成年人罪名、第2条从严惩处/最有利于未成年人/双向保护原则，
   以及第3条女性被害人案件须有女性工作人员参与的硬规则。
2. **第5至7条、第9条、第16条（立案门控、管辖不明先立案、监督立案与严格保密）**：
   刻画第5条直接立案四情形（原则上7日内审查）、第6条紧急措施不问管辖、第7条管辖不明先立案后移送、
   第9条监督立案闭环与第16条对外公开文书不得披露身份信息及推断资料的硬红线。
3. **第17至18条（幼女“明知”推定与公共场所“当众”判定）**：
   精确锚定 `< 12` 岁无条件认定明知与 `12 ≤ age < 14` 岁结合体征言谈等综合认定规则，
   以及第18条“有其他多人在场、不论是否实际看到”即构成“当众”的判定边界。
4. **第23至24条、第30至31条（一次询问、同步录音录像与综合意志判断）**：
   刻画询问女性未成年被害人必由女性工作人员进行、原则上一次询问与例外重询门控、
   第30条非亲历不可知细节采信及笔录与录像不一致时的客观核定、第31条14周岁以上被害人真实意志综合判断。
5. **第33至35条、第37至40条（HIV阻断、亲权救济、强制报告/入职查询桥接与新旧规范替代）**：
   桥接 `CnLaw.Semantics.Social.MinorsProtectionLaw.LegalLiability` 的
   `art117MandatoryReportSanction`（第117条强制报告失职处分）、
   `art118GuardianMisconductEscalation`（第118条训诫与家庭教育指导）与
   `art126CloseContactQueryPenalty`（第126条入职查询义务与罚则），
   并形式化第40条 2023-06-01 施行日对 `法发〔2013〕12号` 的时间替代规则。

模型边界：本模块忠实刻画2023年四部委《意见》的规则结构、门控条件与跨法衔接接口，
不替代司法机关对“其他证据”“排除合理怀疑”“综合判断”等个案评价性要件的事实认定。
-/

namespace CnLaw.Semantics.Criminal.GeneralProvisions.MinorSexualAssaultOpinion2023

open CnLaw CnLaw.LawSource CnLaw.Organization
open CnLaw.Semantics.Social.MinorsProtectionLaw.LegalLiability

@[legal_auxiliary "2023年四部委《关于办理性侵害未成年人刑事案件的意见》（2023-06-01施行）待登记法源构造辅助"]
private def fayan2023MinorSexualProvision (article : Nat) (paragraph : String) : Provision :=
  ⟨.pending "fayan_2023_minor_sexual"
     "关于办理性侵害未成年人刑事案件的意见",
   "2023-06-01", .ordinary article, paragraph⟩

/-! ## 一、第1至3条：适用罪名范围、基本原则与专业化办案 -/

/-- 第1条明示列举的性侵害未成年人九项典型罪名（含刑法第236条之一负有照护职责人员性侵罪）。 -/
@[legal_model, legal_non_action] inductive CoveredSexualOffense where
  | rape
  | caregiverSexualAssault
  | forcibleIndecencyOrInsult
  | childMolestation
  | organizingProstitution
  | forcingProstitution
  | assistingOrganizingProstitution
  | inducingHarboringIntroducingProstitution
  | inducingYoungGirlProstitution
  deriving DecidableEq, Repr

@[legal_model] def art1CoveredOffenses : LegalModel (List CoveredSexualOffense) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 1 "1",
       "本意见所称性侵害未成年人犯罪，包括《中华人民共和国刑法》第二百三十六条、第二百三十六条之一、第二百三十七条、第三百五十八条、第三百五十九条规定的针对未成年人实施的强奸罪，负有照护职责人员性侵罪，强制猥亵、侮辱罪，猥亵儿童罪，组织卖淫罪，强迫卖淫罪，协助组织卖淫罪，引诱、容留、介绍卖淫罪，引诱幼女卖淫罪等。"⟩
     methods := [.literal]
     conclusion := "第1条涵盖刑法第236条、第236条之一、第237条、第358条、第359条项下针对未成年人实施的九项典型性侵害罪名（文末含“等”字开放兜底）。"
     scopeNote := "仅枚举正文显式列明罪名，不排除其他针对未成年人实施的性侵害犯罪参照适用。" },
   [.rape, .caregiverSexualAssault, .forcibleIndecencyOrInsult, .childMolestation,
    .organizingProstitution, .forcingProstitution, .assistingOrganizingProstitution,
    .inducingHarboringIntroducingProstitution, .inducingYoungGirlProstitution]⟩

@[legal_model] def art1CoveredOffensesMapping :
    LegalModel.EnumerationMapping art1CoveredOffenses where
  entries := [("强奸罪", [.rape]),
              ("负有照护职责人员性侵罪", [.caregiverSexualAssault]),
              ("强制猥亵、侮辱罪", [.forcibleIndecencyOrInsult]),
              ("猥亵儿童罪", [.childMolestation]),
              ("组织卖淫罪", [.organizingProstitution]),
              ("强迫卖淫罪", [.forcingProstitution]),
              ("协助组织卖淫罪", [.assistingOrganizingProstitution]),
              ("引诱、容留、介绍卖淫罪", [.inducingHarboringIntroducingProstitution]),
              ("引诱幼女卖淫罪", [.inducingYoungGirlProstitution])]

/-- 第2条办理性侵害未成年人刑事案件三项基本原则输入。 -/
@[legal_model] structure Art2PrinciplesInput where
  minorDefendant : FactStatus
  strictPunishmentApplied : FactStatus
  bestInterestsApplied : FactStatus
  minorDefendantRightsProtected : FactStatus

/-- 第2条：一般情形须坚持依法从严惩处与最有利于未成年人；若加害人亦为未成年人，则额外触发双向保护义务。 -/
@[legal_model] def art2PrinciplesCompliance :
    LegalModel (Art2PrinciplesInput → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 2 "1",
       "办理性侵害未成年人刑事案件，应当坚持以下原则："⟩
     supporting := [
       ⟨⟨fayan2023MinorSexualProvision 2 "1.1", "（一）依法从严惩处性侵害未成年人犯罪；"⟩,
        .relatedProvision, "第1项依法从严惩处。"⟩,
       ⟨⟨fayan2023MinorSexualProvision 2 "1.2",
         "（二）坚持最有利于未成年人原则，充分考虑未成年人身心发育尚未成熟、易受伤害等特点，切实保障未成年人的合法权益；"⟩,
        .relatedProvision, "第2项最有利于未成年人原则。"⟩,
       ⟨⟨fayan2023MinorSexualProvision 2 "1.3",
         "（三）坚持双向保护原则，对于未成年人实施性侵害未成年人犯罪的，在依法保护未成年被害人的合法权益时，也要依法保护未成年犯罪嫌疑人、未成年被告人的合法权益。"⟩,
        .relatedProvision, "第3项双向保护原则。"⟩]
     methods := [.literal]
     conclusion := "基础合规须同时满足从严惩处与最有利于未成年人；当加害人为未成年人时，须同时保护未成年犯罪嫌疑人、被告人合法权益。"
     scopeNote := "仅判断原则层合规，不直接裁决具体刑罚幅度。" },
   fun x =>
     let base := x.strictPunishmentApplied.and x.bestInterestsApplied
     match x.minorDefendant with
     | .established => base.and x.minorDefendantRightsProtected
     | .negated => base
     | .undetermined =>
       if base == .negated then .negated else .undetermined⟩

/-- 第3条第1款与第23条第3款：专人办理及女性未成年被害人参与/询问须有女性工作人员。 -/
@[legal_model] def art3FemaleStaffParticipation :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 3 "1",
       "人民法院、人民检察院、公安机关应当确定专门机构或者指定熟悉未成年人身心特点的专门人员，负责办理性侵害未成年人刑事案件。未成年被害人系女性的，应当有女性工作人员参与。"⟩
     supporting := [
       ⟨⟨fayan2023MinorSexualProvision 23 "3",
         "询问女性未成年被害人应当由女性工作人员进行。"⟩,
        .relatedProvision, "询问女性未成年被害人须由女性工作人员直接进行。"⟩]
     methods := [.literal]
     conclusion := "专门机构/人员为全案要求；未成年被害人系女性时，还必须有女性工作人员参与（询问阶段由女性工作人员进行）。"
     scopeNote := "任一必要要件否定即违背程序要求；存在未明且无否定时保持待查明。" },
   fun specializedUnit victimIsFemale femaleStaffInvolved =>
     let femaleGate :=
       match victimIsFemale with
       | .established => femaleStaffInvolved
       | .negated => .established
       | .undetermined => if femaleStaffInvolved == .established then .established else .undetermined
     specializedUnit.and femaleGate⟩

theorem art2_art3_three_valued_spec (x : Art2PrinciplesInput) (su vf fs : FactStatus) :
    (art2PrinciplesCompliance.expected x = .established ↔
      x.strictPunishmentApplied = .established ∧ x.bestInterestsApplied = .established ∧
      ((x.minorDefendant = .established ∧ x.minorDefendantRightsProtected = .established) ∨
       x.minorDefendant = .negated)) ∧
    (art2PrinciplesCompliance.expected x = .negated ↔
      x.strictPunishmentApplied = .negated ∨ x.bestInterestsApplied = .negated ∨
      (x.minorDefendant = .established ∧ x.minorDefendantRightsProtected = .negated)) ∧
    (art3FemaleStaffParticipation.expected su vf fs = .established ↔
      su = .established ∧ (vf = .negated ∨ fs = .established)) ∧
    (art3FemaleStaffParticipation.expected su vf fs = .negated ↔
      su = .negated ∨ (vf = .established ∧ fs = .negated)) ∧
    art2PrinciplesCompliance.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined ∧
    art2PrinciplesCompliance.expected ⟨.undetermined, .negated, .established, .established⟩ = .negated := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by decide⟩
  · cases x with
    | mk md sp bi mr => cases md <;> cases sp <;> cases bi <;> cases mr <;> decide
  · cases x with
    | mk md sp bi mr => cases md <;> cases sp <;> cases bi <;> cases mr <;> decide
  · cases su <;> cases vf <;> cases fs <;> decide
  · cases su <;> cases vf <;> cases fs <;> decide

/-! ## 二、第5至7条、第16条：直接立案四情形、管辖不明先立案与身份保密 -/

/-- 第5条应当直接立案侦查的四类法定触发情形。 -/
@[legal_model] structure Art5DirectFilingInput where
  disabledOrUnder14Pregnant : FactStatus
  abnormalGenitalOrPrivacyInjury : FactStatus
  prostitutionExploitation : FactStatus
  otherEvidenceOfCrime : FactStatus

/-- 第5条：重大疑难复杂案件立案审查期限原则上不超过7日（日历日），具备四情形之一应当在受理后直接立案。 -/
@[legal_model] def art5DirectFilingRequired :
    LegalModel (Art5DirectFilingInput → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 5 "1",
       "公安机关接到未成年人被性侵害的报案、控告、举报，应当及时受理，迅速审查。符合刑事立案条件的，应当立即立案侦查，重大、疑难、复杂案件立案审查期限原则上不超过七日。具有下列情形之一，公安机关应当在受理后直接立案侦查："⟩
     supporting := [
       ⟨⟨fayan2023MinorSexualProvision 5 "1.1",
         "（一）精神发育明显迟滞的未成年人或者不满十四周岁的未成年人怀孕、妊娠终止或者分娩的；"⟩,
        .relatedProvision, "第1项妊娠分娩强制立案。"⟩,
       ⟨⟨fayan2023MinorSexualProvision 5 "1.2",
         "（二）未成年人的生殖器官或者隐私部位遭受明显非正常损伤的；"⟩,
        .relatedProvision, "第2项明显非正常损伤。"⟩,
       ⟨⟨fayan2023MinorSexualProvision 5 "1.3",
         "（三）未成年人被组织、强迫、引诱、容留、介绍卖淫的；"⟩,
        .relatedProvision, "第3项涉未成年人卖淫。"⟩,
       ⟨⟨fayan2023MinorSexualProvision 5 "1.4",
         "（四）其他有证据证明性侵害未成年人犯罪发生的。"⟩,
        .relatedProvision, "第4项其他证据兜底。"⟩]
     methods := [.literal]
     conclusion := "四项直接立案触发事由满足其一即应当在受理后直接立案侦查，无须再作前置观望审查。"
     scopeNote := "第5条同时设定重大、疑难、复杂案件立案审查期限原则上不超过7日。" },
   fun x =>
     x.disabledOrUnder14Pregnant.or
       (x.abnormalGenitalOrPrivacyInjury.or
         (x.prostitutionExploitation.or x.otherEvidenceOfCrime))⟩

/-- 第5条重大疑难复杂案件立案审查7日（含本数）合规校验。 -/
@[legal_model] def art5ReviewWithinSevenDays : LegalModel (Nat → Bool) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 5 "1",
       "重大、疑难、复杂案件立案审查期限原则上不超过七日。"⟩
     methods := [.literal]
     conclusion := "立案审查历经日数 `≤ 7` 日（含第7日）符合原则性时限要求。"
     scopeNote := "按自然历日计，不含法定延长例外裁量。" },
   fun elapsedDays => decide (elapsedDays ≤ 7)⟩

/-- 第6至7条：紧急保护措施不问管辖；管辖不明但有犯罪事实须追究刑责的，先立案侦查再移送。 -/
@[legal_model] def art6_7JurisdictionUncertainAction :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 7 "1",
       "公安机关受理案件后，经过审查，认为有犯罪事实需要追究刑事责任，但因犯罪地、犯罪嫌疑人无法确定，管辖权不明的，受理案件的公安机关应当先立案侦查，经过侦查明确管辖后，及时将案件及证据材料移送有管辖权的公安机关。"⟩
     supporting := [
       ⟨⟨fayan2023MinorSexualProvision 6 "1",
         "公安机关发现可能有未成年人被性侵害或者接报相关线索的，无论案件是否属于本单位管辖，都应当及时采取制止侵害行为、保护被害人、保护现场等紧急措施。必要时，应当通报有关部门对被害人予以临时安置、救助。"⟩,
        .relatedProvision, "第6条紧急制止与保护措施不受管辖限制。"⟩]
     methods := [.literal]
     conclusion := "第一项核验紧急保护措施义务（只看线索可能，不依赖管辖确定）；第二项核验管辖不明时的先立案侦查义务（需有犯罪事实且管辖权不明）。"
     scopeNote := "经侦查明确管辖后应及时移送有管辖权的公安机关。" },
   fun cluePossible crimeNeedsProsecution jurisdictionUncertain =>
     (cluePossible, crimeNeedsProsecution.and jurisdictionUncertain)⟩

/-- 第16条第2款：对外公开诉讼文书严禁披露未成年人身份信息及可能推断出身份信息的其他资料。 -/
@[legal_model] def art16PublicDocumentAllowed :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 16 "2",
       "对外公开的诉讼文书，不得披露未成年人身份信息及可能推断出身份信息的其他资料，对性侵害的事实必须以适当方式叙述。"⟩
     supporting := [
       ⟨⟨fayan2023MinorSexualProvision 16 "1",
         "办理性侵害未成年人刑事案件，对于涉及未成年人的身份信息及可能推断出身份信息的资料和涉及性侵害的细节等内容，审判人员、检察人员、侦查人员、律师及参与诉讼、知晓案情的相关人员应当保密。"⟩,
        .relatedProvision, "第1款全流程参与人员保密义务。"⟩]
     methods := [.literal]
     conclusion := "对外公开诉讼文书仅当不含身份信息、不含可推断身份的其他资料且已对性侵害事实适当叙述三项同时满足时方得公开。"
     scopeNote := "任一披露风险确证即构成违规公开，不得以案件典型性突破保密红线。" },
   fun disclosesIdentity disclosesInferableInfo properlyRedactedNarrative =>
     disclosesIdentity.not.and (disclosesInferableInfo.not.and properlyRedactedNarrative)⟩

theorem art5_6_7_16_iff (x : Art5DirectFilingInput) (c p u id inf nar : FactStatus) :
    (art5DirectFilingRequired.expected x = .established ↔
      x.disabledOrUnder14Pregnant = .established ∨
      x.abnormalGenitalOrPrivacyInjury = .established ∨
      x.prostitutionExploitation = .established ∨
      x.otherEvidenceOfCrime = .established) ∧
    (art5DirectFilingRequired.expected x = .negated ↔
      x.disabledOrUnder14Pregnant = .negated ∧
      x.abnormalGenitalOrPrivacyInjury = .negated ∧
      x.prostitutionExploitation = .negated ∧
      x.otherEvidenceOfCrime = .negated) ∧
    art5ReviewWithinSevenDays.expected 7 = true ∧
    art5ReviewWithinSevenDays.expected 8 = false ∧
    ((art6_7JurisdictionUncertainAction.expected c p u).1 = c ∧
      ((art6_7JurisdictionUncertainAction.expected c p u).2 = .established ↔
        p = .established ∧ u = .established) ∧
      ((art6_7JurisdictionUncertainAction.expected c p u).2 = .negated ↔
        p = .negated ∨ u = .negated)) ∧
    (art16PublicDocumentAllowed.expected id inf nar = .established ↔
      id = .negated ∧ inf = .negated ∧ nar = .established) ∧
    (art16PublicDocumentAllowed.expected id inf nar = .negated ↔
      id = .established ∨ inf = .established ∨ nar = .negated) := by
  simp only [art5DirectFilingRequired, art5ReviewWithinSevenDays,
    art6_7JurisdictionUncertainAction, art16PublicDocumentAllowed,
    FactStatus.or_eq_established_iff, FactStatus.or_eq_negated_iff,
    FactStatus.and_eq_established_iff, FactStatus.and_eq_negated_iff,
    FactStatus.not_eq_established_iff, FactStatus.not_eq_negated_iff]
  simp

/-! ## 三、第17至18条：幼女“明知”推定与公共场所“当众”判定 -/

/-- 第17条：奸淫等性侵害对象为不满14周岁幼女时“明知”认定三层规则。 -/
@[legal_model] def art17KnowsYoungGirl :
    LegalModel (Option Nat → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 17 "1",
       "知道或者应当知道对方是不满十四周岁的幼女，而实施奸淫等性侵害行为的，应当认定行为人“明知”对方是幼女。"⟩
     supporting := [
       ⟨⟨fayan2023MinorSexualProvision 17 "2",
         "对不满十二周岁的被害人实施奸淫等性侵害行为的，应当认定行为人“明知”对方是幼女。"⟩,
        .relatedProvision, "第2款不满12周岁直接认定明知。"⟩,
       ⟨⟨fayan2023MinorSexualProvision 17 "3",
         "对已满十二周岁不满十四周岁的被害人，从其身体发育状况、言谈举止、衣着特征、生活作息规律等观察可能是幼女，而实施奸淫等性侵害行为的，应当认定行为人“明知”对方是幼女。"⟩,
        .relatedProvision, "第3款已满12不满14周岁结合外观与生活特征综合判断。"⟩]
     methods := [.literal, .systematic]
     conclusion := "不满12周岁无条件认定“明知”；已满12周岁不满14周岁取决于外观举止等特征是否可观察为可能幼女；满14周岁不落入本条幼女“明知”规则；年龄未知保持待查明。"
     scopeNote := "不替代对年龄事实本身的司法鉴定或户籍核实。" },
   fun ageOpt observableAsYoungGirl =>
     match ageOpt with
     | none => .undetermined
     | some age =>
       if age < 12 then .established
       else if age < 14 then observableAsYoungGirl
       else .negated⟩

/-- 第18条：校园、游泳馆、儿童游乐场、学生集体宿舍等公共场所有其他多人在场，不论是否实际看到，均可认定“当众”。 -/
@[legal_model] def art18InPublicPresence :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 18 "1",
       "在校园、游泳馆、儿童游乐场、学生集体宿舍等公共场所对未成年人实施强奸、猥亵犯罪，只要有其他多人在场，不论在场人员是否实际看到，均可以依照刑法第二百三十六条第三款、第二百三十七条的规定，认定为在公共场所“当众”强奸、猥亵。"⟩
     methods := [.literal]
     conclusion := "处于公共场所且有其他多人在场即满足“当众”判定条件，在场人员是否实际目击不影响该项认定。"
     scopeNote := "第三个参数 `actuallySeenByOthers` 在逻辑上被严格证明为无关变量。" },
   fun isPublicPlace multipleOthersPresent _actuallySeenByOthers =>
     isPublicPlace.and multipleOthersPresent⟩

theorem art17_art18_exact_boundaries (obs pub mult seen1 seen2 : FactStatus) :
    art17KnowsYoungGirl.expected none obs = .undetermined ∧
    art17KnowsYoungGirl.expected (some 11) .negated = .established ∧
    art17KnowsYoungGirl.expected (some 12) obs = obs ∧
    art17KnowsYoungGirl.expected (some 13) obs = obs ∧
    art17KnowsYoungGirl.expected (some 14) .established = .negated ∧
    art18InPublicPresence.expected pub mult seen1 = art18InPublicPresence.expected pub mult seen2 ∧
    (art18InPublicPresence.expected pub mult seen1 = .established ↔
      pub = .established ∧ mult = .established) ∧
    (art18InPublicPresence.expected pub mult seen1 = .negated ↔
      pub = .negated ∨ mult = .negated) ∧
    .item3_publicInCrowd ∈
      CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense.art236AggravationProngs.expected ∧
    .item2_mobOrPublicFlagrant ∈
      CnLaw.Semantics.Criminal.GeneralProvisions.PersonalRightsAndSelfDefense.art237ChildMolestationProngs.expected := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, by decide, by decide⟩
  · simp [art18InPublicPresence, FactStatus.and_eq_established_iff]
  · simp [art18InPublicPresence, FactStatus.and_eq_negated_iff]

/-! ## 四、第23条、第30至31条：一次询问原则、非亲历细节采信与真实意志综合判断 -/

/-- 第23条第2款：坚持一次询问原则；再次询问仅限确有必要且针对确有疑问需核实内容。 -/
@[legal_model] def art23RepeatQuestioningAllowed :
    LegalModel (Bool → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 23 "2",
       "询问未成年被害人，应当采取和缓的方式，以未成年人能够理解和接受的语言进行。坚持一次询问原则，尽可能避免多次反复询问，造成次生伤害。确有必要再次询问的，应当针对确有疑问需要核实的内容进行。"⟩
     methods := [.literal]
     conclusion := "首次询问原则许可；再次询问须同时满足“确有必要”与“针对确有疑问需核实内容”两项条件。"
     scopeNote := "防止多次重复询问造成次生伤害。" },
   fun isFirstInterview genuinelyNecessary limitedToDoubtfulFacts =>
     if isFirstInterview then .established
     else genuinelyNecessary.and limitedToDoubtfulFacts⟩

/-- 第30条第3款：非亲历不可知细节且可排除指证、诱证、诬告、陷害可能的，一般应当采信。 -/
@[legal_model] def art30NonExperientialDetailAdmissible :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 30 "3",
       "未成年被害人陈述了与犯罪嫌疑人、被告人或者性侵害事实相关的非亲历不可知的细节，并且可以排除指证、诱证、诬告、陷害可能的，一般应当采信。"⟩
     supporting := [
       ⟨⟨fayan2023MinorSexualProvision 30 "4",
         "未成年被害人询问笔录记载的内容与询问同步录音录像记载的内容不一致的，应当结合同步录音录像记载准确客观认定。"⟩,
        .relatedProvision, "第4款笔录与同步录音录像冲突时结合录像客观认定。"⟩]
     methods := [.literal]
     conclusion := "同时具备“非亲历不可知细节”与“排除指证、诱证、诬告、陷害可能”两项条件时，一般应当采信。"
     scopeNote := "第30条第1、2款综合审查与低龄细节前后差异包容另须结合全案印证。" },
   fun hasUniqueDetail excludesCoachingOrFraming =>
     hasUniqueDetail.and excludesCoachingOrFraming⟩

/-- 第31条：对14周岁以上未成年被害人真实意志的判断，不得仅以明确表示反对或同意作为唯一证据，须综合评估其他关联证据。 -/
@[legal_model] def art31TrueWillComprehensiveAssessment :
    LegalModel (Option Nat → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 31 "1",
       "对十四周岁以上未成年被害人真实意志的判断，不以其明确表示反对或者同意为唯一证据，应当结合未成年被害人的年龄、身体状况、被侵害前后表现以及双方关系、案发环境、案发过程等进行综合判断。"⟩
     methods := [.literal]
     conclusion := "第31条仅适用于已满14周岁未成年被害人；仅具明示反对或同意而缺乏年龄、身体状况、关系、环境等综合因素核验时不得单独确证真实意志。"
     scopeNote := "不满14周岁幼女奸淫罪不以违背意志为要件；年龄未知时保持待查明。" },
   fun ageOpt hasExplicitStatement hasContextualFactors =>
     match ageOpt with
     | none => .undetermined
     | some age =>
       if age < 14 then .negated
       else if age < 18 then hasExplicitStatement.and hasContextualFactors
       else .negated⟩

theorem art23_30_31_spec (nec lim det exc exp ctx : FactStatus) :
    art23RepeatQuestioningAllowed.expected true .negated .negated = .established ∧
    (art23RepeatQuestioningAllowed.expected false nec lim = .established ↔
      nec = .established ∧ lim = .established) ∧
    (art23RepeatQuestioningAllowed.expected false nec lim = .negated ↔
      nec = .negated ∨ lim = .negated) ∧
    (art30NonExperientialDetailAdmissible.expected det exc = .established ↔
      det = .established ∧ exc = .established) ∧
    (art30NonExperientialDetailAdmissible.expected det exc = .negated ↔
      det = .negated ∨ exc = .negated) ∧
    art31TrueWillComprehensiveAssessment.expected (some 13) .established .established = .negated ∧
    art31TrueWillComprehensiveAssessment.expected (some 14) .established .established = .established ∧
    art31TrueWillComprehensiveAssessment.expected (some 15) .established .negated = .negated ∧
    art31TrueWillComprehensiveAssessment.expected (some 15) .established .undetermined = .undetermined ∧
    art31TrueWillComprehensiveAssessment.expected (some 15) exp ctx = exp.and ctx ∧
    art31TrueWillComprehensiveAssessment.expected (some 18) .established .established = .negated ∧
    art31TrueWillComprehensiveAssessment.expected none exp ctx = .undetermined := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp [art23RepeatQuestioningAllowed, FactStatus.and_eq_established_iff]
  · simp [art23RepeatQuestioningAllowed, FactStatus.and_eq_negated_iff]
  · simp [art30NonExperientialDetailAdmissible, FactStatus.and_eq_established_iff]
  · simp [art30NonExperientialDetailAdmissible, FactStatus.and_eq_negated_iff]

/-! ## 五、第33至35条、第37至40条：HIV阻断、亲权救济、跨法桥接与新旧规范替代 -/

/-- 第33条：发现嫌疑人患有艾滋病且征得未成年被害人监护人同意后，应当及时采取阻断治疗等保护措施。 -/
@[legal_model] def art33HivPepTriggered :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 33 "1",
       "犯罪嫌疑人到案后，办案人员应当第一时间了解其有无艾滋病，发现犯罪嫌疑人患有艾滋病的，在征得未成年被害人监护人同意后，应当及时配合或者会同有关部门对未成年被害人采取阻断治疗等保护措施。"⟩
     methods := [.literal]
     conclusion := "嫌疑人患艾滋病且已征得未成年被害人监护人同意时，办案机关须及时配合或会同有关部门采取阻断治疗等保护措施。"
     scopeNote := "监护人若系侵害人本身，须衔接第35条临时照料与撤销监护资格程序。" },
   fun suspectHasHiv guardianConsented => suspectHasHiv.and guardianConsented⟩

/-- 第34条桥接：发现监护人不依法履行监护职责或侵害权益时，直连《未成年人保护法》第118条训诫与家庭教育指导接口。 -/
@[legal_model] def art34GuardianReprimandBridge :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 34 "1",
       "人民法院、人民检察院、公安机关办理性侵害未成年人刑事案件，发现未成年人的父母或者其他监护人不依法履行监护职责或者侵犯未成年人合法权益的，应当予以训诫，并书面督促其依法履行监护职责。必要时，可以责令未成年人父母或者其他监护人接受家庭教育指导。"⟩
     methods := [.literal, .systematic]
     conclusion := "公检法办案发现监护失职或侵权时，与《未成年人保护法》第118条第2款严格同构，均触发应当训诫并可责令接受家庭教育指导。"
     scopeNote := "本条额外明文要求“书面督促其依法履行监护职责”。" },
   fun guardianMisconduct =>
     (art118GuardianMisconductEscalation.expected
       ⟨guardianMisconduct, .negated, .negated, .established⟩).2.2⟩

/-- 第35条：未成年人受到监护人性侵害时的撤销监护资格申请与检察督促支持起诉机制。 -/
@[legal_model] def art35RevocationAndSupport :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 35 "1",
       "未成年人受到监护人性侵害，其他具有监护资格的人员、民政部门等有关单位和组织向人民法院提出申请，要求撤销监护人资格，另行指定监护人的，人民法院依法予以支持。"⟩
     supporting := [
       ⟨⟨fayan2023MinorSexualProvision 35 "2",
         "有关个人和组织未及时向人民法院申请撤销监护人资格的，人民检察院可以依法督促、支持其提起诉讼。"⟩,
        .relatedProvision, "第2款人民检察院督促支持起诉。"⟩]
     methods := [.literal]
     conclusion := "第一项核验法院依法支持撤销监护资格申请；第二项核验有关主体未及时申请时触发人民检察院督促支持起诉权限。"
     scopeNote := "与《民法典》第36条撤销监护人资格制度衔接。" },
   fun abusedByGuardian timelyAppliedByEligible =>
     (abusedByGuardian.and timelyAppliedByEligible,
      abusedByGuardian.and timelyAppliedByEligible.not)⟩

/-- 第37条与第38条跨法桥接：直连《未成年人保护法》第117条强制报告处分与第126条入职查询义务罚则。 -/
@[legal_model] def art37_38MinorsLawBridge :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      Option PenaltyBand × Option PenaltyBand) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 37 "1",
       "人民法院、人民检察院、公安机关、司法行政机关应当积极推动侵害未成年人案件强制报告制度落实。未履行报告义务造成严重后果的，应当依照《中华人民共和国未成年人保护法》等法律法规追究责任。"⟩
     supporting := [
       ⟨⟨fayan2023MinorSexualProvision 38 "1",
         "人民法院、人民检察院、公安机关、司法行政机关应当推动密切接触未成年人相关行业依法建立完善准入查询性侵害违法犯罪信息制度，建立性侵害违法犯罪人员信息库，协助密切接触未成年人单位开展信息查询工作。"⟩,
        .relatedProvision, "第38条推动密切接触未成年人行业入职准入查询。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第一项直连未保法第117条（未报告且造成严重后果触发处分，无行政罚款）；第二项直连未保法第126条（违规未查询或录用禁业人员初犯即强制并处5万元以下罚款）。"
     scopeNote := "第38条同时与刑法第37条之一从业禁止及涉未成年人违法犯罪人员信息库衔接。" },
   fun breachReport reportSerious breachQuery refusedQuery querySerious =>
     (art117MandatoryReportSanction.expected breachReport reportSerious,
      art126CloseContactQueryPenalty.expected breachQuery refusedQuery querySerious)⟩

/-- 第40条：时间效力切换（2023年6月1日起施行本意见，同时废止`法发〔2013〕12号`）。 -/
@[legal_auxiliary "2023年四部委意见第40条时间效力判定结果"]
inductive OpinionEditionInForce where
  | opinion2013Fafa12
  | opinion2023FourMinistries
  deriving DecidableEq, Repr

@[legal_model] def art40EffectiveEdition : LegalModel (Nat → OpinionEditionInForce) :=
  ⟨{ source := ⟨fayan2023MinorSexualProvision 40 "1",
       "本意见自2023年6月1日起施行。本意见施行后，《最高人民法院 最高人民检察院 公安部 司法部关于依法惩治性侵害未成年人犯罪的意见》（法发〔2013〕12号）同时废止。"⟩
     methods := [.literal]
     conclusion := "以公历整数 YYYYMMDD（`20230601`）为界：此前适用 `法发〔2013〕12号`，2023-06-01 当日及以后全面适用2023年四部委新《意见》并废止旧件。"
     scopeNote := "按历法 YYYYMMDD 精确比较，不使用天数近似。" },
   fun yyyymmdd =>
     if yyyymmdd < 20230601 then .opinion2013Fafa12 else .opinion2023FourMinistries⟩

theorem art33_34_35_37_38_40_bridges (hiv con gm ta : FactStatus) :
    (art33HivPepTriggered.expected hiv con = .established ↔
      hiv = .established ∧ con = .established) ∧
    (art33HivPepTriggered.expected hiv con = .negated ↔
      hiv = .negated ∨ con = .negated) ∧
    art34GuardianReprimandBridge.expected gm = gm ∧
    ((art35RevocationAndSupport.expected gm ta).1 = .established ↔
      gm = .established ∧ ta = .established) ∧
    ((art35RevocationAndSupport.expected gm ta).1 = .negated ↔
      gm = .negated ∨ ta = .negated) ∧
    ((art35RevocationAndSupport.expected gm ta).2 = .established ↔
      gm = .established ∧ ta = .negated) ∧
    ((art35RevocationAndSupport.expected gm ta).2 = .negated ↔
      gm = .negated ∨ ta = .established) ∧
    ((art37_38MinorsLawBridge.expected .established .established .established .negated .negated).1.map
      (fun b => (b.disciplinarySanction, b.fineMandatory)) = some (true, false)) ∧
    ((art37_38MinorsLawBridge.expected .established .established .established .negated .negated).2.map
      (fun b => (b.fineMaxFen, b.fineMandatory)) = some (5000000, true)) ∧
    art40EffectiveEdition.expected 20230531 = .opinion2013Fafa12 ∧
    art40EffectiveEdition.expected 20230601 = .opinion2023FourMinistries := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · simp [art33HivPepTriggered, FactStatus.and_eq_established_iff]
  · simp [art33HivPepTriggered, FactStatus.and_eq_negated_iff]
  · cases gm <;> decide
  · simp [art35RevocationAndSupport, FactStatus.and_eq_established_iff]
  · simp [art35RevocationAndSupport, FactStatus.and_eq_negated_iff]
  · simp [art35RevocationAndSupport, FactStatus.and_eq_established_iff,
      FactStatus.not_eq_established_iff]
  · simp [art35RevocationAndSupport, FactStatus.and_eq_negated_iff,
      FactStatus.not_eq_negated_iff]

theorem anchor_locations :
    art1CoveredOffenses.provision.article = .ordinary 1 ∧
    art2PrinciplesCompliance.provision.article = .ordinary 2 ∧
    art3FemaleStaffParticipation.provision.article = .ordinary 3 ∧
    art5DirectFilingRequired.provision.article = .ordinary 5 ∧
    art5ReviewWithinSevenDays.provision.article = .ordinary 5 ∧
    art6_7JurisdictionUncertainAction.provision.article = .ordinary 7 ∧
    art16PublicDocumentAllowed.provision.article = .ordinary 16 ∧
    art17KnowsYoungGirl.provision.article = .ordinary 17 ∧
    art18InPublicPresence.provision.article = .ordinary 18 ∧
    art23RepeatQuestioningAllowed.provision.article = .ordinary 23 ∧
    art30NonExperientialDetailAdmissible.provision.article = .ordinary 30 ∧
    art31TrueWillComprehensiveAssessment.provision.article = .ordinary 31 ∧
    art33HivPepTriggered.provision.article = .ordinary 33 ∧
    art34GuardianReprimandBridge.provision.article = .ordinary 34 ∧
    art35RevocationAndSupport.provision.article = .ordinary 35 ∧
    art37_38MinorsLawBridge.provision.article = .ordinary 37 ∧
    art40EffectiveEdition.provision.article = .ordinary 40 := by
  decide

end CnLaw.Semantics.Criminal.GeneralProvisions.MinorSexualAssaultOpinion2023
