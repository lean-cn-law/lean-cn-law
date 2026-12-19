import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》生态环境损害赔偿与公益诉讼

- **官方正式法名**：《中华人民共和国生态环境法典》（全国目录编号 `cn_07_001`）
- **版本与施行日**：2026-08-15 施行（全国骨架 `CnLawNational.S.Ecology.S001`；
  固定镜像锚点 `lexifina/china-law@8cfb75cfc5`）。
- **本模块建模条款**：
  1. 第1070条：污染环境、破坏生态等造成他人民事权益损害的民事责任，本法有规定时
     适用本法，本法未作规定时转致《中华人民共和国民法典》。本模块只判定法源转致，
     不对民法典侵权责任构成要件、归责原则、举证责任或赔偿范围作实体判断。
  2. 第1073条第1、2款：国家损失生态环境损害赔偿的磋商主体、磋商后政府起诉条件，
     以及磋商未进行或磋商未成且政府不起诉时人民检察院的补充起诉资格。
  3. 第1074条第1、2款：海洋生态环境损害由依照本法行使海洋生态环境监督管理权的
     部门提出赔偿要求并可以起诉；责任人不承担赔偿责任且该部门不起诉时，人民
     检察院可以依法起诉。
  4. 第1075条及第147条第2–4款：社会公共利益损害的民事公益诉讼原告范围，
     “符合本法规定的社会组织”的登记、专门从事、连续五年以上且无违法记录条件，
     人民法院对符合条件的起诉应当受理，以及已起诉社会组织不得通过诉讼牟取经济利益。

## 共用口径与建模边界
- **公权力授权**：地方政府、其指定的部门/机构、海洋生态环境监督管理部门及人民
  检察院的求偿或起诉资格，均以本条法定职权和主体条件为前提；未核定时保留
  `FactStatus.undetermined`，不推定授权，也不因单一主体不适格而否认其他适格主体
  依法享有的权限。
- **“可以”与义务**：第1073、1074、1075条中的“可以起诉”均建模为起诉资格/权限，
  不是强制起诉义务；不起诉本身不构成本条违法。第147条第3款“应当依法受理”和第
  4款“不得……牟取经济利益”分别建模为硬义务与禁止。
- **鼓励与宣示条款**：第147条第1款（国家鼓励社会组织、志愿者依法从事公益活动）
  及第32条（国家完善生态环境损害赔偿和公益诉讼制度）属于鼓励性、制度性宣示，
  本模块不将其建成私人义务或禁止。
- **开放列举**：第1073、1075条“污染环境、破坏生态等”中的“等”不作封闭列举，
  由外部核定污染或生态破坏等损害行为是否成立；不据此扩张或限缩法定主体范围。
- **未决事实**：同一事实的冲突证据、未核定年数或指定关系均保留 `undetermined`；
  模型不判断具体行政区划层级归类、实际损害数额、生态修复费用或刑事、行政责任。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.EcoDamageLiability

open CnLaw CnLaw.Organization CnLaw.Interpretation CnLaw.LawSource

/-! ## 三值逻辑辅助引理（无具体法律判断内容） -/

@[legal_auxiliary "三值否定成立条件，供多条法条定理复用"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值析取成立条件，供多条法条定理复用"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取为否定条件的展开式，供多条法条定理复用"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "右项为否定时三值合取恒为否定，供权限与资格边界证明复用"]
private theorem and_negated_right (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "左项为否定时三值合取恒为否定，供权限与资格边界证明复用"]
private theorem and_negated_left (a : FactStatus) : FactStatus.negated.and a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "两项均为否定时三值析取为否定，供原告资格边界证明复用"]
private theorem or_negated_negated : FactStatus.negated.or .negated = .negated := rfl

@[legal_auxiliary "含明确否定项的三值合取必为否定，供资格条件回归证明复用"]
private theorem all_eq_negated_of_mem_negated (xs : List FactStatus)
    (h : FactStatus.negated ∈ xs) : FactStatus.all xs = .negated := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · simp [FactStatus.all, FactStatus.and]
      · simp only [FactStatus.all, ih h]
        cases a <;> rfl

/-! ## 法源锚点（完整款原文逐字取自固定镜像锚点） -/

@[legal_source] def srcArt1070 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1070, "1"⟩
  quotation := "因污染环境、破坏生态等造成他人民事权益损害应当承担民事责任，本法未作规定的，依照《中华人民共和国民法典》的规定承担民事责任。"

@[legal_source] def srcArt1073p1 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1073, "1"⟩
  quotation := "违反法律规定，污染环境、破坏生态等给国家造成损失的，由设区的市级以上地方人民政府或者其指定的部门、机构与责任人按照有关规定进行磋商，要求其承担生态环境损害赔偿责任；磋商未达成一致的，可以向人民法院提起诉讼。"

@[legal_source] def srcArt1073p2 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1073, "2"⟩
  quotation := "前款规定的地方人民政府、部门、机构不进行磋商，或者磋商未达成一致且不提起诉讼的，人民检察院可以对责任人依法向人民法院提起诉讼。"

@[legal_source] def srcArt1074p1 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1074, "1"⟩
  quotation := "污染海洋环境、破坏海洋生态给国家造成损失的，由依照本法规定行使海洋生态环境监督管理权的部门对责任人提出损害赔偿要求，可以向人民法院提起诉讼。"

@[legal_source] def srcArt1074p2 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1074, "2"⟩
  quotation := "责任人不承担损害赔偿责任，前款规定的部门不提起诉讼的，人民检察院可以依法向人民法院提起诉讼。"

@[legal_source] def srcArt1075 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 1075, "1"⟩
  quotation := "违反法律规定，污染环境、破坏生态等损害社会公共利益的，人民检察院或者符合本法规定的社会组织可以依法向人民法院提起诉讼。"

@[legal_source] def srcArt147p3 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 147, "3"⟩
  quotation := "符合前款规定的社会组织向人民法院提起民事公益诉讼，人民法院应当依法受理。"

@[legal_source] def srcArt147p4 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 147, "4"⟩
  quotation := "提起诉讼的社会组织不得通过诉讼牟取经济利益。"

/-! ## 一、第1070条：民事权益损害责任的转致边界 -/

/-- 第1070条转致判断结果：分别记录本法规定与民法典转致是否适用。
模型只确定法源适用路径，不包含民事责任是否成立、责任主体、归责原则或赔偿范围等
实体判断字段。 -/
@[legal_model] structure CivilLiabilityReferral where
  /-- 本法已有规定时，以本法规定作为民事责任依据。 -/
  thisCodeRuleApplies : FactStatus
  /-- 本法未作规定时，依照民法典的规定承担民事责任。 -/
  civilCodeRuleApplies : FactStatus

/-- 第1070条法源选择：以是否造成他人民事权益损害和本法是否已作规定为条件。
“本法未作规定”由外部按该民事责任事项具体核定；未核定时两条路径均保留未定，
不得默认转致民法典。 -/
@[legal_model] def civilLiabilityReferral
    (privateRightsDamaged codeHasProvision : FactStatus) : CivilLiabilityReferral where
  thisCodeRuleApplies := privateRightsDamaged.and codeHasProvision
  civilCodeRuleApplies := privateRightsDamaged.and codeHasProvision.not

@[legal_model] def art1070ReferralModel :
    LegalModel (FactStatus → FactStatus → CivilLiabilityReferral) :=
  ⟨{ source := srcArt1070
     methods := [.literal, .systematic]
     conclusion := "因污染环境、破坏生态等造成他人民事权益损害的，本法已有规定的适用本法；本法未作规定的，依照《中华人民共和国民法典》的规定承担民事责任。"
     scopeNote := "仅判定第1070条的法源转致边界：本法有规定时不得绕过本法直接转致民法典，本法未作规定时才转致民法典；转致本身不代替民法典判断侵权责任构成、归责原则、举证责任、免责事由或赔偿范围。"
     assumptions := ["“本法未作规定”指本法就该民事权益损害责任事项没有可适用的规定；其范围由法学解释与外部证据核定。"]
     externalFacts := ["污染环境、破坏生态等行为是否造成他人民事权益损害；本法对该民事责任事项是否已作规定；是否存在民法典其他适用规范。"] },
   civilLiabilityReferral⟩

/-- 第1070条全称定理：本法规定路径成立当且仅当有民事权益损害且本法已作规定。 -/
theorem civilLiabilityReferral_thisCode_iff (damage provision : FactStatus) :
    (civilLiabilityReferral damage provision).thisCodeRuleApplies = .established ↔
      damage = .established ∧ provision = .established := by
  simp [civilLiabilityReferral, FactStatus.and_eq_established_iff]

/-- 第1070条全称定理：民法典转致路径成立当且仅当有民事权益损害且本法未作规定。 -/
theorem civilLiabilityReferral_civilCode_iff (damage provision : FactStatus) :
    (civilLiabilityReferral damage provision).civilCodeRuleApplies = .established ↔
      damage = .established ∧ provision = .negated := by
  simp [civilLiabilityReferral, FactStatus.and_eq_established_iff, not_established_iff]

/-- 第1070条两条法源路径互斥：不得同时确认适用本法与转致民法典。 -/
theorem civilLiabilityReferral_mutually_exclusive (damage provision : FactStatus) :
    ¬ ((civilLiabilityReferral damage provision).thisCodeRuleApplies = .established ∧
       (civilLiabilityReferral damage provision).civilCodeRuleApplies = .established) := by
  cases damage <;> cases provision <;> decide

/-- 第1070条无他人民事权益损害时，不进入民事责任法源转致。 -/
theorem civilLiabilityReferral_no_private_damage (provision : FactStatus) :
    (civilLiabilityReferral .negated provision).thisCodeRuleApplies = .negated ∧
    (civilLiabilityReferral .negated provision).civilCodeRuleApplies = .negated := by
  cases provision <;> decide

/-- 第1070条本法是否规定未核定时，不得推定即可转致民法典。 -/
theorem civilLiabilityReferral_gap_unknown_not_civil_code (damage : FactStatus) :
    (civilLiabilityReferral damage .undetermined).civilCodeRuleApplies ≠ .established := by
  cases damage <;> decide

/-- 第1070条本法已有规定时排除民法典转致（本法优先适用）。 -/
theorem civilLiabilityReferral_code_priority :
    (civilLiabilityReferral .established .established).thisCodeRuleApplies = .established ∧
    (civilLiabilityReferral .established .established).civilCodeRuleApplies = .negated := by
  decide

/-! ## 二、第1073条：国家损失生态环境损害赔偿的磋商、政府起诉与检察院补充起诉 -/

/-- 第1073条第1款规定的求偿主体事实：区分设区的市级以上地方人民政府与其
指定的部门、机构，并单独核实“指定”是否由符合层级的地方政府作出。 -/
@[legal_model] structure StateClaimant1073 where
  /-- 求偿主体属于设区的市级以上地方人民政府。 -/
  isDistrictCityOrAboveGovernment : FactStatus
  /-- 求偿主体属于部门、机构。 -/
  isDesignatedDepartmentOrInstitution : FactStatus
  /-- 该部门、机构由符合层级的地方人民政府依法指定（不以自身名义当然取得求偿权）。 -/
  designatedByQualifyingGovernment : FactStatus

/-- 第1073条适格求偿主体：设区的市级以上地方人民政府，或者其指定的部门、机构。 -/
@[legal_model] def stateClaimantEligible1073 (c : StateClaimant1073) : FactStatus :=
  c.isDistrictCityOrAboveGovernment.or
    (c.isDesignatedDepartmentOrInstitution.and c.designatedByQualifyingGovernment)

/-- 第1073条国家损失责任前提：违反法律规定，实施污染环境、破坏生态等行为，
并给国家造成损失。 -/
@[legal_model] def stateLossSubstantive1073
    (violatesLaw damageConduct causesStateLoss : FactStatus) : FactStatus :=
  FactStatus.all [violatesLaw, damageConduct, causesStateLoss]

/-- 第1073条案件事实集合。各级政府层级与指定关系、磋商是否进行及是否达成一致、
政府是否起诉均由外部核定；“可以”只表示权限，不表示必须起诉。 -/
@[legal_model] structure Case1073 where
  violatesLaw : FactStatus
  damageConduct : FactStatus
  causesStateLoss : FactStatus
  claimant : StateClaimant1073
  /-- 前款适格主体是否与责任人进行了磋商。 -/
  negotiationConducted : FactStatus
  /-- 磋商是否达成一致。 -/
  agreementReached : FactStatus
  /-- 前款适格主体是否不提起诉讼（仅在磋商未达成一致时构成相关条件）。 -/
  governmentDidNotSue : FactStatus

/-- 第1073条“磋商未达成一致”：磋商已进行且未达成一致。 -/
@[legal_model] def negotiationFailed1073 (c : Case1073) : FactStatus :=
  c.negotiationConducted.and c.agreementReached.not

/-- 第1073条第1款磋商权限：适格主体在满足国家损失责任前提时，有权与责任人
按照有关规定进行磋商并要求承担生态环境损害赔偿责任。 -/
@[legal_model] def negotiationPower1073 (c : Case1073) : FactStatus :=
  (stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss).and
    (stateClaimantEligible1073 c.claimant)

/-- 第1073条第1款政府起诉资格：磋商未达成一致后，前款适格主体可以依法向人民
法院提起诉讼；“可以”为起诉权限而非起诉义务。 -/
@[legal_model] def governmentSuitPower1073 (c : Case1073) : FactStatus :=
  (negotiationPower1073 c).and (negotiationFailed1073 c)

/-- 第1073条第2款人民检察院补充起诉资格：
前提是国家损失责任成立且存在前款适格主体；前款主体不进行磋商，或者磋商未达成
一致且不提起诉讼时，人民检察院可以依法对责任人提起生态环境损害赔偿诉讼。
若案件中的特定主体不适格，不能仅凭其不行为推定检察院资格成立或否定，保留未定。 -/
@[legal_model] def procuratorateSuitPower1073 (c : Case1073) : FactStatus :=
  let substantive :=
    stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss
  let eligible := stateClaimantEligible1073 c.claimant
  if substantive = .established then
    if eligible = .established then
      c.negotiationConducted.not.or
        ((negotiationFailed1073 c).and c.governmentDidNotSue)
    else .undetermined
  else substantive

@[legal_model] def art1073EligibilityModel :
    LegalModel (StateClaimant1073 → FactStatus) :=
  ⟨{ source := srcArt1073p1
     methods := [.literal, .systematic]
     conclusion := "第1073条第1款将国家损失生态环境损害赔偿的磋商与诉讼主体限定为设区的市级以上地方人民政府，或者其指定的部门、机构。"
     scopeNote := "仅判断主体是否落入法定求偿主体范围；部门、机构须有符合层级地方政府的指定，具体行政区划层级归类和指定文件由外部核实。"
     externalFacts := ["主体是否为设区的市级以上地方人民政府；主体是否为部门、机构；是否由符合层级的地方人民政府指定。"] },
   stateClaimantEligible1073⟩

@[legal_model] def art1073SubstantiveModel :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt1073p1
     methods := [.literal]
     conclusion := "违反法律规定，污染环境、破坏生态等给国家造成损失的，才进入第1073条国家损失赔偿程序。"
     scopeNote := "仅判断国家损失责任的三项前提；“污染环境、破坏生态等”中的“等”保持开放，不将列举封闭化。"
     externalFacts := ["行为是否违反法律规定；是否实施污染环境、破坏生态等损害行为；是否给国家造成损失。"] },
   stateLossSubstantive1073⟩

@[legal_model] def art1073NegotiationFailedModel :
    LegalModel (Case1073 → FactStatus) :=
  ⟨{ source := srcArt1073p1
     methods := [.literal]
     conclusion := "磋商未达成一致以磋商已经进行且未达成一致为成立条件；未进行磋商不成立“磋商未达成一致”。"
     scopeNote := "仅判断磋商结果条件，不判断磋商程序是否合法或磋商记录是否完备。"
     externalFacts := ["是否进行磋商；是否就损害赔偿达成一致。"] },
   negotiationFailed1073⟩

@[legal_model] def art1073NegotiationPowerModel :
    LegalModel (Case1073 → FactStatus) :=
  ⟨{ source := srcArt1073p1
     methods := [.literal, .systematic]
     supporting := [⟨srcArt1073p2, .relatedProvision, "第1073条第2款以“前款规定的地方人民政府、部门、机构”指代第1款适格主体。"⟩]
     conclusion := "国家损失责任前提成立且主体适格的，有权与责任人磋商并要求其承担生态环境损害赔偿责任。"
     scopeNote := "本模型刻画求偿主体的法定权限与适用条件，不将“由……进行磋商”额外解释为可以脱离授权前提的强制磋商义务，也不代替“按照有关规定”的具体磋商程序。"
     externalFacts := ["国家损失责任三项前提；求偿主体是否适格及指定关系。"] },
   negotiationPower1073⟩

@[legal_model] def art1073GovernmentSuitModel :
    LegalModel (Case1073 → FactStatus) :=
  ⟨{ source := srcArt1073p1
     methods := [.literal]
     conclusion := "前款适格主体只有在磋商未达成一致后，才可以向人民法院提起诉讼；未进行磋商或磋商已达成一致时，不享有本款直接起诉权限。"
     scopeNote := "仅判断第1073条第1款政府起诉资格的触发条件；“可以”是权限，不起诉不构成本条违法，也不代替民事诉讼法起诉条件审查。"
     externalFacts := ["磋商是否进行；是否达成一致；主体是否适格；是否存在违反法律规定污染环境、破坏生态等造成国家损失的事实。"] },
   governmentSuitPower1073⟩

@[legal_model] def art1073ProcuratorateSuitModel :
    LegalModel (Case1073 → FactStatus) :=
  ⟨{ source := srcArt1073p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt1073p1, .relatedProvision, "第1款规定前款适格求偿主体及其磋商、起诉路径。"⟩]
     conclusion := "前款适格主体不进行磋商，或者磋商未达成一致且不提起诉讼时，人民检察院可以对责任人依法提起生态环境损害赔偿诉讼；该资格为补充性、裁量性权限。"
     scopeNote := "仅判断第1073条第2款补充起诉资格的触发条件：不要求检察院先证明自己曾参与磋商，也不将“可以”解释为必须起诉；若案件中特定主体不适格，不凭该主体不行为推定检察院资格成立或否定，保留未定。"
     externalFacts := ["国家损失责任三项前提；前款求偿主体是否适格；是否进行磋商；磋商是否达成一致；前款主体是否不起诉。"] },
   procuratorateSuitPower1073⟩

/-- 第1073条适格主体全称定理。 -/
theorem stateClaimantEligible1073_iff (c : StateClaimant1073) :
    stateClaimantEligible1073 c = .established ↔
      c.isDistrictCityOrAboveGovernment = .established ∨
        (c.isDesignatedDepartmentOrInstitution = .established ∧
          c.designatedByQualifyingGovernment = .established) := by
  simp [stateClaimantEligible1073, or_established_iff, FactStatus.and_eq_established_iff]

/-- 第1073条国家损失责任前提全称定理。 -/
theorem stateLossSubstantive1073_iff (violates damage loss : FactStatus) :
    stateLossSubstantive1073 violates damage loss = .established ↔
      violates = .established ∧ damage = .established ∧ loss = .established := by
  simp [stateLossSubstantive1073, FactStatus.all_eq_established_iff]

/-- 第1073条磋商权限全称定理：责任前提与主体适格同时成立才有磋商权限。 -/
theorem negotiationPower1073_iff (c : Case1073) :
    negotiationPower1073 c = .established ↔
      stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss = .established ∧
      stateClaimantEligible1073 c.claimant = .established := by
  simp [negotiationPower1073, FactStatus.and_eq_established_iff]

/-- 第1073条主体不适格（包括部门未获符合层级地方政府指定）时无磋商权限。 -/
theorem negotiationPower1073_ineligible_claimant (c : Case1073)
    (h : stateClaimantEligible1073 c.claimant = .negated) :
    negotiationPower1073 c = .negated := by
  unfold negotiationPower1073
  rw [h]
  exact and_negated_right _

/-- 第1073条仅由部门、机构求偿但未获符合层级地方政府指定的，不享有磋商权限。 -/
theorem art1073_undesignated_department_no_power (c : Case1073)
    (hgov : c.claimant.isDistrictCityOrAboveGovernment = .negated)
    (hdept : c.claimant.isDesignatedDepartmentOrInstitution = .established)
    (hdes : c.claimant.designatedByQualifyingGovernment = .negated) :
    negotiationPower1073 c = .negated := by
  apply negotiationPower1073_ineligible_claimant
  simp [stateClaimantEligible1073, hgov, hdept, hdes, FactStatus.or, FactStatus.and]

/-- 第1073条“磋商未达成一致”全称定理：须已磋商且未达成一致。 -/
theorem negotiationFailed1073_iff (c : Case1073) :
    negotiationFailed1073 c = .established ↔
      c.negotiationConducted = .established ∧ c.agreementReached = .negated := by
  simp [negotiationFailed1073, FactStatus.and_eq_established_iff, not_established_iff]

/-- 第1073条政府起诉资格全称定理：须先有磋商权限且磋商未达成一致。 -/
theorem governmentSuitPower1073_iff (c : Case1073) :
    governmentSuitPower1073 c = .established ↔
      stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss = .established ∧
      stateClaimantEligible1073 c.claimant = .established ∧
      c.negotiationConducted = .established ∧ c.agreementReached = .negated := by
  simp [governmentSuitPower1073, negotiationPower1073, negotiationFailed1073,
    FactStatus.and_eq_established_iff, not_established_iff, and_assoc]

/-- 第1073条未进行磋商或磋商未达成一致不成立时，政府不得依据第1款直接起诉。 -/
theorem governmentSuitPower1073_requires_failed_negotiation (c : Case1073)
    (h : negotiationFailed1073 c ≠ .established) :
    governmentSuitPower1073 c ≠ .established := by
  intro hs
  exact h ((FactStatus.and_eq_established_iff _ _).mp hs).2

/-- 第1073条磋商达成一致时，政府起诉资格不成立。 -/
theorem governmentSuitPower1073_blocked_by_agreement (c : Case1073)
    (h : c.agreementReached = .established) :
    negotiationFailed1073 c = .negated := by
  unfold negotiationFailed1073
  rw [h, FactStatus.not]
  cases c.negotiationConducted <;> rfl

/-- 第1073条检察院补充起诉资格（责任与主体均成立时）的全称刻画：
不进行磋商，或者磋商未达成一致且政府不起诉。 -/
theorem procuratorateSuitPower1073_iff (c : Case1073)
    (hs : stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss = .established)
    (he : stateClaimantEligible1073 c.claimant = .established) :
    procuratorateSuitPower1073 c = .established ↔
      c.negotiationConducted = .negated ∨
        (c.negotiationConducted = .established ∧
          c.agreementReached = .negated ∧ c.governmentDidNotSue = .established) := by
  unfold procuratorateSuitPower1073
  simp only [hs, he, ite_true]
  simp only [or_established_iff, not_established_iff, FactStatus.and_eq_established_iff,
    negotiationFailed1073]
  constructor
  · rintro (h | ⟨⟨hc, ha⟩, hns⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hc, ha, hns⟩
  · rintro (h | ⟨hc, ha, hns⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨hc, ha⟩, hns⟩

/-- 第1073条前款主体不进行磋商时，即使未核实政府是否不起诉，检察院补充起诉
资格已因第一分支成立。 -/
theorem procuratorateSuitPower1073_no_negotiation (c : Case1073)
    (hs : stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss = .established)
    (he : stateClaimantEligible1073 c.claimant = .established)
    (hno : c.negotiationConducted = .negated) :
    procuratorateSuitPower1073 c = .established := by
  rw [procuratorateSuitPower1073_iff c hs he]
  exact Or.inl hno

/-- 第1073条磋商未达成一致且前款主体不起诉时，检察院补充起诉资格成立。 -/
theorem procuratorateSuitPower1073_failed_and_no_suit (c : Case1073)
    (hs : stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss = .established)
    (he : stateClaimantEligible1073 c.claimant = .established)
    (hc : c.negotiationConducted = .established)
    (ha : c.agreementReached = .negated)
    (hns : c.governmentDidNotSue = .established) :
    procuratorateSuitPower1073 c = .established := by
  rw [procuratorateSuitPower1073_iff c hs he]
  exact Or.inr ⟨hc, ha, hns⟩

/-- 第1073条前款主体已起诉（`governmentDidNotSue = negated`）且磋商已进行时，
检察院补充起诉资格被排除。 -/
theorem procuratorateSuitPower1073_blocked_by_government_suit (c : Case1073)
    (hs : stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss = .established)
    (he : stateClaimantEligible1073 c.claimant = .established)
    (hc : c.negotiationConducted = .established)
    (hsuit : c.governmentDidNotSue = .negated) :
    procuratorateSuitPower1073 c = .negated := by
  unfold procuratorateSuitPower1073
  simp only [hs, he, ite_true]
  cases h : c.agreementReached <;>
    simp [h, hc, hsuit, negotiationFailed1073, FactStatus.and, FactStatus.not, FactStatus.or]

/-- 第1073条磋商已达成一致（且磋商进行）时，检察院不得再依第2款第二分支起诉。 -/
theorem procuratorateSuitPower1073_blocked_by_agreement (c : Case1073)
    (hs : stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss = .established)
    (he : stateClaimantEligible1073 c.claimant = .established)
    (hc : c.negotiationConducted = .established)
    (ha : c.agreementReached = .established) :
    procuratorateSuitPower1073 c = .negated := by
  unfold procuratorateSuitPower1073
  simp only [hs, he, ite_true]
  simp [hc, ha, negotiationFailed1073, FactStatus.and, FactStatus.not, FactStatus.or]

/-- 第1073条案件中特定主体不适格时，不凭该主体不行为推定检察院补充起诉资格
成立或否定，保留未定。 -/
theorem procuratorateSuitPower1073_ineligible_claimant_undetermined (c : Case1073)
    (hs : stateLossSubstantive1073 c.violatesLaw c.damageConduct c.causesStateLoss = .established)
    (he : stateClaimantEligible1073 c.claimant = .negated) :
    procuratorateSuitPower1073 c = .undetermined := by
  unfold procuratorateSuitPower1073
  simp [hs, he]

/-! ## 三、第1074条：海洋生态环境损害的求偿主体与检察院补充起诉 -/

/-- 第1074条案件事实：海洋污染或海洋生态破坏、国家损失、部门身份与其本法
授权、责任人是否承担损害赔偿责任、该部门是否不起诉。 -/
@[legal_model] structure Case1074 where
  pollutesMarineEnvironment : FactStatus
  destroysMarineEcology : FactStatus
  causesStateLoss : FactStatus
  /-- 主体属于“行使海洋生态环境监督管理权的部门”。 -/
  isMarineEcoSupervisionDepartment : FactStatus
  /-- 该部门依照本法规定取得相应海洋生态环境监督管理权（法律授权依据）。 -/
  authorityUnderThisCode : FactStatus
  /-- 责任人不承担损害赔偿责任（拒绝或未履行赔偿责任）。 -/
  responsiblePersonDoesNotCompensate : FactStatus
  /-- 前款规定的部门不提起诉讼。 -/
  departmentDidNotSue : FactStatus

/-- 第1074条海洋生态环境损害及国家损失前提：
污染海洋环境或者破坏海洋生态，且给国家造成损失。 -/
@[legal_model] def marineDamage1074 (c : Case1074) : FactStatus :=
  (c.pollutesMarineEnvironment.or c.destroysMarineEcology).and c.causesStateLoss

/-- 第1074条求偿主体资格：须同时属于海洋生态环境监督管理部门并依照本法规定
行使该监督管理权。 -/
@[legal_model] def marineDepartmentEligible1074 (c : Case1074) : FactStatus :=
  c.isMarineEcoSupervisionDepartment.and c.authorityUnderThisCode

/-- 第1074条第1款海洋生态环境损害赔偿要求与起诉权限：
符合海洋损害及国家损失前提的，由依照本法规定行使海洋生态环境监督管理权的
部门对责任人提出损害赔偿要求，并可以向人民法院提起诉讼；起诉为权限而非义务，
条文未将“责任人不承担赔偿责任”设为该部门起诉的前置条件。 -/
@[legal_model] def marineDepartmentPower1074 (c : Case1074) : FactStatus :=
  (marineDamage1074 c).and (marineDepartmentEligible1074 c)

/-- 第1074条第2款人民检察院补充起诉资格：
海洋损害及国家损失成立、前款部门适格，且责任人不承担损害赔偿责任、前款部门
不提起诉讼时，人民检察院可以依法向人民法院提起诉讼。若案件中特定主体不是
本法授权的海洋生态环境监督管理部门，不凭其不行为推定检察院资格成立或否定，
保留未定。 -/
@[legal_model] def procuratorateSuitPower1074 (c : Case1074) : FactStatus :=
  let damage := marineDamage1074 c
  let eligible := marineDepartmentEligible1074 c
  if damage = .established then
    if eligible = .established then
      c.responsiblePersonDoesNotCompensate.and c.departmentDidNotSue
    else .undetermined
  else damage

@[legal_model] def art1074DamageModel : LegalModel (Case1074 → FactStatus) :=
  ⟨{ source := srcArt1074p1
     methods := [.literal]
     conclusion := "第1074条以污染海洋环境、破坏海洋生态给国家造成损失为前提，较第1073条未另设“违反法律规定”文字前提。"
     scopeNote := "仅判断海洋生态环境损害与国家损失前提；不将第1073条的“违反法律规定”文字移入本条，不判断海洋功能区划、损害数额或修复费用。"
     externalFacts := ["是否污染海洋环境；是否破坏海洋生态；是否给国家造成损失。"] },
   marineDamage1074⟩

@[legal_model] def art1074DepartmentEligibleModel :
    LegalModel (Case1074 → FactStatus) :=
  ⟨{ source := srcArt1074p1
     methods := [.literal, .systematic]
     conclusion := "第1074条求偿主体是依照本法规定行使海洋生态环境监督管理权的部门；仅具部门名称但无本法授权依据的，不享有本条求偿权限。"
     scopeNote := "仅判断主体身份与授权依据是否同时成立；具体部门名称、职权划转和授权文件由外部核定，不将一般地方人民政府直接视为本条适格主体。"
     externalFacts := ["主体是否为海洋生态环境监督管理部门；是否依照本法规定行使相应海洋生态环境监督管理权。"] },
   marineDepartmentEligible1074⟩

@[legal_model] def art1074DepartmentPowerModel :
    LegalModel (Case1074 → FactStatus) :=
  ⟨{ source := srcArt1074p1
     methods := [.literal, .systematic]
     conclusion := "海洋生态环境损害及国家损失成立且求偿主体适格的，由该部门对责任人提出损害赔偿要求，并可以向人民法院提起诉讼。"
     scopeNote := "仅判断第1074条第1款提出赔偿要求与起诉的权限；起诉为“可以”的权限不是义务，条文亦未将“责任人不承担赔偿责任”设为该部门起诉的前置条件。不代替海洋生态环境损害索赔的其他程序规定。"
     externalFacts := ["海洋损害与国家损失前提；部门身份及本法授权依据。"] },
   marineDepartmentPower1074⟩

@[legal_model] def art1074ProcuratorateSuitModel :
    LegalModel (Case1074 → FactStatus) :=
  ⟨{ source := srcArt1074p2
     methods := [.literal, .systematic]
     supporting := [⟨srcArt1074p1, .relatedProvision, "第1款规定海洋生态环境损害求偿部门及其赔偿要求、起诉路径。"⟩]
     conclusion := "责任人不承担损害赔偿责任且前款规定的部门不提起诉讼的，人民检察院可以依法向人民法院提起诉讼；该资格为补充性、裁量性权限。"
     scopeNote := "仅判断第1074条第2款检察院补充起诉资格；须同时具备海洋损害与国家损失、前款适格部门、责任人不承担赔偿责任及前款部门不起诉。若案件中特定主体非本法授权部门，不凭其不行为推定检察院资格成立或否定，保留未定；“可以”不解释为必须起诉。"
     externalFacts := ["海洋损害与国家损失前提；前款部门是否适格；责任人是否不承担损害赔偿责任；前款部门是否不起诉。"] },
   procuratorateSuitPower1074⟩

/-- 第1074条海洋损害与国家损失前提全称定理。 -/
theorem marineDamage1074_iff (c : Case1074) :
    marineDamage1074 c = .established ↔
      (c.pollutesMarineEnvironment = .established ∨
        c.destroysMarineEcology = .established) ∧
      c.causesStateLoss = .established := by
  simp [marineDamage1074, or_established_iff, FactStatus.and_eq_established_iff]

/-- 第1074条求偿主体资格全称定理。 -/
theorem marineDepartmentEligible1074_iff (c : Case1074) :
    marineDepartmentEligible1074 c = .established ↔
      c.isMarineEcoSupervisionDepartment = .established ∧
      c.authorityUnderThisCode = .established := by
  simp [marineDepartmentEligible1074, FactStatus.and_eq_established_iff]

/-- 第1074条第1款部门权限全称定理。 -/
theorem marineDepartmentPower1074_iff (c : Case1074) :
    marineDepartmentPower1074 c = .established ↔
      (c.pollutesMarineEnvironment = .established ∨
        c.destroysMarineEcology = .established) ∧
      c.causesStateLoss = .established ∧
      c.isMarineEcoSupervisionDepartment = .established ∧
      c.authorityUnderThisCode = .established := by
  simp [marineDepartmentPower1074, marineDamage1074, marineDepartmentEligible1074,
    or_established_iff, FactStatus.and_eq_established_iff, and_assoc]

/-- 第1074条未依照本法取得海洋生态环境监督管理权的部门，不享有第1款求偿与
起诉权限。 -/
theorem art1074_no_authority_no_power (c : Case1074)
    (h : c.authorityUnderThisCode = .negated) :
    marineDepartmentPower1074 c = .negated := by
  unfold marineDepartmentPower1074 marineDepartmentEligible1074
  have he : c.isMarineEcoSupervisionDepartment.and c.authorityUnderThisCode = .negated := by
    rw [h]
    exact and_negated_right _
  rw [he]
  exact and_negated_right _

/-- 第1074条一般地方人民政府等非海洋生态环境监督管理部门不落入第1款求偿
主体范围。 -/
theorem art1074_non_marine_department_no_power (c : Case1074)
    (h : c.isMarineEcoSupervisionDepartment = .negated) :
    marineDepartmentPower1074 c = .negated := by
  unfold marineDepartmentPower1074 marineDepartmentEligible1074
  rw [h]
  rw [and_negated_left]
  exact and_negated_right _

/-- 第1074条未核定本法授权依据时，第1款求偿权限保留未定，不推定有权。 -/
theorem art1074_unverified_authority_undetermined (c : Case1074)
    (hd : marineDamage1074 c = .established)
    (hi : c.isMarineEcoSupervisionDepartment = .established)
    (ha : c.authorityUnderThisCode = .undetermined) :
    marineDepartmentPower1074 c = .undetermined := by
  unfold marineDepartmentPower1074 marineDepartmentEligible1074
  rw [hd, hi, ha]
  simp [FactStatus.and]

/-- 第1074条第2款检察院补充起诉资格（损害与部门资格均成立时）全称定理：
责任人不承担赔偿责任且前款部门不起诉。 -/
theorem procuratorateSuitPower1074_iff (c : Case1074)
    (hd : marineDamage1074 c = .established)
    (he : marineDepartmentEligible1074 c = .established) :
    procuratorateSuitPower1074 c = .established ↔
      c.responsiblePersonDoesNotCompensate = .established ∧
      c.departmentDidNotSue = .established := by
  unfold procuratorateSuitPower1074
  simp only [hd, he, ite_true]
  simp [FactStatus.and_eq_established_iff]

/-- 第1074条责任人已承担损害赔偿责任的，检察院补充起诉资格不成立。 -/
theorem procuratorateSuitPower1074_performance_blocks (c : Case1074)
    (hd : marineDamage1074 c = .established)
    (he : marineDepartmentEligible1074 c = .established)
    (h : c.responsiblePersonDoesNotCompensate = .negated) :
    procuratorateSuitPower1074 c = .negated := by
  unfold procuratorateSuitPower1074
  simp only [hd, he, ite_true]
  rw [h]
  exact and_negated_left _

/-- 第1074条前款部门已提起诉讼的，检察院补充起诉资格不成立。 -/
theorem procuratorateSuitPower1074_department_suit_blocks (c : Case1074)
    (hd : marineDamage1074 c = .established)
    (he : marineDepartmentEligible1074 c = .established)
    (h : c.departmentDidNotSue = .negated) :
    procuratorateSuitPower1074 c = .negated := by
  unfold procuratorateSuitPower1074
  simp only [hd, he, ite_true]
  rw [h]
  exact and_negated_right _

/-- 第1074条海洋损害成立但特定主体非前款适格部门的，不凭该主体不行为推定
检察院补充起诉资格，保留未定。 -/
theorem procuratorateSuitPower1074_ineligible_department_undetermined (c : Case1074)
    (hd : marineDamage1074 c = .established)
    (he : marineDepartmentEligible1074 c = .negated) :
    procuratorateSuitPower1074 c = .undetermined := by
  unfold procuratorateSuitPower1074
  simp [hd, he]

/-! ## 四、第1075条与第147条第2–4款：民事公益诉讼原告范围与社会组织资格 -/

/-- 第147条第2款规定社会组织资格事实：设区的市级以上人民政府民政部门
登记、专门从事生态环境保护公益活动、连续年数及无违法记录。连续年数为经外部
核定的完整年数，不折算为固定天数。 -/
@[legal_model] structure SocialOrganizationFacts where
  registeredAtDistrictCityOrAboveCivilAffairs : FactStatus
  specializedInEcoEnvironmentalPublicWelfare : FactStatus
  continuousYears : Nat
  noIllegalRecord : FactStatus

/-- 第147条第2款第（二）项“连续五年以上”门槛：以完整年数计，满五年（含第五年）
成立，不足五年为否定。 -/
@[legal_model] def fiveYearsOrMore (years : Nat) : FactStatus :=
  FactStatus.ofBool (decide (5 ≤ years))

/-- 第147条第2款社会组织资格：登记、专门从事、连续五年以上且无违法记录四项
并列，并须同时满足。 -/
@[legal_model] def socialOrganizationQualifies147 (o : SocialOrganizationFacts) : FactStatus :=
  FactStatus.all
    [ o.registeredAtDistrictCityOrAboveCivilAffairs
    , o.specializedInEcoEnvironmentalPublicWelfare
    , fiveYearsOrMore o.continuousYears
    , o.noIllegalRecord ]

/-- 第1075条案件事实：违法行为、污染或破坏生态等行为、社会公共利益损害、
原告是否检察院或社会组织及社会组织自身资格事实。 -/
@[legal_model] structure Case1075 where
  violatesLaw : FactStatus
  damageConduct : FactStatus
  harmsPublicInterest : FactStatus
  claimantIsProcuratorate : FactStatus
  claimantIsSocialOrganization : FactStatus
  organization : SocialOrganizationFacts

/-- 第1075条实体前提：违反法律规定，污染环境、破坏生态等损害社会公共利益。 -/
@[legal_model] def publicInterestSubstantive1075 (c : Case1075) : FactStatus :=
  FactStatus.all [c.violatesLaw, c.damageConduct, c.harmsPublicInterest]

/-- 第1075条民事公益诉讼起诉资格：人民检察院，或者符合第147条第2款规定的
社会组织。本模型判断“可以依法起诉”的原告资格，不设定必须起诉义务；不符合
条件的社会组织、个人或其他主体不享有本条原告资格。 -/
@[legal_model] def plaintiffStanding1075 (c : Case1075) : FactStatus :=
  (publicInterestSubstantive1075 c).and
    (c.claimantIsProcuratorate.or
      (c.claimantIsSocialOrganization.and
        (socialOrganizationQualifies147 c.organization)))

/-- 第147条第3款人民法院受理义务事实：符合条件的社会组织提起民事公益诉讼，
法院应当依法受理；已受理与否为独立事实。 -/
@[legal_model] structure CourtAcceptance147 where
  claimantIsSocialOrganization : FactStatus
  organizationQualifies : FactStatus
  filedCivilPublicInterestSuit : FactStatus
  courtAccepted : FactStatus

/-- 第147条第3款受理义务的触发条件：符合前款规定的社会组织已向人民法院提起
民事公益诉讼。 -/
@[legal_model] def courtAcceptanceDuty147 (c : CourtAcceptance147) : FactStatus :=
  c.claimantIsSocialOrganization.and
    (c.organizationQualifies.and c.filedCivilPublicInterestSuit)

/-- 第147条第3款受理义务违反：受理义务已触发而法院未依法受理。 -/
@[legal_model] def courtAcceptanceViolation147 (c : CourtAcceptance147) : FactStatus :=
  (courtAcceptanceDuty147 c).and c.courtAccepted.not

/-- 第147条第4款禁止事实：社会组织是否提起诉讼、是否通过诉讼牟取经济利益。 -/
@[legal_model] structure SocialOrgProfit147 where
  isSocialOrganization : FactStatus
  broughtCivilPublicInterestSuit : FactStatus
  seeksEconomicBenefitThroughLitigation : FactStatus

/-- 第147条第4款禁止违反：提起诉讼的社会组织不得通过诉讼牟取经济利益。 -/
@[legal_model] def socialOrgProfitViolation147 (c : SocialOrgProfit147) : FactStatus :=
  c.isSocialOrganization.and
    (c.broughtCivilPublicInterestSuit.and c.seeksEconomicBenefitThroughLitigation)

@[legal_model] def art147FiveYearModel : LegalModel (Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 147, "2.2"⟩,
          "（二）专门从事生态环境保护公益活动连续五年以上且无违法记录。"⟩
     methods := [.literal]
     conclusion := "“连续五年以上”以连续满五年为最低门槛（含第五年），不足五年不满足该项条件。"
     scopeNote := "输入为经外部核定的连续专门从事生态环境保护公益活动的完整年数，不折算为固定天数，也不判断活动是否属于“生态环境保护公益活动”或连续是否中断后重新起算。"
     assumptions := ["“五年以上”包含第五年（满5个完整年即成立）；年数为自然数计。"]
     externalFacts := ["经核定的连续从事生态环境保护公益活动的完整年数及是否中断。"] },
   fiveYearsOrMore⟩

@[legal_model] def art147SocialOrgQualificationModel :
    LegalModel (SocialOrganizationFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 147, "2"⟩,
          "污染环境、破坏生态等损害社会公共利益的，符合下列条件的社会组织可以依法向人民法院提起民事公益诉讼："⟩
     methods := [.literal, .systematic]
     supporting :=
       [ ⟨⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 147, "2.1"⟩,
            "（一）依法在设区的市级以上人民政府民政部门登记；"⟩, .relatedProvision,
           "第147条第2款第（一）项登记条件。"⟩
       , ⟨⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 147, "2.2"⟩,
            "（二）专门从事生态环境保护公益活动连续五年以上且无违法记录。"⟩, .relatedProvision,
           "第147条第2款第（二）项专门从事、连续五年以上及无违法记录条件。"⟩ ]
     conclusion := "“符合本法规定的社会组织”须同时满足：依法在设区的市级以上人民政府民政部门登记；专门从事生态环境保护公益活动；连续五年以上；无违法记录。"
     scopeNote := "仅判断第147条第2款社会组织资格；登记机关层级、活动专门性与连续性、违法记录均须外部核实。第147条第1款鼓励性规定不构成社会组织义务；未登记或不足条件的社会组织不属于第1075条原告范围。"
     externalFacts := ["是否依法在设区的市级以上人民政府民政部门登记；是否专门从事生态环境保护公益活动；连续从事的完整年数及是否满五年；有无违法记录。"] },
   socialOrganizationQualifies147⟩

@[legal_model] def art1075SubstantiveModel :
    LegalModel (Case1075 → FactStatus) :=
  ⟨{ source := srcArt1075
     methods := [.literal]
     conclusion := "违反法律规定，污染环境、破坏生态等损害社会公共利益的，才进入第1075条民事公益诉讼原告资格判断。"
     scopeNote := "仅判断第1075条实体前提；“污染环境、破坏生态等”中的“等”保持开放，不将“损害社会公共利益”认定为对特定私人权益或国家损失的当然推定。"
     externalFacts := ["行为是否违反法律规定；是否污染环境、破坏生态等；是否损害社会公共利益。"] },
   publicInterestSubstantive1075⟩

@[legal_model] def art1075StandingModel :
    LegalModel (Case1075 → FactStatus) :=
  ⟨{ source := srcArt1075
     methods := [.literal, .systematic]
     supporting :=
       [ ⟨⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 147, "2"⟩,
            "污染环境、破坏生态等损害社会公共利益的，符合下列条件的社会组织可以依法向人民法院提起民事公益诉讼："⟩, .relatedProvision,
           "第147条第2款界定“符合本法规定的社会组织”，第1075条据此限定社会组织原告范围。"⟩ ]
     conclusion := "第1075条民事公益诉讼原告限于人民检察院或者符合第147条第2款规定的社会组织；两者均须以违反法律、污染环境破坏生态等损害社会公共利益为前提。"
     scopeNote := "仅判断原告资格（“可以依法向人民法院提起诉讼”），不将“可以”解释为必须起诉；个人、未登记或不符合条件的社会组织不享有本条原告资格；不判断检察机关内部管辖、诉前程序或社会组织章程业务范围等外部事项。"
     externalFacts := ["实体前提三项事实；原告是否为人民检察院或社会组织；社会组织是否符合第147条第2款四项条件。"] },
   plaintiffStanding1075⟩

@[legal_model] def art147CourtAcceptanceModel :
    LegalModel (CourtAcceptance147 → FactStatus) :=
  ⟨{ source := srcArt147p3
     methods := [.literal]
     conclusion := "符合第147条第2款规定的社会组织向人民法院提起民事公益诉讼的，人民法院应当依法受理。"
     scopeNote := "仅判断第147条第3款受理义务的触发与违反；不判断起诉是否符合其他受理条件、级别管辖或诉讼费用。"
     externalFacts := ["原告是否为符合条件的社会组织；是否已提起民事公益诉讼；人民法院是否已依法受理。"] },
   courtAcceptanceDuty147⟩

@[legal_model] def art147CourtViolationModel :
    LegalModel (CourtAcceptance147 → FactStatus) :=
  ⟨{ source := srcArt147p3
     methods := [.literal, .systematic]
     supporting := [⟨srcArt147p3, .relatedProvision, "同款同时确立受理义务与行为标准。"⟩]
     conclusion := "受理义务已触发（适格社会组织依法提起民事公益诉讼）而人民法院未依法受理的，构成第147条第3款受理义务违反。"
     scopeNote := "仅判断受理义务是否被违反；不判断未受理的裁判理由是否合法，也不自动决定上诉、再审或其他救济。"
     externalFacts := ["受理义务是否已触发；人民法院是否已依法受理。"] },
   courtAcceptanceViolation147⟩

@[legal_model] def art147ProfitProhibitionModel :
    LegalModel (SocialOrgProfit147 → FactStatus) :=
  ⟨{ source := srcArt147p4
     methods := [.literal]
     conclusion := "提起诉讼的社会组织不得通过诉讼牟取经济利益；该禁止仅针对已经提起诉讼的社会组织。"
     scopeNote := "仅判断第147条第4款禁止的违反；不判断何为“牟取经济利益”、诉讼费用补偿或合理代理成本，也不将检察院或其他原告纳入本禁止对象。"
     externalFacts := ["主体是否为提起诉讼的社会组织；是否通过诉讼牟取经济利益。"] },
   socialOrgProfitViolation147⟩

/-- 第147条第2款“连续五年以上”门槛全称定理。 -/
theorem fiveYearsOrMore_iff (years : Nat) :
    fiveYearsOrMore years = .established ↔ 5 ≤ years := by
  unfold fiveYearsOrMore FactStatus.ofBool
  by_cases h : 5 ≤ years <;> simp [h]

/-- 第147条第2款社会组织资格全称定理：四项条件同时成立。 -/
theorem socialOrganizationQualifies147_iff (o : SocialOrganizationFacts) :
    socialOrganizationQualifies147 o = .established ↔
      o.registeredAtDistrictCityOrAboveCivilAffairs = .established ∧
      o.specializedInEcoEnvironmentalPublicWelfare = .established ∧
      5 ≤ o.continuousYears ∧
      o.noIllegalRecord = .established := by
  simp [socialOrganizationQualifies147, FactStatus.all_eq_established_iff, fiveYearsOrMore_iff]

/-- 第147条第2款连续年数不足五年的，社会组织资格为否定。 -/
theorem socialOrganizationQualifies147_under_five_years (o : SocialOrganizationFacts)
    (h : o.continuousYears < 5) :
    socialOrganizationQualifies147 o = .negated := by
  apply all_eq_negated_of_mem_negated
  simp [fiveYearsOrMore, FactStatus.ofBool, Nat.not_le.mpr h]

/-- 第147条第2款连续年数恰满五年的，在其余三项均成立时资格成立；连续四年时
资格不成立（临界端点回归）。 -/
theorem socialOrganizationQualifies147_five_year_boundary :
    socialOrganizationQualifies147
      { registeredAtDistrictCityOrAboveCivilAffairs := .established,
        specializedInEcoEnvironmentalPublicWelfare := .established,
        continuousYears := 5,
        noIllegalRecord := .established } = .established ∧
    socialOrganizationQualifies147
      { registeredAtDistrictCityOrAboveCivilAffairs := .established,
        specializedInEcoEnvironmentalPublicWelfare := .established,
        continuousYears := 4,
        noIllegalRecord := .established } = .negated := by
  decide

/-- 第1075条实体前提全称定理。 -/
theorem publicInterestSubstantive1075_iff (c : Case1075) :
    publicInterestSubstantive1075 c = .established ↔
      c.violatesLaw = .established ∧
      c.damageConduct = .established ∧
      c.harmsPublicInterest = .established := by
  simp [publicInterestSubstantive1075, FactStatus.all_eq_established_iff]

/-- 第1075条原告资格全称定理：实体前提成立，且为人民检察院或者符合第147条
第2款规定的社会组织。 -/
theorem plaintiffStanding1075_iff (c : Case1075) :
    plaintiffStanding1075 c = .established ↔
      publicInterestSubstantive1075 c = .established ∧
      (c.claimantIsProcuratorate = .established ∨
        (c.claimantIsSocialOrganization = .established ∧
          socialOrganizationQualifies147 c.organization = .established)) := by
  simp [plaintiffStanding1075, or_established_iff, FactStatus.and_eq_established_iff]

/-- 第1075条人民检察院原告资格：实体前提成立时，人民检察院享有起诉资格；
不需要另行满足社会组织登记与五年条件。 -/
theorem procuratorateStanding1075_iff (c : Case1075)
    (hp : c.claimantIsProcuratorate = .established) :
    plaintiffStanding1075 c = .established ↔
      publicInterestSubstantive1075 c = .established := by
  rw [plaintiffStanding1075_iff]
  simp [hp]

/-- 第1075条社会组织原告资格：须为社会组织且符合第147条第2款全部条件。 -/
theorem socialOrganizationStanding1075_iff (c : Case1075)
    (hp : c.claimantIsProcuratorate = .negated)
    (ho : c.claimantIsSocialOrganization = .established) :
    plaintiffStanding1075 c = .established ↔
      publicInterestSubstantive1075 c = .established ∧
        socialOrganizationQualifies147 c.organization = .established := by
  rw [plaintiffStanding1075_iff]
  simp [hp, ho]

/-- 第1075条不符合第147条第2款的社会组织不享有原告资格。 -/
theorem plaintiffStanding1075_unqualified_social_org (c : Case1075)
    (hp : c.claimantIsProcuratorate = .negated)
    (hq : socialOrganizationQualifies147 c.organization = .negated) :
    plaintiffStanding1075 c = .negated := by
  unfold plaintiffStanding1075
  rw [hp, hq]
  rw [and_negated_right c.claimantIsSocialOrganization]
  rw [or_negated_negated]
  exact and_negated_right _

/-- 第1075条个人或其他非检察院、非社会组织的主体不享有本条原告资格。 -/
theorem plaintiffStanding1075_other_plaintiff (c : Case1075)
    (hp : c.claimantIsProcuratorate = .negated)
    (ho : c.claimantIsSocialOrganization = .negated) :
    plaintiffStanding1075 c = .negated := by
  unfold plaintiffStanding1075
  rw [hp, ho]
  rw [and_negated_left]
  rw [or_negated_negated]
  exact and_negated_right _

/-- 第147条第3款受理义务触发全称定理。 -/
theorem courtAcceptanceDuty147_iff (c : CourtAcceptance147) :
    courtAcceptanceDuty147 c = .established ↔
      c.claimantIsSocialOrganization = .established ∧
      c.organizationQualifies = .established ∧
      c.filedCivilPublicInterestSuit = .established := by
  simp [courtAcceptanceDuty147, FactStatus.and_eq_established_iff]

/-- 第147条第3款受理义务违反全称定理：受理义务触发且法院未依法受理。 -/
theorem courtAcceptanceViolation147_iff (c : CourtAcceptance147) :
    courtAcceptanceViolation147 c = .established ↔
      courtAcceptanceDuty147 c = .established ∧ c.courtAccepted = .negated := by
  simp [courtAcceptanceViolation147, FactStatus.and_eq_established_iff, not_established_iff]

/-- 第147条第3款不满足“符合前款规定的社会组织”时，人民法院受理义务不成立，
不产生本款受理义务违反。 -/
theorem courtAcceptanceViolation147_unqualified (c : CourtAcceptance147)
    (hq : c.organizationQualifies = .negated) :
    courtAcceptanceViolation147 c = .negated := by
  unfold courtAcceptanceViolation147 courtAcceptanceDuty147
  rw [hq]
  rw [and_negated_left c.filedCivilPublicInterestSuit]
  rw [and_negated_right c.claimantIsSocialOrganization]
  exact and_negated_left _

/-- 第147条第4款禁止违反全称定理：已起诉的社会组织通过诉讼牟取经济利益。 -/
theorem socialOrgProfitViolation147_iff (c : SocialOrgProfit147) :
    socialOrgProfitViolation147 c = .established ↔
      c.isSocialOrganization = .established ∧
      c.broughtCivilPublicInterestSuit = .established ∧
      c.seeksEconomicBenefitThroughLitigation = .established := by
  simp [socialOrgProfitViolation147, FactStatus.and_eq_established_iff]

/-- 第147条第4款未提起诉讼的社会组织不构成本款禁止违反。 -/
theorem socialOrgProfitViolation147_no_suit (c : SocialOrgProfit147)
    (h : c.broughtCivilPublicInterestSuit = .negated) :
    socialOrgProfitViolation147 c = .negated := by
  unfold socialOrgProfitViolation147
  rw [h]
  rw [and_negated_left c.seeksEconomicBenefitThroughLitigation]
  exact and_negated_right _

/-! ## 五、边界与未定状态回归例（匿名 example） -/

-- 第1070条：有民事权益损害但本法是否规定未核实时，两条法源路径均未定，不默认转致民法典。
example :
    (civilLiabilityReferral .established .undetermined).thisCodeRuleApplies = .undetermined ∧
    (civilLiabilityReferral .established .undetermined).civilCodeRuleApplies = .undetermined := by
  decide

-- 第1070条：仅有国家损失或公共利益损害而无他人民事权益损害时，不适用本条转致。
example :
    (civilLiabilityReferral .negated .negated).civilCodeRuleApplies = .negated := by
  decide

-- 第1073条：县级人民政府或未获指定的部门不属于第1款适格求偿主体。
example :
    stateClaimantEligible1073
      { isDistrictCityOrAboveGovernment := .negated,
        isDesignatedDepartmentOrInstitution := .established,
        designatedByQualifyingGovernment := .negated } = .negated := by
  decide

-- 第1073条：磋商未进行时，政府不得依据第1款起诉；但检察院补充起诉第一分支成立。
example :
    let cl : StateClaimant1073 :=
      { isDistrictCityOrAboveGovernment := .established,
        isDesignatedDepartmentOrInstitution := .negated,
        designatedByQualifyingGovernment := .negated }
    let c : Case1073 :=
      { violatesLaw := .established, damageConduct := .established,
        causesStateLoss := .established, claimant := cl,
        negotiationConducted := .negated, agreementReached := .negated,
        governmentDidNotSue := .undetermined }
    governmentSuitPower1073 c = .negated ∧
    procuratorateSuitPower1073 c = .established := by
  decide

-- 第1073条：磋商未达成一致但政府是否不起诉未核实时，检察院资格保留未定。
example :
    let cl : StateClaimant1073 :=
      { isDistrictCityOrAboveGovernment := .established,
        isDesignatedDepartmentOrInstitution := .negated,
        designatedByQualifyingGovernment := .negated }
    let c : Case1073 :=
      { violatesLaw := .established, damageConduct := .established,
        causesStateLoss := .established, claimant := cl,
        negotiationConducted := .established, agreementReached := .negated,
        governmentDidNotSue := .undetermined }
    governmentSuitPower1073 c = .established ∧
    procuratorateSuitPower1073 c = .undetermined := by
  decide

-- 第1074条：海洋损害成立但部门授权依据未核实时，部门求偿权限保留未定。
example :
    let c : Case1074 :=
      { pollutesMarineEnvironment := .established, destroysMarineEcology := .negated,
        causesStateLoss := .established, isMarineEcoSupervisionDepartment := .established,
        authorityUnderThisCode := .undetermined,
        responsiblePersonDoesNotCompensate := .established,
        departmentDidNotSue := .established }
    marineDepartmentPower1074 c = .undetermined := by
  decide

-- 第1074条：责任人已承担赔偿责任或前款部门已起诉时，检察院补充起诉资格不成立。
example :
    let c : Case1074 :=
      { pollutesMarineEnvironment := .negated, destroysMarineEcology := .established,
        causesStateLoss := .established, isMarineEcoSupervisionDepartment := .established,
        authorityUnderThisCode := .established,
        responsiblePersonDoesNotCompensate := .negated,
        departmentDidNotSue := .established }
    procuratorateSuitPower1074 c = .negated := by
  decide

-- 第1075条与第147条：连续四年不满足“连续五年以上”；连续五年则满足（其余条件成立时）。
example :
    socialOrganizationQualifies147
      { registeredAtDistrictCityOrAboveCivilAffairs := .established,
        specializedInEcoEnvironmentalPublicWelfare := .established,
        continuousYears := 4,
        noIllegalRecord := .established } = .negated ∧
    socialOrganizationQualifies147
      { registeredAtDistrictCityOrAboveCivilAffairs := .established,
        specializedInEcoEnvironmentalPublicWelfare := .established,
        continuousYears := 5,
        noIllegalRecord := .established } = .established := by
  decide

-- 第1075条：检察院起诉不以社会组织登记条件为前提；未符合条件的社会组织不得起诉。
example :
    let org : SocialOrganizationFacts :=
      { registeredAtDistrictCityOrAboveCivilAffairs := .established,
        specializedInEcoEnvironmentalPublicWelfare := .established,
        continuousYears := 4,
        noIllegalRecord := .established }
    let prose : Case1075 :=
      { violatesLaw := .established, damageConduct := .established,
        harmsPublicInterest := .established, claimantIsProcuratorate := .established,
        claimantIsSocialOrganization := .negated, organization := org }
    let unqual : Case1075 :=
      { violatesLaw := .established, damageConduct := .established,
        harmsPublicInterest := .established, claimantIsProcuratorate := .negated,
        claimantIsSocialOrganization := .established, organization := org }
    plaintiffStanding1075 prose = .established ∧
    plaintiffStanding1075 unqual = .negated := by
  decide

-- 第147条第3、4款：适格社会组织起诉而法院未受理构成受理义务违反；未起诉不违反
-- 牟取经济利益禁止。
example :
    let acceptance : CourtAcceptance147 :=
      { claimantIsSocialOrganization := .established, organizationQualifies := .established,
        filedCivilPublicInterestSuit := .established, courtAccepted := .negated }
    let noSuit : SocialOrgProfit147 :=
      { isSocialOrganization := .established, broughtCivilPublicInterestSuit := .negated,
        seeksEconomicBenefitThroughLitigation := .established }
    courtAcceptanceViolation147 acceptance = .established ∧
    socialOrgProfitViolation147 noSuit = .negated := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.EcoDamageLiability
