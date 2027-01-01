import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国反家庭暴力法》第一条至第六条：总则

《中华人民共和国反家庭暴力法》（`cn_06_023`，2015-12-27 通过，2016-03-01 施行）第一章总则：
- 第一条：立法目的（预防制止家暴、保护家庭成员权益、维护家庭关系、促进和谐稳定）；
- 第二条：家庭暴力定义（家庭成员之间、列举方式、身体精神等侵害）；
- 第三条：家庭成员互助互爱和睦及义务；国家、社会、家庭共同责任；禁止任何形式家暴（三款）；
- 第四条：县级以上妇儿工作机构组织协调指导督促；有关部门/司法/团体/组织/居村委/企事业单位依法做好；各级政府必要经费保障（三款）；
- 第五条：预防为主、教育矫治惩处相结合；尊重受害人真实意愿、保护隐私；特定群体特殊保护（三款）；
- 第六条：国家宣传教育普及知识增强意识；工会共青团妇联残联各自范围组织宣传；媒体宣传；学校幼儿园教育（四款）。

本模块不认定立法缺陷；家庭暴力具体认定、机构身份及履职事实由外部事实或有权解释核定。
-/

namespace CnLaw.Semantics.Social.DomesticViolence.GeneralProvisions

open CnLaw CnLaw.Organization

@[legal_model] structure Art1Facts where
  preventsAndStopsDomesticViolence : FactStatus
  protectsLegitimateRightsOfFamilyMembers : FactStatus
  maintainsEqualHarmoniousCivilizedFamilyRelations : FactStatus
  promotesFamilyHarmonyAndSocialStability : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art1 :
    LegalModel (Art1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 1 "1"
       "为了预防和制止家庭暴力，保护家庭成员的合法权益，维护平等、和睦、文明的家庭关系，促进家庭和谐、社会稳定，制定本法。"
     methods := [.literal]
     conclusion := "第1条四项立法目的全部成立的，要求成立；任一项不成立的不成立。"
     scopeNote := "只核第1条立法目的：具体认定由外部事实或有权解释核定；本条规定立法目的，不直接设定具体权利义务。"
     externalFacts := ["是否预防和制止家庭暴力", "是否保护家庭成员的合法权益", "是否维护平等、和睦、文明的家庭关系", "是否促进家庭和谐、社会稳定"] },
   fun f =>
     ((f.preventsAndStopsDomesticViolence.and
        f.protectsLegitimateRightsOfFamilyMembers).and
        f.maintainsEqualHarmoniousCivilizedFamilyRelations).and
        f.promotesFamilyHarmonyAndSocialStability⟩

theorem art1_iff (f : Art1Facts) :
    art1.expected f = .established ↔
      (f.preventsAndStopsDomesticViolence = .established ∧
        f.protectsLegitimateRightsOfFamilyMembers = .established ∧
        f.maintainsEqualHarmoniousCivilizedFamilyRelations = .established ∧
        f.promotesFamilyHarmonyAndSocialStability = .established) := by
  unfold art1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art1_negated_iff (f : Art1Facts) :
    art1.expected f = .negated ↔
      (f.preventsAndStopsDomesticViolence = .negated ∨
        f.protectsLegitimateRightsOfFamilyMembers = .negated ∨
        f.maintainsEqualHarmoniousCivilizedFamilyRelations = .negated ∨
        f.promotesFamilyHarmonyAndSocialStability = .negated) := by
  unfold art1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art1_edges :
    art1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art1.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art1.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art2Facts where
  betweenFamilyMembers : FactStatus
  usesBeatingBindingMaimingRestrictingLibertyOrFrequentAbuseIntimidationEtc : FactStatus
  inflictsPhysicalMentalOrOtherHarm : FactStatus
  isDomesticViolenceWithinMeaningOfThisLaw : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art2 :
    LegalModel (Art2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 2 "1"
       "本法所称家庭暴力，是指家庭成员之间以殴打、捆绑、残害、限制人身自由以及经常性谩骂、恐吓等方式实施的身体、精神等侵害行为。"
     methods := [.literal]
     conclusion := "家庭成员之间 ∧ 实施列举方式侵害 ∧ 造成身体、精神等侵害 → 属于本法所称家庭暴力；要件不全视为未触发。"
     scopeNote := "只核第2条家庭暴力定义三要件：家庭成员之间、列举及类似方式、身体精神等侵害认定由外部事实或有权解释核定；“等方式”不以列举为封闭。"
     externalFacts := ["是否发生在家庭成员之间", "是否以殴打、捆绑、残害、限制人身自由以及经常性谩骂、恐吓等方式实施", "是否造成身体、精神等侵害", "是否属于本法所称家庭暴力"] },
   fun f =>
     ((f.betweenFamilyMembers.and
        f.usesBeatingBindingMaimingRestrictingLibertyOrFrequentAbuseIntimidationEtc).and
        f.inflictsPhysicalMentalOrOtherHarm).not.or
        f.isDomesticViolenceWithinMeaningOfThisLaw⟩

theorem art2_iff (f : Art2Facts) :
    art2.expected f = .established ↔
      ((f.betweenFamilyMembers = .negated ∨
          f.usesBeatingBindingMaimingRestrictingLibertyOrFrequentAbuseIntimidationEtc = .negated ∨
          f.inflictsPhysicalMentalOrOtherHarm = .negated) ∨
        f.isDomesticViolenceWithinMeaningOfThisLaw = .established) := by
  unfold art2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art2_negated_iff (f : Art2Facts) :
    art2.expected f = .negated ↔
      (f.betweenFamilyMembers = .established ∧
        f.usesBeatingBindingMaimingRestrictingLibertyOrFrequentAbuseIntimidationEtc = .established ∧
        f.inflictsPhysicalMentalOrOtherHarm = .established ∧
        f.isDomesticViolenceWithinMeaningOfThisLaw = .negated) := by
  unfold art2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art2_edges :
    art2.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art2.expected ⟨.negated, .established, .established, .negated⟩ = .established ∧
    art2.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art2.expected ⟨.established, .negated, .established, .negated⟩ = .established ∧
    art2.expected ⟨.established, .established, .negated, .negated⟩ = .established ∧
    art2.expected ⟨.undetermined, .established, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art3Paragraph1Facts where
  familyMembersHelpEachOther : FactStatus
  familyMembersCareForEachOther : FactStatus
  familyMembersLiveInHarmony : FactStatus
  familyMembersPerformFamilyObligations : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Paragraph1 :
    LegalModel (Art3Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 3 "1"
       "家庭成员之间应当互相帮助，互相关爱，和睦相处，履行家庭义务。"
     methods := [.literal]
     conclusion := "家庭成员互相帮助 ∧ 互相关爱 ∧ 和睦相处 ∧ 履行家庭义务 全部成立的，要求成立；任一项不成立的不成立。"
     scopeNote := "只核第3条第1款家庭成员四项行为要求：具体家庭关系及履行认定由外部事实或有权解释核定。"
     externalFacts := ["家庭成员是否互相帮助", "是否互相关爱", "是否和睦相处", "是否履行家庭义务"] },
   fun f =>
     ((f.familyMembersHelpEachOther.and
        f.familyMembersCareForEachOther).and
        f.familyMembersLiveInHarmony).and
        f.familyMembersPerformFamilyObligations⟩

theorem art3_paragraph1_iff (f : Art3Paragraph1Facts) :
    art3Paragraph1.expected f = .established ↔
      (f.familyMembersHelpEachOther = .established ∧
        f.familyMembersCareForEachOther = .established ∧
        f.familyMembersLiveInHarmony = .established ∧
        f.familyMembersPerformFamilyObligations = .established) := by
  unfold art3Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_paragraph1_negated_iff (f : Art3Paragraph1Facts) :
    art3Paragraph1.expected f = .negated ↔
      (f.familyMembersHelpEachOther = .negated ∨
        f.familyMembersCareForEachOther = .negated ∨
        f.familyMembersLiveInHarmony = .negated ∨
        f.familyMembersPerformFamilyObligations = .negated) := by
  unfold art3Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_paragraph1_edges :
    art3Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art3Paragraph1.expected ⟨.negated, .established, .established, .established⟩ = .negated ∧
    art3Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art3Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art3Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art3Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art3Paragraph2Facts where
  stateResponsibility : FactStatus
  societyResponsibility : FactStatus
  eachFamilyResponsibility : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Paragraph2 :
    LegalModel (Art3Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 3 "2"
       "反家庭暴力是国家、社会和每个家庭的共同责任。"
     methods := [.literal]
     conclusion := "国家责任 ∧ 社会责任 ∧ 每个家庭责任 全部成立的，第3条第2款共同责任成立；任一项不成立的不成立。"
     scopeNote := "只核第3条第2款国家、社会、每个家庭共同责任；不推定具体责任分工、比例或单独归责。"
     externalFacts := ["国家是否承担反家庭暴力责任", "社会是否承担反家庭暴力责任", "每个家庭是否承担反家庭暴力责任"] },
   fun f =>
     (f.stateResponsibility.and f.societyResponsibility).and f.eachFamilyResponsibility⟩

theorem art3_paragraph2_iff (f : Art3Paragraph2Facts) :
    art3Paragraph2.expected f = .established ↔
      (f.stateResponsibility = .established ∧
        f.societyResponsibility = .established ∧
        f.eachFamilyResponsibility = .established) := by
  unfold art3Paragraph2
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art3_paragraph2_negated_iff (f : Art3Paragraph2Facts) :
    art3Paragraph2.expected f = .negated ↔
      (f.stateResponsibility = .negated ∨
        f.societyResponsibility = .negated ∨
        f.eachFamilyResponsibility = .negated) := by
  unfold art3Paragraph2
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art3_paragraph2_edges :
    art3Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art3Paragraph2.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art3Paragraph2.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art3Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art3Paragraph2.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art3Paragraph3Facts where
  conductIsAnyFormOfDomesticViolence : FactStatus
  stateProhibitionApplies : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art3Paragraph3 :
    LegalModel (Art3Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 3 "3"
       "国家禁止任何形式的家庭暴力。"
     methods := [.literal]
     conclusion := "属于任何形式家庭暴力的，国家禁止适用；不属于任何形式家暴的视为未触发。"
     scopeNote := "只核第3条第3款禁止任何形式家暴：形式是否属于家暴及禁止适用由外部事实或有权解释核定。"
     externalFacts := ["行为是否属于任何形式的家庭暴力", "国家禁止是否适用"] },
   fun f =>
     f.conductIsAnyFormOfDomesticViolence.not.or f.stateProhibitionApplies⟩

theorem art3_paragraph3_iff (f : Art3Paragraph3Facts) :
    art3Paragraph3.expected f = .established ↔
      (f.conductIsAnyFormOfDomesticViolence = .negated ∨
        f.stateProhibitionApplies = .established) := by
  unfold art3Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art3_paragraph3_negated_iff (f : Art3Paragraph3Facts) :
    art3Paragraph3.expected f = .negated ↔
      (f.conductIsAnyFormOfDomesticViolence = .established ∧
        f.stateProhibitionApplies = .negated) := by
  unfold art3Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art3_paragraph3_edges :
    art3Paragraph3.expected ⟨.negated, .negated⟩ = .established ∧
    art3Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art3Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art3Paragraph3.expected ⟨.undetermined, .established⟩ = .established ∧
    art3Paragraph3.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art4Paragraph1Facts where
  isWomenAndChildrenWorkBodyOfCountyLevelOrAboveGovernment : FactStatus
  organizesAndCoordinates : FactStatus
  guidesAndSupervises : FactStatus
  urgesRelevantDepartmentsToDoDomesticViolenceWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Paragraph1 :
    LegalModel (Art4Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 4 "1"
       "县级以上人民政府负责妇女儿童工作的机构，负责组织、协调、指导、督促有关部门做好反家庭暴力工作。"
     methods := [.literal]
     conclusion := "县级以上政府妇儿工作机构，须组织协调 ∧ 指导督促有关部门做好反家暴工作；非该机构视为未触发。"
     scopeNote := "只核第4条第1款县级以上政府妇儿工作机构职责：机构身份及组织协调指导督促具体事实由外部事实或有权解释核定。"
     externalFacts := ["是否为县级以上人民政府负责妇女儿童工作的机构", "是否组织、协调", "是否指导、督促", "是否督促有关部门做好反家庭暴力工作"] },
   fun f =>
     f.isWomenAndChildrenWorkBodyOfCountyLevelOrAboveGovernment.not.or
       ((f.organizesAndCoordinates.and f.guidesAndSupervises).and
          f.urgesRelevantDepartmentsToDoDomesticViolenceWork)⟩

theorem art4_paragraph1_iff (f : Art4Paragraph1Facts) :
    art4Paragraph1.expected f = .established ↔
      (f.isWomenAndChildrenWorkBodyOfCountyLevelOrAboveGovernment = .negated ∨
        (f.organizesAndCoordinates = .established ∧
          f.guidesAndSupervises = .established ∧
          f.urgesRelevantDepartmentsToDoDomesticViolenceWork = .established)) := by
  unfold art4Paragraph1
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art4_paragraph1_negated_iff (f : Art4Paragraph1Facts) :
    art4Paragraph1.expected f = .negated ↔
      (f.isWomenAndChildrenWorkBodyOfCountyLevelOrAboveGovernment = .established ∧
        (f.organizesAndCoordinates = .negated ∨
          f.guidesAndSupervises = .negated ∨
          f.urgesRelevantDepartmentsToDoDomesticViolenceWork = .negated)) := by
  unfold art4Paragraph1
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art4_paragraph1_edges :
    art4Paragraph1.expected ⟨.negated, .negated, .negated, .negated⟩ = .established ∧
    art4Paragraph1.expected ⟨.established, .established, .established, .established⟩ = .established ∧
    art4Paragraph1.expected ⟨.established, .negated, .established, .established⟩ = .negated ∧
    art4Paragraph1.expected ⟨.established, .established, .negated, .established⟩ = .negated ∧
    art4Paragraph1.expected ⟨.established, .established, .established, .negated⟩ = .negated ∧
    art4Paragraph1.expected ⟨.undetermined, .established, .established, .established⟩ = .established ∧
    art4Paragraph1.expected ⟨.undetermined, .negated, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art4Paragraph2Facts where
  isListedActor : FactStatus
  actsAccordingToThisLawAndRelevantLaws : FactStatus
  doesDomesticViolenceWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Paragraph2 :
    LegalModel (Art4Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 4 "2"
       "县级以上人民政府有关部门、司法机关、人民团体、社会组织、居民委员会、村民委员会、企业事业单位，应当依照本法和有关法律规定，做好反家庭暴力工作。"
     methods := [.literal]
     conclusion := "列举主体，须依照本法和有关法律规定 ∧ 做好反家庭暴力工作；非列举主体视为未触发。"
     scopeNote := "只核第4条第2款列举主体依法做好反家暴工作：主体范围认定由外部事实或有权解释核定。"
     externalFacts := ["是否属于本条列举的有关部门、司法机关、人民团体、社会组织、居民委员会、村民委员会、企业事业单位", "是否依照本法和有关法律规定", "是否做好反家庭暴力工作"] },
   fun f =>
     f.isListedActor.not.or
       (f.actsAccordingToThisLawAndRelevantLaws.and f.doesDomesticViolenceWork)⟩

theorem art4_paragraph2_iff (f : Art4Paragraph2Facts) :
    art4Paragraph2.expected f = .established ↔
      (f.isListedActor = .negated ∨
        (f.actsAccordingToThisLawAndRelevantLaws = .established ∧
          f.doesDomesticViolenceWork = .established)) := by
  unfold art4Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_established_iff]

theorem art4_paragraph2_negated_iff (f : Art4Paragraph2Facts) :
    art4Paragraph2.expected f = .negated ↔
      (f.isListedActor = .established ∧
        (f.actsAccordingToThisLawAndRelevantLaws = .negated ∨
          f.doesDomesticViolenceWork = .negated)) := by
  unfold art4Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_negated_iff]

theorem art4_paragraph2_edges :
    art4Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art4Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art4Paragraph2.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art4Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art4Paragraph2.expected ⟨.undetermined, .established, .established⟩ = .established ∧
    art4Paragraph2.expected ⟨.undetermined, .negated, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art4Paragraph3Facts where
  isPeopleGovernmentAtAnyLevel : FactStatus
  givesNecessaryFundingGuaranteeForDomesticViolenceWork : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art4Paragraph3 :
    LegalModel (Art4Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 4 "3"
       "各级人民政府应当对反家庭暴力工作给予必要的经费保障。"
     methods := [.literal]
     conclusion := "各级人民政府，须对反家庭暴力工作给予必要经费保障；非政府视为未触发。"
     scopeNote := "只核第4条第3款各级政府必要经费保障：政府层级及“必要”认定由外部事实或有权解释核定。"
     externalFacts := ["是否为各级人民政府", "是否对反家庭暴力工作给予必要的经费保障"] },
   fun f =>
     f.isPeopleGovernmentAtAnyLevel.not.or
       f.givesNecessaryFundingGuaranteeForDomesticViolenceWork⟩

theorem art4_paragraph3_iff (f : Art4Paragraph3Facts) :
    art4Paragraph3.expected f = .established ↔
      (f.isPeopleGovernmentAtAnyLevel = .negated ∨
        f.givesNecessaryFundingGuaranteeForDomesticViolenceWork = .established) := by
  unfold art4Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art4_paragraph3_negated_iff (f : Art4Paragraph3Facts) :
    art4Paragraph3.expected f = .negated ↔
      (f.isPeopleGovernmentAtAnyLevel = .established ∧
        f.givesNecessaryFundingGuaranteeForDomesticViolenceWork = .negated) := by
  unfold art4Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art4_paragraph3_edges :
    art4Paragraph3.expected ⟨.negated, .negated⟩ = .established ∧
    art4Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art4Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art4Paragraph3.expected ⟨.undetermined, .established⟩ = .established ∧
    art4Paragraph3.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art5Paragraph1Facts where
  preventionIsPrimary : FactStatus
  combinesEducationCorrectionAndPunishment : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Paragraph1 :
    LegalModel (Art5Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 5 "1"
       "反家庭暴力工作遵循预防为主，教育、矫治与惩处相结合原则。"
     methods := [.literal]
     conclusion := "预防为主 ∧ 教育、矫治与惩处相结合 全部成立的，原则要求成立；任一项不成立的不成立。"
     scopeNote := "只核第5条第1款原则：预防为主及教育矫治惩处相结合具体适用由外部事实或有权解释核定。"
     externalFacts := ["反家庭暴力工作是否遵循预防为主", "是否坚持教育、矫治与惩处相结合"] },
   fun f =>
     f.preventionIsPrimary.and f.combinesEducationCorrectionAndPunishment⟩

theorem art5_paragraph1_iff (f : Art5Paragraph1Facts) :
    art5Paragraph1.expected f = .established ↔
      (f.preventionIsPrimary = .established ∧
        f.combinesEducationCorrectionAndPunishment = .established) := by
  unfold art5Paragraph1
  simp only [FactStatus.and_eq_established_iff]

theorem art5_paragraph1_negated_iff (f : Art5Paragraph1Facts) :
    art5Paragraph1.expected f = .negated ↔
      (f.preventionIsPrimary = .negated ∨
        f.combinesEducationCorrectionAndPunishment = .negated) := by
  unfold art5Paragraph1
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_paragraph1_edges :
    art5Paragraph1.expected ⟨.established, .established⟩ = .established ∧
    art5Paragraph1.expected ⟨.negated, .established⟩ = .negated ∧
    art5Paragraph1.expected ⟨.established, .negated⟩ = .negated ∧
    art5Paragraph1.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art5Paragraph2Facts where
  respectsVictimTrueWishes : FactStatus
  protectsPartyPrivacy : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Paragraph2 :
    LegalModel (Art5Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 5 "2"
       "反家庭暴力工作应当尊重受害人真实意愿，保护当事人隐私。"
     methods := [.literal]
     conclusion := "尊重受害人真实意愿 ∧ 保护当事人隐私 全部成立的，要求成立；任一项不成立的不成立。"
     scopeNote := "只核第5条第2款尊重意愿与保护隐私：真实意愿及隐私范围由外部事实或有权解释核定。"
     externalFacts := ["是否尊重受害人真实意愿", "是否保护当事人隐私"] },
   fun f =>
     f.respectsVictimTrueWishes.and f.protectsPartyPrivacy⟩

theorem art5_paragraph2_iff (f : Art5Paragraph2Facts) :
    art5Paragraph2.expected f = .established ↔
      (f.respectsVictimTrueWishes = .established ∧
        f.protectsPartyPrivacy = .established) := by
  unfold art5Paragraph2
  simp only [FactStatus.and_eq_established_iff]

theorem art5_paragraph2_negated_iff (f : Art5Paragraph2Facts) :
    art5Paragraph2.expected f = .negated ↔
      (f.respectsVictimTrueWishes = .negated ∨
        f.protectsPartyPrivacy = .negated) := by
  unfold art5Paragraph2
  simp only [FactStatus.and_eq_negated_iff]

theorem art5_paragraph2_edges :
    art5Paragraph2.expected ⟨.established, .established⟩ = .established ∧
    art5Paragraph2.expected ⟨.negated, .established⟩ = .negated ∧
    art5Paragraph2.expected ⟨.established, .negated⟩ = .negated ∧
    art5Paragraph2.expected ⟨.undetermined, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art5Paragraph3Facts where
  belongsToSpecialProtectionGroup : FactStatus
  hasSufferedDomesticViolence : FactStatus
  givenSpecialProtection : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art5Paragraph3 :
    LegalModel (Art5Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 5 "3"
       "未成年人、老年人、残疾人、孕期和哺乳期的妇女、重病患者遭受家庭暴力的，应当给予特殊保护。"
     methods := [.literal]
     conclusion := "属于未成年人、老年人、残疾人、孕期哺乳期妇女、重病患者且遭受家暴的，给予特殊保护；不属于视为未触发。"
     scopeNote := "只核第5条第3款特定群体特殊保护：群体身份、遭受家暴及特殊保护内容由外部事实或有权解释核定。"
     externalFacts := ["是否属于未成年人、老年人、残疾人、孕期和哺乳期妇女、重病患者", "是否遭受家庭暴力", "是否给予特殊保护"] },
   fun f =>
     (f.belongsToSpecialProtectionGroup.and
        f.hasSufferedDomesticViolence).not.or f.givenSpecialProtection⟩

theorem art5_paragraph3_iff (f : Art5Paragraph3Facts) :
    art5Paragraph3.expected f = .established ↔
      (f.belongsToSpecialProtectionGroup = .negated ∨
        f.hasSufferedDomesticViolence = .negated ∨
        f.givenSpecialProtection = .established) := by
  unfold art5Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art5_paragraph3_negated_iff (f : Art5Paragraph3Facts) :
    art5Paragraph3.expected f = .negated ↔
      (f.belongsToSpecialProtectionGroup = .established ∧
        f.hasSufferedDomesticViolence = .established ∧
        f.givenSpecialProtection = .negated) := by
  unfold art5Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art5_paragraph3_edges :
    art5Paragraph3.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art5Paragraph3.expected ⟨.established, .established, .established⟩ = .established ∧
    art5Paragraph3.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art5Paragraph3.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art5Paragraph3.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art5Paragraph3.expected ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    art5Paragraph3.expected ⟨.established, .undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art6Paragraph1Facts where
  carriesOutFamilyVirtuePublicityEducation : FactStatus
  popularizesAntiDomesticViolenceKnowledge : FactStatus
  enhancesCitizensAntiDomesticViolenceAwareness : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph1 :
    LegalModel (Art6Paragraph1Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 6 "1"
       "国家开展家庭美德宣传教育，普及反家庭暴力知识，增强公民反家庭暴力意识。"
     methods := [.literal]
     conclusion := "开展家庭美德宣传教育 ∧ 普及反家庭暴力知识 ∧ 增强公民反家庭暴力意识 全部成立的，要求成立。"
     scopeNote := "只核第6条第1款国家宣传教育职责：宣传教育活动及意识增强效果由外部事实或有权解释核定。"
     externalFacts := ["是否开展家庭美德宣传教育", "是否普及反家庭暴力知识", "是否增强公民反家庭暴力意识"] },
   fun f =>
     (f.carriesOutFamilyVirtuePublicityEducation.and
        f.popularizesAntiDomesticViolenceKnowledge).and
        f.enhancesCitizensAntiDomesticViolenceAwareness⟩

theorem art6_paragraph1_iff (f : Art6Paragraph1Facts) :
    art6Paragraph1.expected f = .established ↔
      (f.carriesOutFamilyVirtuePublicityEducation = .established ∧
        f.popularizesAntiDomesticViolenceKnowledge = .established ∧
        f.enhancesCitizensAntiDomesticViolenceAwareness = .established) := by
  unfold art6Paragraph1
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art6_paragraph1_negated_iff (f : Art6Paragraph1Facts) :
    art6Paragraph1.expected f = .negated ↔
      (f.carriesOutFamilyVirtuePublicityEducation = .negated ∨
        f.popularizesAntiDomesticViolenceKnowledge = .negated ∨
        f.enhancesCitizensAntiDomesticViolenceAwareness = .negated) := by
  unfold art6Paragraph1
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art6_paragraph1_edges :
    art6Paragraph1.expected ⟨.established, .established, .established⟩ = .established ∧
    art6Paragraph1.expected ⟨.negated, .established, .established⟩ = .negated ∧
    art6Paragraph1.expected ⟨.established, .negated, .established⟩ = .negated ∧
    art6Paragraph1.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art6Paragraph1.expected ⟨.undetermined, .established, .established⟩ = .undetermined := by
  decide

@[legal_model] structure Art6Paragraph2Facts where
  isListedOrganization : FactStatus
  actsWithinOwnWorkScope : FactStatus
  organizesPublicityEducation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph2 :
    LegalModel (Art6Paragraph2Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 6 "2"
       "工会、共产主义青年团、妇女联合会、残疾人联合会应当在各自工作范围内，组织开展家庭美德和反家庭暴力宣传教育。"
     methods := [.literal]
     conclusion := "工会、共青团、妇联、残联，在各自工作范围内，须组织开展家庭美德和反家暴宣传教育；非列举组织视为未触发。"
     scopeNote := "只核第6条第2款群团组织宣传教育：组织身份及各自工作范围由外部事实或有权解释核定。"
     externalFacts := ["是否属于工会、共产主义青年团、妇女联合会、残疾人联合会", "是否在各自工作范围内", "是否组织开展家庭美德和反家庭暴力宣传教育"] },
   fun f =>
     (f.isListedOrganization.and f.actsWithinOwnWorkScope).not.or
       f.organizesPublicityEducation⟩

theorem art6_paragraph2_iff (f : Art6Paragraph2Facts) :
    art6Paragraph2.expected f = .established ↔
      (f.isListedOrganization = .negated ∨ f.actsWithinOwnWorkScope = .negated ∨
        f.organizesPublicityEducation = .established) := by
  unfold art6Paragraph2
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff,
    FactStatus.and_eq_negated_iff]
  grind

theorem art6_paragraph2_negated_iff (f : Art6Paragraph2Facts) :
    art6Paragraph2.expected f = .negated ↔
      (f.isListedOrganization = .established ∧ f.actsWithinOwnWorkScope = .established ∧
        f.organizesPublicityEducation = .negated) := by
  unfold art6Paragraph2
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff,
    FactStatus.and_eq_established_iff]
  grind

theorem art6_paragraph2_edges :
    art6Paragraph2.expected ⟨.negated, .negated, .negated⟩ = .established ∧
    art6Paragraph2.expected ⟨.established, .established, .established⟩ = .established ∧
    art6Paragraph2.expected ⟨.established, .established, .negated⟩ = .negated ∧
    art6Paragraph2.expected ⟨.negated, .established, .negated⟩ = .established ∧
    art6Paragraph2.expected ⟨.established, .negated, .negated⟩ = .established ∧
    art6Paragraph2.expected ⟨.undetermined, .established, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art6Paragraph3Facts where
  isBroadcastTelevisionNewspaperInternetOrSimilarMedia : FactStatus
  carriesOutFamilyVirtueAndAntiDomesticViolencePublicity : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph3 :
    LegalModel (Art6Paragraph3Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 6 "3"
       "广播、电视、报刊、网络等应当开展家庭美德和反家庭暴力宣传。"
     methods := [.literal]
     conclusion := "广播电视报刊网络等媒体，须开展家庭美德和反家庭暴力宣传；非媒体视为未触发。"
     scopeNote := "只核第6条第3款媒体宣传：媒体范围由外部事实或有权解释核定；“等”不封闭。"
     externalFacts := ["是否属于广播、电视、报刊、网络等媒体", "是否开展家庭美德和反家庭暴力宣传"] },
   fun f =>
     f.isBroadcastTelevisionNewspaperInternetOrSimilarMedia.not.or
       f.carriesOutFamilyVirtueAndAntiDomesticViolencePublicity⟩

theorem art6_paragraph3_iff (f : Art6Paragraph3Facts) :
    art6Paragraph3.expected f = .established ↔
      (f.isBroadcastTelevisionNewspaperInternetOrSimilarMedia = .negated ∨
        f.carriesOutFamilyVirtueAndAntiDomesticViolencePublicity = .established) := by
  unfold art6Paragraph3
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art6_paragraph3_negated_iff (f : Art6Paragraph3Facts) :
    art6Paragraph3.expected f = .negated ↔
      (f.isBroadcastTelevisionNewspaperInternetOrSimilarMedia = .established ∧
        f.carriesOutFamilyVirtueAndAntiDomesticViolencePublicity = .negated) := by
  unfold art6Paragraph3
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art6_paragraph3_edges :
    art6Paragraph3.expected ⟨.negated, .negated⟩ = .established ∧
    art6Paragraph3.expected ⟨.established, .established⟩ = .established ∧
    art6Paragraph3.expected ⟨.established, .negated⟩ = .negated ∧
    art6Paragraph3.expected ⟨.undetermined, .established⟩ = .established ∧
    art6Paragraph3.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

@[legal_model] structure Art6Paragraph4Facts where
  isSchoolOrKindergarten : FactStatus
  carriesOutFamilyVirtueAndAntiDomesticViolenceEducation : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art6Paragraph4 :
    LegalModel (Art6Paragraph4Facts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_06_023", "2016-03-01"⟩ 6 "4"
       "学校、幼儿园应当开展家庭美德和反家庭暴力教育。"
     methods := [.literal]
     conclusion := "学校、幼儿园，须开展家庭美德和反家庭暴力教育；非学校幼儿园视为未触发。"
     scopeNote := "只核第6条第4款学校幼儿园教育：学校幼儿园范围及教育内容由外部事实或有权解释核定。"
     externalFacts := ["是否为学校、幼儿园", "是否开展家庭美德和反家庭暴力教育"] },
   fun f =>
     f.isSchoolOrKindergarten.not.or
       f.carriesOutFamilyVirtueAndAntiDomesticViolenceEducation⟩

theorem art6_paragraph4_iff (f : Art6Paragraph4Facts) :
    art6Paragraph4.expected f = .established ↔
      (f.isSchoolOrKindergarten = .negated ∨
        f.carriesOutFamilyVirtueAndAntiDomesticViolenceEducation = .established) := by
  unfold art6Paragraph4
  simp only [FactStatus.or_eq_established_iff, FactStatus.not_eq_established_iff]

theorem art6_paragraph4_negated_iff (f : Art6Paragraph4Facts) :
    art6Paragraph4.expected f = .negated ↔
      (f.isSchoolOrKindergarten = .established ∧
        f.carriesOutFamilyVirtueAndAntiDomesticViolenceEducation = .negated) := by
  unfold art6Paragraph4
  simp only [FactStatus.or_eq_negated_iff, FactStatus.not_eq_negated_iff]

theorem art6_paragraph4_edges :
    art6Paragraph4.expected ⟨.negated, .negated⟩ = .established ∧
    art6Paragraph4.expected ⟨.established, .established⟩ = .established ∧
    art6Paragraph4.expected ⟨.established, .negated⟩ = .negated ∧
    art6Paragraph4.expected ⟨.undetermined, .established⟩ = .established ∧
    art6Paragraph4.expected ⟨.undetermined, .negated⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art1.reading.source.provision.article.base, art1.reading.source.provision.paragraph),
     (art2.reading.source.provision.article.base, art2.reading.source.provision.paragraph),
     (art3Paragraph1.reading.source.provision.article.base, art3Paragraph1.reading.source.provision.paragraph),
     (art3Paragraph2.reading.source.provision.article.base, art3Paragraph2.reading.source.provision.paragraph),
     (art3Paragraph3.reading.source.provision.article.base, art3Paragraph3.reading.source.provision.paragraph),
     (art4Paragraph1.reading.source.provision.article.base, art4Paragraph1.reading.source.provision.paragraph),
     (art4Paragraph2.reading.source.provision.article.base, art4Paragraph2.reading.source.provision.paragraph),
     (art4Paragraph3.reading.source.provision.article.base, art4Paragraph3.reading.source.provision.paragraph),
     (art5Paragraph1.reading.source.provision.article.base, art5Paragraph1.reading.source.provision.paragraph),
     (art5Paragraph2.reading.source.provision.article.base, art5Paragraph2.reading.source.provision.paragraph),
     (art5Paragraph3.reading.source.provision.article.base, art5Paragraph3.reading.source.provision.paragraph),
     (art6Paragraph1.reading.source.provision.article.base, art6Paragraph1.reading.source.provision.paragraph),
     (art6Paragraph2.reading.source.provision.article.base, art6Paragraph2.reading.source.provision.paragraph),
     (art6Paragraph3.reading.source.provision.article.base, art6Paragraph3.reading.source.provision.paragraph),
     (art6Paragraph4.reading.source.provision.article.base, art6Paragraph4.reading.source.provision.paragraph)] =
      [(1, "1"), (2, "1"), (3, "1"), (3, "2"), (3, "3"), (4, "1"), (4, "2"), (4, "3"),
       (5, "1"), (5, "2"), (5, "3"), (6, "1"), (6, "2"), (6, "3"), (6, "4")] := rfl

end CnLaw.Semantics.Social.DomesticViolence.GeneralProvisions
