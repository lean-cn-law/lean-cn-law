import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外交特权与豁免条例》第二十八条：用语含义

现行《中华人民共和国外交特权与豁免条例》（`cn_02_011`，1986-09-05 通过并施行）第二十八条：

本条例中下列用语的含义是：

（一）“使馆馆长”是指派遣国委派担任此项职位的大使、公使、代办以及其他同等级别的人；

（二）“使馆人员”是指使馆馆长和使馆工作人员；

（三）“使馆工作人员”是指使馆外交人员、行政技术人员和服务人员；

（四）“使馆外交人员”是指具有外交官衔的使馆工作人员；

（五）“外交代表”是指使馆馆长或者使馆外交人员；

（六）“使馆行政技术人员”是指从事行政和技术工作的使馆工作人员；

（七）“使馆服务人员”是指从事服务工作的使馆工作人员；

（八）“私人服务员”是指使馆人员私人雇用的人员；

（九）“使馆馆舍”是指使馆使用和使馆馆长官邸的建筑物及其附属的土地。

本模块核验第28条九项用语含义：九项用语含义均符合本条定义的，第28条要求成立。
上述概念的具体认定，均由外部事实或有权解释核定。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Definitions

open CnLaw CnLaw.Organization

@[legal_model] structure DefinitionsFacts where
  /-- 第(一)项：“使馆馆长”。 -/
  headOfMissionMeansAmbassadorMinisterChargedAffairesOrEquivalent : FactStatus
  /-- 第(二)项：“使馆人员”。 -/
  embassyPersonnelMeansHeadOfMissionAndStaff : FactStatus
  /-- 第(三)项：“使馆工作人员”。 -/
  embassyStaffMeansDiplomaticAdministrativeTechnicalAndServiceStaff : FactStatus
  /-- 第(四)项：“使馆外交人员”。 -/
  embassyDiplomaticPersonnelMeansStaffWithDiplomaticRank : FactStatus
  /-- 第(五)项：“外交代表”。 -/
  diplomaticAgentMeansHeadOfMissionOrDiplomaticPersonnel : FactStatus
  /-- 第(六)项：“使馆行政技术人员”。 -/
  administrativeTechnicalPersonnelMeansStaffInAdminTechnicalWork : FactStatus
  /-- 第(七)项：“使馆服务人员”。 -/
  servicePersonnelMeansStaffInServiceWork : FactStatus
  /-- 第(八)项：“私人服务员”。 -/
  privateServantMeansPersonPrivatelyEmployedByEmbassyPersonnel : FactStatus
  /-- 第(九)项：“使馆馆舍”。 -/
  embassyPremisesMeansBuildingsAndAppurtenantLand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28Definitions :
    LegalModel (DefinitionsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_011", "1986-09-05"⟩ 28 "1"
       "本条例中下列用语的含义是：\n（一）“使馆馆长”是指派遣国委派担任此项职位的大使、公使、代办以及其他同等级别的人；\n（二）“使馆人员”是指使馆馆长和使馆工作人员；\n（三）“使馆工作人员”是指使馆外交人员、行政技术人员和服务人员；\n（四）“使馆外交人员”是指具有外交官衔的使馆工作人员；\n（五）“外交代表”是指使馆馆长或者使馆外交人员；\n（六）“使馆行政技术人员”是指从事行政和技术工作的使馆工作人员；\n（七）“使馆服务人员”是指从事服务工作的使馆工作人员；\n（八）“私人服务员”是指使馆人员私人雇用的人员；\n（九）“使馆馆舍”是指使馆使用和使馆馆长官邸的建筑物及其附属的土地。"
     methods := [.literal]
     conclusion := "第28条九项用语含义均符合本条定义的，第28条要求成立；任一项不符合的不成立。"
     scopeNote := "只核第28条九项用语含义：各项身份、人员范围及馆舍构成的认定由外部事实或有权解释核定。"
     externalFacts := ["第28条九项用语是否符合本条各项定义。"] },
   fun f =>
     ((((((((f.headOfMissionMeansAmbassadorMinisterChargedAffairesOrEquivalent.and
        f.embassyPersonnelMeansHeadOfMissionAndStaff).and
        f.embassyStaffMeansDiplomaticAdministrativeTechnicalAndServiceStaff).and
        f.embassyDiplomaticPersonnelMeansStaffWithDiplomaticRank).and
        f.diplomaticAgentMeansHeadOfMissionOrDiplomaticPersonnel).and
        f.administrativeTechnicalPersonnelMeansStaffInAdminTechnicalWork).and
        f.servicePersonnelMeansStaffInServiceWork).and
        f.privateServantMeansPersonPrivatelyEmployedByEmbassyPersonnel).and
        f.embassyPremisesMeansBuildingsAndAppurtenantLand)⟩

theorem art28_definitions_iff (f : DefinitionsFacts) :
    art28Definitions.expected f = .established ↔
      (f.headOfMissionMeansAmbassadorMinisterChargedAffairesOrEquivalent = .established ∧
        f.embassyPersonnelMeansHeadOfMissionAndStaff = .established ∧
        f.embassyStaffMeansDiplomaticAdministrativeTechnicalAndServiceStaff = .established ∧
        f.embassyDiplomaticPersonnelMeansStaffWithDiplomaticRank = .established ∧
        f.diplomaticAgentMeansHeadOfMissionOrDiplomaticPersonnel = .established ∧
        f.administrativeTechnicalPersonnelMeansStaffInAdminTechnicalWork = .established ∧
        f.servicePersonnelMeansStaffInServiceWork = .established ∧
        f.privateServantMeansPersonPrivatelyEmployedByEmbassyPersonnel = .established ∧
        f.embassyPremisesMeansBuildingsAndAppurtenantLand = .established) := by
  unfold art28Definitions
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art28_definitions_negated_iff (f : DefinitionsFacts) :
    art28Definitions.expected f = .negated ↔
      (f.headOfMissionMeansAmbassadorMinisterChargedAffairesOrEquivalent = .negated ∨
        f.embassyPersonnelMeansHeadOfMissionAndStaff = .negated ∨
        f.embassyStaffMeansDiplomaticAdministrativeTechnicalAndServiceStaff = .negated ∨
        f.embassyDiplomaticPersonnelMeansStaffWithDiplomaticRank = .negated ∨
        f.diplomaticAgentMeansHeadOfMissionOrDiplomaticPersonnel = .negated ∨
        f.administrativeTechnicalPersonnelMeansStaffInAdminTechnicalWork = .negated ∨
        f.servicePersonnelMeansStaffInServiceWork = .negated ∨
        f.privateServantMeansPersonPrivatelyEmployedByEmbassyPersonnel = .negated ∨
        f.embassyPremisesMeansBuildingsAndAppurtenantLand = .negated) := by
  unfold art28Definitions
  simp only [FactStatus.and_eq_negated_iff]
  grind

theorem art28_definitions_edges :
    art28Definitions.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established, .established⟩ = .established ∧
    art28Definitions.expected ⟨.negated, .established, .established, .established, .established, .established, .established, .established, .established⟩ = .negated ∧
    art28Definitions.expected ⟨.established, .established, .established, .established, .established, .established, .established, .established, .negated⟩ = .negated ∧
    art28Definitions.expected ⟨.undetermined, .established, .established, .established, .established, .established, .established, .established, .established⟩ = .undetermined := by
  decide

-- 逐模型核对主法源条号、款号，防止条文错位。
example :
    [(art28Definitions.reading.source.provision.article.base,
        art28Definitions.reading.source.provision.paragraph)].map
        (fun p => (p.1, p.2)) =
      [(28, "1")] := rfl

end CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Definitions
