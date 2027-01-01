import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领事特权与豁免条例》第二十八条：用语含义

现行《中华人民共和国领事特权与豁免条例》（`cn_02_019`，1990-10-30 通过并施行）第二十八条：

本条例中下列用语的含义是：

（一）“领馆”是指总领事馆、领事馆、副领事馆或者领事代理处；

（二）“领区”是指为领馆执行领事职务而设定的区域；

（三）“领馆馆长”是指派遣国委派领导领馆的总领事、领事、副领事或者领事代理人；

（四）“领事官员”是指总领事、副总领事、领事、副领事、领事随员或者领事代理人；

（五）“领馆行政技术人员”是指从事领馆行政或者技术工作的人员；

（六）“领馆服务人员”是指从事领馆服务工作的人员；

（七）“领馆成员”是指领事官员、领馆行政技术人员和领馆服务人员；

（八）“私人服务人员”是指领馆成员私人雇用的服务人员；

（九）“领馆馆舍”是指专供领馆使用的建筑物或者部分建筑物及其附属的土地。

本模块核验第28条九项用语含义：九项用语含义均符合本条定义的，第28条要求成立。
上述概念的具体认定，均由外部事实或有权解释核定。

本模块不认定立法缺陷。
-/

namespace CnLaw.Semantics.Constitutional.ConsularPrivileges.Definitions

open CnLaw CnLaw.Organization

@[legal_model] structure DefinitionsFacts where
  /-- 第(一)项：“领馆”。 -/
  consularPostMeansConsulateGeneralConsulateViceConsulateOrConsularAgency : FactStatus
  /-- 第(二)项：“领区”。 -/
  consularDistrictMeansAreaSetForPerformanceOfConsularFunctions : FactStatus
  /-- 第(三)项：“领馆馆长”。 -/
  headOfPostMeansConsulGeneralConsulViceConsulOrConsularAgent : FactStatus
  /-- 第(四)项：“领事官员”。 -/
  consularOfficerMeansConsulGeneralViceConsulGeneralConsulViceConsulAttacheOrAgent : FactStatus
  /-- 第(五)项：“领馆行政技术人员”。 -/
  adminTechnicalStaffMeansPersonnelInAdminOrTechnicalWork : FactStatus
  /-- 第(六)项：“领馆服务人员”。 -/
  serviceStaffMeansPersonnelInServiceWork : FactStatus
  /-- 第(七)项：“领馆成员”。 -/
  consularMembersMeansOfficersAdminTechnicalAndServiceStaff : FactStatus
  /-- 第(八)项：“私人服务人员”。 -/
  privateServiceStaffMeansServicePersonnelPrivatelyEmployedByConsularMembers : FactStatus
  /-- 第(九)项：“领馆馆舍”。 -/
  consularPremisesMeansBuildingsOrPartsUsedExclusivelyAndAppurtenantLand : FactStatus
  deriving DecidableEq, Repr

@[legal_model] def art28Definitions :
    LegalModel (DefinitionsFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_02_019", "1990-10-30"⟩ 28 "1"
       "本条例中下列用语的含义是：\n（一）“领馆”是指总领事馆、领事馆、副领事馆或者领事代理处；\n（二）“领区”是指为领馆执行领事职务而设定的区域；\n（三）“领馆馆长”是指派遣国委派领导领馆的总领事、领事、副领事或者领事代理人；\n（四）“领事官员”是指总领事、副总领事、领事、副领事、领事随员或者领事代理人；\n（五）“领馆行政技术人员”是指从事领馆行政或者技术工作的人员；\n（六）“领馆服务人员”是指从事领馆服务工作的人员；\n（七）“领馆成员”是指领事官员、领馆行政技术人员和领馆服务人员；\n（八）“私人服务人员”是指领馆成员私人雇用的服务人员；\n（九）“领馆馆舍”是指专供领馆使用的建筑物或者部分建筑物及其附属的土地。"
     methods := [.literal]
     conclusion := "第28条九项用语含义均符合本条定义的，第28条要求成立；任一项不符合的不成立。"
     scopeNote := "只核第28条九项用语含义：领馆类别、领区、人员范围及馆舍构成的认定由外部事实或有权解释核定。"
     externalFacts := ["第28条九项用语是否符合本条各项定义。"] },
   fun f =>
     ((((((((f.consularPostMeansConsulateGeneralConsulateViceConsulateOrConsularAgency.and
        f.consularDistrictMeansAreaSetForPerformanceOfConsularFunctions).and
        f.headOfPostMeansConsulGeneralConsulViceConsulOrConsularAgent).and
        f.consularOfficerMeansConsulGeneralViceConsulGeneralConsulViceConsulAttacheOrAgent).and
        f.adminTechnicalStaffMeansPersonnelInAdminOrTechnicalWork).and
        f.serviceStaffMeansPersonnelInServiceWork).and
        f.consularMembersMeansOfficersAdminTechnicalAndServiceStaff).and
        f.privateServiceStaffMeansServicePersonnelPrivatelyEmployedByConsularMembers).and
        f.consularPremisesMeansBuildingsOrPartsUsedExclusivelyAndAppurtenantLand)⟩

theorem art28_definitions_iff (f : DefinitionsFacts) :
    art28Definitions.expected f = .established ↔
      (f.consularPostMeansConsulateGeneralConsulateViceConsulateOrConsularAgency = .established ∧
        f.consularDistrictMeansAreaSetForPerformanceOfConsularFunctions = .established ∧
        f.headOfPostMeansConsulGeneralConsulViceConsulOrConsularAgent = .established ∧
        f.consularOfficerMeansConsulGeneralViceConsulGeneralConsulViceConsulAttacheOrAgent = .established ∧
        f.adminTechnicalStaffMeansPersonnelInAdminOrTechnicalWork = .established ∧
        f.serviceStaffMeansPersonnelInServiceWork = .established ∧
        f.consularMembersMeansOfficersAdminTechnicalAndServiceStaff = .established ∧
        f.privateServiceStaffMeansServicePersonnelPrivatelyEmployedByConsularMembers = .established ∧
        f.consularPremisesMeansBuildingsOrPartsUsedExclusivelyAndAppurtenantLand = .established) := by
  unfold art28Definitions
  simp only [FactStatus.and_eq_established_iff]
  grind

theorem art28_definitions_negated_iff (f : DefinitionsFacts) :
    art28Definitions.expected f = .negated ↔
      (f.consularPostMeansConsulateGeneralConsulateViceConsulateOrConsularAgency = .negated ∨
        f.consularDistrictMeansAreaSetForPerformanceOfConsularFunctions = .negated ∨
        f.headOfPostMeansConsulGeneralConsulViceConsulOrConsularAgent = .negated ∨
        f.consularOfficerMeansConsulGeneralViceConsulGeneralConsulViceConsulAttacheOrAgent = .negated ∨
        f.adminTechnicalStaffMeansPersonnelInAdminOrTechnicalWork = .negated ∨
        f.serviceStaffMeansPersonnelInServiceWork = .negated ∨
        f.consularMembersMeansOfficersAdminTechnicalAndServiceStaff = .negated ∨
        f.privateServiceStaffMeansServicePersonnelPrivatelyEmployedByConsularMembers = .negated ∨
        f.consularPremisesMeansBuildingsOrPartsUsedExclusivelyAndAppurtenantLand = .negated) := by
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

end CnLaw.Semantics.Constitutional.ConsularPrivileges.Definitions
