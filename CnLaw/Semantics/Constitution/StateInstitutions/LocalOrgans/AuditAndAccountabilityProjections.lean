import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.GovernmentAccountability

/-!
# 地方审计机关负责对象与地方人民政府统一领导地位的逐条核验投影（宪法第109条、第110条第2款）

针对《中华人民共和国宪法》（2018年3月11日修正）第109条后段地方审计机关对本级人民政府和上一级审计机关负责义务、
第110条第2款前段全国地方各级人民政府在国务院统一领导下的国家行政机关性质记录，在不改动被百余下游模块导入的基础定义模块的前提下，
以独立核验枚举及双射对齐性质完成整条核验闭环。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AuditAndAccountabilityProjections

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans
open CnLaw.Semantics.Constitution.LocalOrgans.GovernmentAccountability
open CnLaw.Semantics.Shared.ActionVocabulary (Action)

/-! ## 第109条后段：地方各级审计机关对本级人民政府和上一级审计机关负责 -/

@[legal_model, legal_non_action] inductive VerifiedAuditAccountabilityClause where
  | toSameLevelGovernment | toUpperAuditOrgan
  deriving DecidableEq, Repr

@[legal_auxiliary "核验枚举与第109条既有负责目标模型的一一对应映射。"]
def toAuditTargetPair : VerifiedAuditAccountabilityClause → Action × AuditAccountabilityTarget
  | .toSameLevelGovernment => (.beResponsible, .governmentAtSameLevel)
  | .toUpperAuditOrgan => (.beResponsible, .upperAuditOrgan)

@[legal_model] def verifiedLocalAuditAccountability :
    LegalModel (List VerifiedAuditAccountabilityClause) :=
  ⟨{ source := constitutionFamily.source .amended2018 109 "1"
       "对本级人民政府和上一级审计机关负责。"
     methods := [.literal]
     conclusion := "地方各级审计机关同时对本级人民政府和上一级审计机关负责。"
     scopeNote := "两类负责关系须分别核实，不自动推出具体审计指令。" },
   [.toSameLevelGovernment, .toUpperAuditOrgan]⟩

@[legal_model] def verifiedLocalAuditAccountabilityMapping :
    LegalModel.EnumerationMapping verifiedLocalAuditAccountability :=
  { entries := [("对本级人民政府和上一级审计机关负责",
      [.toSameLevelGovernment, .toUpperAuditOrgan])] }

@[legal_model, legal_organization_use] def verifiedLocalAuditAccountabilityRefs :
    OrganizationReferences verifiedLocalAuditAccountabilityMapping :=
  ⟨fun
    | .toSameLevelGovernment => some (.organizationType localGovernmentType)
    | .toUpperAuditOrgan => some (.organizationType localAuditType)⟩

@[norm_projection] def verifiedLocalAuditAccountabilityProjection :
    LegalModel.EnumerationProjection verifiedLocalAuditAccountability :=
  { relation := .duty
    actor := "地方各级审计机关"
    prerequisites := []
    decode := verifiedLocalAuditAccountabilityMapping.decode }

example :
    (verifiedLocalAuditAccountabilityProjection.decode "对本级人民政府和上一级审计机关负责").map
        (List.map toAuditTargetPair) =
      some localAuditAccountability.expected := by decide

/-! ## 第110条第2款前段：全国地方各级人民政府均为国务院统一领导下的国家行政机关 -/

@[legal_model, legal_non_action] inductive VerifiedGovernmentStatusClause where
  | centrallyLedByStateCouncil | stateAdministrativeOrgan
  deriving DecidableEq, Repr

@[legal_auxiliary "核验枚举与第110条第2款既有行政地位模型的一一对应映射。"]
def toAdministrativeStatus : VerifiedGovernmentStatusClause → AdministrativeStatus
  | .centrallyLedByStateCouncil => .centrallyLed
  | .stateAdministrativeOrgan => .stateAdministration

@[legal_model] def verifiedGovernmentAdministrativeStatus :
    LegalModel (List VerifiedGovernmentStatusClause) :=
  ⟨{ source := constitutionFamily.source .amended2018 110 "2"
       "全国地方各级人民政府都是国务院统一领导下的国家行政机关"
     methods := [.literal]
     conclusion := "全国地方各级人民政府均为国务院统一领导下的国家行政机关。"
     scopeNote := "行政机关性质与统一领导关系不推定某一具体指令已合法生效。" },
   [.centrallyLedByStateCouncil, .stateAdministrativeOrgan]⟩

@[legal_model] def verifiedGovernmentAdministrativeStatusMapping :
    LegalModel.EnumerationMapping verifiedGovernmentAdministrativeStatus :=
  { entries := [("都是国务院统一领导下的国家行政机关",
      [.centrallyLedByStateCouncil, .stateAdministrativeOrgan])] }

@[norm_projection] def verifiedGovernmentAdministrativeStatusProjection :
    LegalModel.EnumerationProjection verifiedGovernmentAdministrativeStatus :=
  { relation := .composition
    actor := "全国地方各级人民政府"
    prerequisites := []
    decode := verifiedGovernmentAdministrativeStatusMapping.decode }

example :
    (verifiedGovernmentAdministrativeStatusProjection.decode "都是国务院统一领导下的国家行政机关").map
        (List.map toAdministrativeStatus) =
      some governmentAdministrativeStatus.expected := by decide

end CnLaw.Semantics.Constitution.LocalOrgans.AuditAndAccountabilityProjections
