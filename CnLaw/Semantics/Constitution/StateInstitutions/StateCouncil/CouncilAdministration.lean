import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilFunctions

/-! 宪法第89条第13至17项。依次核验文件监督、行政区划、局部紧急状态和行政人事。
第18项的个别授权另见 `assessArt89Grant`。 -/
namespace CnLaw.Semantics.Constitution.CouncilAdministration
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

inductive Issuer where | ministry | commission | localAdministrativeOrgan deriving DecidableEq
inductive Instrument where | order | instruction | rule | decision deriving DecidableEq
inductive ReviewAction where | alter | revoke deriving DecidableEq

/-- 改变和撤销均以该发布机关的同一文件被认定为不适当为条件。 -/
def review (actor : OrgId) (_ : ReviewAction) (issuer : Issuer) (document : Instrument)
    (inappropriate : FactStatus) : FactStatus :=
  let listed := match issuer with
    | .ministry | .commission => [Instrument.order,.instruction,.rule].contains document
    | .localAdministrativeOrgan => [Instrument.decision,.order].contains document
  (FactStatus.ofBool (actor == stateCouncilOrgId && listed)).and inappropriate

inductive Division where
  | province | autonomousRegion | municipality | autonomousPrefecture | county | autonomousCounty | city
  deriving DecidableEq
inductive Approval where | establishment | territorialDivision deriving DecidableEq

/-- 第15项分两组列举。对省级三类单位，本项明列的是批准区域划分。 -/
def approves (actor : OrgId) (action : Approval) (unit : Division) :=
  actor == stateCouncilOrgId && (action == .territorialDivision ||
    [Division.autonomousPrefecture,.county,.autonomousCounty,.city].contains unit)

inductive Regime where | martialLaw | emergency deriving DecidableEq

def namedRegime : CouncilFunctions.Edition → Regime
  | .enacted1982 => .martialLaw
  | .amended2004 | .amended2018 => .emergency

/-- 第16项（2004、2018文本）。地域须经核定为省、自治区、直辖市范围内的部分地区；
适用法律依据另查。1982年的戒严条文仅在 namedRegime 中作历史定位。 -/
def emergency (actor : OrgId) (area : Option CommitteeDecisions.Area) (basis : FactStatus) :=
  FactStatus.all [.ofBool (actor == stateCouncilOrgId),
    (area.map (fun a => FactStatus.ofBool (a == .subprovincial))).getD .undetermined,basis]

inductive PersonnelAction where | appoint | remove | train | assess | reward | discipline deriving DecidableEq

/-- 第17项前段的审定编制与后段的依法管理行政人员分列。 -/
def approvesStaffing (actor : OrgId) (administrativeInstitution : FactStatus) :=
  (FactStatus.ofBool (actor == stateCouncilOrgId)).and administrativeInstitution

def personnel (actor : OrgId) (action : PersonnelAction) (administrativePersonnel : FactStatus)
    (applicableBasis : PersonnelAction → FactStatus) :=
  FactStatus.all [.ofBool (actor == stateCouncilOrgId),administrativePersonnel,applicableBasis action]

/-! ## 原文及模型期望 -/
def provincialDivisionBinding : CnLaw.LawSource.ScopeBinding Division where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十五）批准省、自治区、直辖市的区域划分，批准自治州、县、自治县、市的建置和区域划分；"
  expected := [Division.province,.autonomousRegion,.municipality,.autonomousPrefecture,.county,.autonomousCounty,.city].filter
    (fun d => approves stateCouncilOrgId .territorialDivision d)

end CnLaw.Semantics.Constitution.CouncilAdministration
