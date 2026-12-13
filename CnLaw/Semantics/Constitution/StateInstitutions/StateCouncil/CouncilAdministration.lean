import CnLawNormVerify.Comparison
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

/-! ## 真实抽取回归（参数化） -/
open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CouncilAdministration
open NormSemanticsPilot (lookup)


def councilAdministrationNormRegressions (constitution : CnLawNormVerify.Snapshot)
    (edition_2018 edition_2004 edition_1982 amendment_2004 : String) : List Bool :=
  let lines89 (text : String) :=
    (((text.splitOn "\n").dropWhile (!·.startsWith "第八十九条")).drop 13).take 5
  let current := lines89 edition_2018
  let old := "（十六）决定省、自治区、直辖市的范围内部分地区的戒严"
  let modern := "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态"
  let row (i : Nat) (edit : Norm → Norm) : Option Norm := do
    let quote ← current[i]?
    let rs ← (lookup ⟨constitution.law,constitution.edition,⟨89,0⟩,"1"⟩ constitution).decode some
    let [base] := rs.filter (·.quote == quote) | none
    let r := edit base
    guard (r == {base with what := r.what, cond := r.cond} && r.kind == .power && r.who == "国务院")
    return r
  let oversight (localOrg : Bool) (edit : Norm → Norm) : Option Bool := do
    let r ← row (if localOrg then 1 else 0) edit
    guard r.cond.isEmpty
    let prefixText := if localOrg then "改变或者撤销地方各级国家行政机关的不适当的" else "改变或者撤销各部、各委员会发布的不适当的"
    guard (r.what.startsWith prefixText)
    let docs ← match (r.what.drop prefixText.length).toString with
      | "命令、指示和规章" => some [Instrument.order,.instruction,.rule]
      | "决定和命令" | "命令和决定" => some [.decision,.order]
      | _ => none
    let issuers := if localOrg then [Issuer.localAdministrativeOrgan] else [.ministry,.commission]
    return issuers.all fun issuer => [ReviewAction.alter,.revoke].all fun a =>
      [Instrument.order,.instruction,.rule,.decision].all fun doc =>
        review stateCouncilOrgId a issuer doc .established == .ofBool (docs.contains doc)
  let division (edit : Norm → Norm) : Option Bool := do
    let r ← row 2 edit
    guard r.cond.isEmpty
    let [upper,lower] := r.what.splitOn "，" | none
    guard (lower == "批准自治州、县、自治县、市的建置和区域划分")
    let establish ← if upper == "批准省、自治区、直辖市的区域划分" then some false else
      if upper == "批准省、自治区、直辖市的建置和区域划分" then some true else none
    return [Division.province,.autonomousRegion,.municipality].all (fun u =>
      approves stateCouncilOrgId .establishment u == establish && approves stateCouncilOrgId .territorialDivision u) &&
      [Division.autonomousPrefecture,.county,.autonomousCounty,.city].all (fun u =>
        approves stateCouncilOrgId .establishment u && approves stateCouncilOrgId .territorialDivision u)
  let emergencyArea (edit : Norm → Norm) : Option Bool := do
    let r ← row 3 edit
    guard (r.cond == ["依照法律规定"])
    let area ← match r.what with
      | "依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态" => some CommitteeDecisions.Area.subprovincial
      | "依照法律规定决定全国进入紧急状态" => some .nationwide
      | _ => none
    return emergency stateCouncilOrgId (some area) .established == .established &&
      CommitteeDecisions.authority npcscOrgId (.emergency area) .undetermined .undetermined .undetermined == .negated
  let personnelScope (edit : Norm → Norm) : Option Bool := do
    let r ← row 4 edit
    guard (r.cond.isEmpty || r.cond == ["依照法律规定"])
    let [staff,people] := r.what.splitOn "，" | none
    guard (staff == "审定行政机构的编制")
    let qualified ← match people with
      | "依照法律规定任免、培训、考核和奖惩行政人员" => some true
      | "无需法律依据即可任免、培训、考核和奖惩行政人员" => some false
      | _ => none
    guard (r.cond == (if qualified then ["依照法律规定"] else []))
    return approvesStaffing stateCouncilOrgId .established == .established &&
      [PersonnelAction.appoint,.remove,.train,.assess,.reward,.discipline].all fun a =>
        personnel stateCouncilOrgId a .established (fun _ => .undetermined) ==
          (if qualified then .undetermined else .established)
  [current[3]? == some (modern ++ "；"),
   lines89 edition_2004 == current,
   lines89 edition_1982 == current.set 3 (old ++ "；"),
   amendment_2004.contains ("第十六项\"" ++ old ++ "\"修改为\"" ++ modern ++ "\""),
   namedRegime .enacted1982 == .martialLaw && namedRegime .amended2004 == .emergency,
   oversight false id == some true && oversight true id == some true,
   oversight true (fun r => {r with what := r.what.replace "决定和命令" "命令和决定"}) == some true,
   oversight false (fun r => {r with what := r.what.replace "命令、指示和规章" "决定和命令"}) == some false,
   review stateCouncilOrgId .revoke .commission .rule .undetermined == .undetermined,
   division id == some true,
   division (fun r => {r with what := r.what.replace "直辖市的区域" "直辖市的建置和区域"}) == some false,
   emergencyArea id == some true,
   emergencyArea (fun r => {r with what := "依照法律规定决定全国进入紧急状态"}) == some false,
   emergencyArea (fun r => {r with cond := []}) == none,
   emergency stateCouncilOrgId (some .subprovincial) .undetermined == .undetermined,
   emergency stateCouncilOrgId none .established == .undetermined,
   emergency stateCouncilOrgId (some .individualProvince) .established == .negated,
   CommitteeDecisions.authority npcscOrgId (.emergency .individualProvince) .undetermined .undetermined .undetermined == .established,
   personnelScope id == some true,
   personnelScope (fun r => {r with what := r.what.replace "依照法律规定" ""}) == none,
   personnelScope (fun r => {r with what := r.what.replace "依照法律规定" "无需法律依据即可", cond := []}) == some false,
   personnelScope (fun r => {r with cond := []}) == none,
   personnel stateCouncilOrgId .assess .established (fun a => if a == .train then .established else .undetermined) == .undetermined]

end CnLaw.Semantics.Constitution.CouncilAdministration
