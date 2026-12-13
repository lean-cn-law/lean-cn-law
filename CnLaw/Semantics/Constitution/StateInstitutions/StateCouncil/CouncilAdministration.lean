import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.CommitteeDecisions
import CnLaw.Semantics.Constitution.StateInstitutions.StateCouncil.CouncilFunctions

/-! 宪法第89条第13至17项。依次核验文件监督、行政区划、局部紧急状态和行政人事。
第18项的个别授权另见 `assessArt89Grant`。 -/
namespace CnLaw.Semantics.Constitution.CouncilAdministration

/-! ## 已核对法源 -/

@[legal_source] def provincialDivisionBindingSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十五）批准省、自治区、直辖市的区域划分，批准自治州、县、自治县、市的建置和区域划分；"

@[legal_source] def source2018Art89p1Item13 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十三）改变或者撤销各部、各委员会发布的不适当的命令、指示和规章；"

@[legal_source] def source2018Art89p1Item14 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十四）改变或者撤销地方各级国家行政机关的不适当的决定和命令；"

@[legal_source] def source2018Art89p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态；"

@[legal_source] def source2018Art89p1Item17 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨89,0⟩,"1"⟩
  quotation := "（十七）审定行政机构的编制，依照法律规定任免、培训、考核和奖惩行政人员；"

@[legal_source] def source1982Art89p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","1982-12-04",⟨89,0⟩,"1"⟩
  quotation := "（十六）决定省、自治区、直辖市的范围内部分地区的戒严；"

@[legal_source] def source2004Art89p1Item16 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2004-03-14",⟨89,0⟩,"1"⟩
  quotation := "（十六）依照法律规定决定省、自治区、直辖市的范围内部分地区进入紧急状态；"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

@[legal_model] inductive Issuer where | ministry | commission | localAdministrativeOrgan deriving DecidableEq
@[legal_model] inductive Instrument where | order | instruction | rule | decision deriving DecidableEq
@[legal_model] inductive ReviewAction where | alter | revoke deriving DecidableEq

/-- 改变和撤销均以该发布机关的同一文件被认定为不适当为条件。 -/
@[legal_model] def review (actor : OrgId) (_ : ReviewAction) (issuer : Issuer) (document : Instrument)
    (inappropriate : FactStatus) : FactStatus :=
  let listed := match issuer with
    | .ministry | .commission => [Instrument.order,.instruction,.rule].contains document
    | .localAdministrativeOrgan => [Instrument.decision,.order].contains document
  (FactStatus.ofBool (actor == stateCouncilOrgId && listed)).and inappropriate

@[legal_model] inductive Division where
  | province | autonomousRegion | municipality | autonomousPrefecture | county | autonomousCounty | city
  deriving DecidableEq
@[legal_model] inductive Approval where | establishment | territorialDivision deriving DecidableEq

/-- 第15项分两组列举。对省级三类单位，本项明列的是批准区域划分。 -/
@[legal_model] def approves (actor : OrgId) (action : Approval) (unit : Division) :=
  actor == stateCouncilOrgId && (action == .territorialDivision ||
    [Division.autonomousPrefecture,.county,.autonomousCounty,.city].contains unit)

@[legal_model] inductive Regime where | martialLaw | emergency deriving DecidableEq

@[legal_model] def namedRegime : CouncilFunctions.Edition → Regime
  | .enacted1982 => .martialLaw
  | .amended2004 | .amended2018 => .emergency

/-- 第16项（2004、2018文本）。地域须经核定为省、自治区、直辖市范围内的部分地区；
适用法律依据另查。1982年的戒严条文仅在 namedRegime 中作历史定位。 -/
@[legal_model] def emergency (actor : OrgId) (area : Option CommitteeDecisions.Area) (basis : FactStatus) :=
  FactStatus.all [.ofBool (actor == stateCouncilOrgId),
    (area.map (fun a => FactStatus.ofBool (a == .subprovincial))).getD .undetermined,basis]

@[legal_model] inductive PersonnelAction where | appoint | remove | train | assess | reward | discipline deriving DecidableEq

/-- 第17项前段的审定编制与后段的依法管理行政人员分列。 -/
@[legal_model] def approvesStaffing (actor : OrgId) (administrativeInstitution : FactStatus) :=
  (FactStatus.ofBool (actor == stateCouncilOrgId)).and administrativeInstitution

@[legal_model] def personnel (actor : OrgId) (action : PersonnelAction) (administrativePersonnel : FactStatus)
    (applicableBasis : PersonnelAction → FactStatus) :=
  FactStatus.all [.ofBool (actor == stateCouncilOrgId),administrativePersonnel,applicableBasis action]

/-! ## 各款解释与模型绑定 -/

@[legal_model] def administrativeReviewModelBinding : CnLaw.LegalModel (OrgId → ReviewAction → Issuer → Instrument → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art89p1Item13, methods := [.literal]
     conclusion := "国务院可改变或撤销部委不适当的命令、指示、规章，或地方行政机关不适当的决定、命令。"
     scopeNote := "两项明列对象不同；不适当须依法认定，而非由文件类别推断。"
     supporting := [⟨source2018Art89p1Item14,.relatedProvision,"地方行政机关的文件范围。"⟩] },
   review⟩

@[legal_model] def provincialDivisionBinding : CnLaw.LegalModel
    (List Division × (OrgId → Approval → Division → Bool)) :=
  ⟨{ source := provincialDivisionBindingSource, methods := [.literal]
     conclusion := "省级三类单位仅明列区域划分，其他四类列建置与区域划分。"
     scopeNote := "列举为区域划分对象，批准行为另分建置与区域划分；具体审批程序另查。" },
   ([Division.province,.autonomousRegion,.municipality,.autonomousPrefecture,.county,.autonomousCounty,.city].filter
     (fun d => approves stateCouncilOrgId .territorialDivision d), approves)⟩

@[legal_model] def administrativeEmergencyModelBinding : CnLaw.LegalModel ((CouncilFunctions.Edition → Regime) × (OrgId → Option CommitteeDecisions.Area → FactStatus → FactStatus)) :=
  ⟨{ source := source2018Art89p1Item16, methods := [.literal]
     conclusion := "现行条文规定国务院依法决定省级行政区范围内部分地区的紧急状态。"
     scopeNote := "地域和适用法律须核实；早期戒严仅保留名称沿革。"
     supporting := [⟨source1982Art89p1Item16,.relatedProvision,"1982年戒严表述。"⟩,⟨source2004Art89p1Item16,.relatedProvision,"2004年紧急状态表述。"⟩] },
   (namedRegime, emergency)⟩

@[legal_model] def originalRegimeBinding : CnLaw.LegalModel (Regime) :=
  ⟨{ source := source1982Art89p1Item16, methods := [.literal]
     conclusion := "1982年本项使用戒严。"
     scopeNote := "仅早期用语，不推定后来的行权条件。" },
   namedRegime .enacted1982⟩

@[legal_model] def historicRegimeBinding : CnLaw.LegalModel (Regime) :=
  ⟨{ source := source2004Art89p1Item16, methods := [.literal]
     conclusion := "2004年本项改为依法决定进入紧急状态。"
     scopeNote := "名称沿革，具体适用须按本版法律。" },
   namedRegime .amended2004⟩

@[legal_model] def staffingAndPersonnelModelBinding : CnLaw.LegalModel ((OrgId → FactStatus → FactStatus) × (OrgId → PersonnelAction → FactStatus → (PersonnelAction → FactStatus) → FactStatus)) :=
  ⟨{ source := source2018Art89p1Item17, methods := [.literal]
     conclusion := "审定行政机构编制和依法管理行政人员是分列事项。"
     scopeNote := "机构及人员身份、任免等具体依据须核实。" },
   (approvesStaffing, personnel)⟩

end CnLaw.Semantics.Constitution.CouncilAdministration
