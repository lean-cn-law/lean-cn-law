import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.DeputiesAndPowers
import CnLaw.Semantics.Constitutional.Legislation.LocalLegislation

/-! 宪法第100条。2018年修正案第47条增列设区的市地方性法规制定权。 -/
namespace CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
open CnLaw CnLaw.Organization
open DeputiesAndPowers (Edition)

/-! ## 形式化模型 -/
inductive Region where | province | municipality | dividedCity deriving DecidableEq
inductive Body where | congress | standingCommittee deriving DecidableEq
inductive HigherSource where | constitution | statute | administrativeRegulation | provincialRegulation
  deriving DecidableEq
inductive Procedure where | fileWithNationalSC | provincialApprovalBeforeEffect deriving DecidableEq

def expressRegions (edition : Edition) : List Region :=
  [.province,.municipality] ++ (if edition == .amended2018 then [.dividedCity] else [])
def expressBodies : List Body := [.congress,.standingCommittee]

def superiorSources (region : Region) : List HigherSource :=
  [.constitution,.statute,.administrativeRegulation] ++
    (if region == .dividedCity then [.provincialRegulation] else [])

def requiredProcedure (region : Region) : Procedure :=
  if region == .dividedCity then .provincialApprovalBeforeEffect else .fileWithNationalSC

/-- 仅核验本条明列制定权限及不抵触条件。相应法源的抵触认定须由外部证据提供。 -/
def competence (edition : Edition) (region : Region) (body : Body)
    (compatible : HigherSource → FactStatus) (statutoryScope : FactStatus) : FactStatus :=
  FactStatus.all ([.ofBool ((expressRegions edition).contains region && expressBodies.contains body),
    if region == .dividedCity then statutoryScope else .established] ++
    (superiorSources region).map compatible)

/-- 第2款生效前的批准由本省、自治区常委会作出；第1款备案另行核查。 -/
def proceduralCompliance (region : Region) (filedWithNationalSC approvedByOwnProvincialSCBeforeEffect : FactStatus) :=
  match requiredProcedure region with
  | .fileWithNationalSC => filedWithNationalSC
  | .provincialApprovalBeforeEffect => approvedByOwnProvincialSCBeforeEffect

/-- 2023年立法法的普通地方立法模型同时包含更多法定条件。
这里仅说明在该法已核定具备普通立法权限时，可满足本条相应兼容条件的布尔部分。 -/
def statutoryCompetence (region : Region) (facts : Legislation.LocalLegislation.LocalFacts) :=
  Legislation.LocalLegislation.ordinaryLocalCompetence
    (if region == .dividedCity then .city else .province) facts

/-! ## 原文及模型期望 -/
/-- 按法定程序分别声明各款的明列范围和上位法清单。 -/
def provincialLegislationScope : CnLaw.LawSource.ScopeBinding Region where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨100,0⟩,"1"⟩
  quotation := "省、直辖市的人民代表大会和它们的常务委员会，在不同宪法、法律、行政法规相抵触的前提下，可以制定地方性法规，报全国人民代表大会常务委员会备案。"
  expected := (expressRegions .amended2018).filter (fun region => requiredProcedure region == .fileWithNationalSC)

def cityLegislationScope : CnLaw.LawSource.ScopeBinding Region where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨100,0⟩,"2"⟩
  quotation := "设区的市的人民代表大会和它们的常务委员会，在不同宪法、法律、行政法规和本省、自治区的地方性法规相抵触的前提下，可以依照法律规定制定地方性法规，报本省、自治区人民代表大会常务委员会批准后施行。"
  expected := (expressRegions .amended2018).filter (fun region => requiredProcedure region == .provincialApprovalBeforeEffect)

/-! ## 模型回归 -/
example : competence .amended2004 .dividedCity .congress (fun _ => .established) .established = .negated := by decide
example : competence .amended2018 .dividedCity .congress
  (fun s => if s == .provincialRegulation then .undetermined else .established) .established = .undetermined := by decide
example : proceduralCompliance .dividedCity .established .undetermined = .undetermined := by decide
end CnLaw.Semantics.Constitution.LocalOrgans.LocalLegislation
