import CnLaw.Kernel.Entity.ObjectId
import CnLaw.Kernel.Metadata.Declarations

/-! Stable vocabulary of named office identifiers. The constructors and
identifier translation are not a statutory list, a legal office-holding
fact, or a grant of power. Those are derived from the actual source. -/
namespace CnLaw.Semantics.Constitution.Personnel

/-- 第62、63条人事事项的职务全集，用类型保存不同职务，避免由相同机关名称合并主席、总理等职位。 -/
@[legal_non_action, deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")] inductive Office where
  | president | vicePresident | premier | vicePremier | stateCouncillor | minister
  | commissionDirector | auditorGeneral | secretaryGeneral | militaryChair | militaryMember
  | supervisionDirector | courtPresident | procuratorGeneral
  deriving DecidableEq, Repr

@[legal_auxiliary "Translate a selected role into the retired enumeration.", deprecated "Legacy vocabulary. Read the selected article nodes." (since := "2026-12-21")]
def Office.ofObjectId (key : CnLaw.Objects.ObjectId) : Option Office :=
  match key.key with
  | "cn.office.president" => some .president
  | "cn.office.vicePresident" => some .vicePresident
  | "cn.office.premier" => some .premier
  | "cn.office.vicePremier" => some .vicePremier
  | "cn.office.stateCouncillor" => some .stateCouncillor
  | "cn.office.minister" => some .minister
  | "cn.office.commissionDirector" => some .commissionDirector
  | "cn.office.auditorGeneral" => some .auditorGeneral
  | "cn.office.secretaryGeneral" => some .secretaryGeneral
  | "cn.office.militaryChair" => some .militaryChair
  | "cn.office.militaryMember" => some .militaryMember
  | "cn.office.supervisionDirector" => some .supervisionDirector
  | "cn.office.courtPresident" => some .courtPresident
  | "cn.office.procuratorGeneral" => some .procuratorGeneral
  | _ => none

end CnLaw.Semantics.Constitution.Personnel
