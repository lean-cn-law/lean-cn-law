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

/-- 有限表示类型的全部构造子，用于穷尽输入而非法定范围假设。 -/
@[legal_auxiliary "穷尽表示类型供选任与罢免模型计算，不作为任何版本的法定职务名单"]
def officeUniverse : List Office :=
  [.president,.vicePresident,.premier,.vicePremier,.stateCouncillor,.minister,
   .commissionDirector,.auditorGeneral,.secretaryGeneral,.militaryChair,.militaryMember,
   .supervisionDirector,.courtPresident,.procuratorGeneral]

@[legal_auxiliary "有限类型全集的覆盖证明，不是法律职权判断"]
theorem officeUniverse_complete (office : Office) : office ∈ officeUniverse := by
  cases office <;> decide

end CnLaw.Semantics.Constitution.Personnel
