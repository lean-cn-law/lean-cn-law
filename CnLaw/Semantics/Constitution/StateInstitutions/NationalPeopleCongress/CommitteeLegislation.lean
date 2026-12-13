import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Semantics.Constitutional.Legislation.Authority

/-! 第67条第2、3项在2004及2018年正文中相同。法律的类别以及是否抵触其基本原则须有外部依据。 -/
namespace CnLaw.Semantics.Constitution.CommitteeLegislation
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Legislation

inductive Action where | enact | amend | supplement deriving DecidableEq, Repr

/-- 第二项规定制定和修改应当由全国人大制定的法律以外的其他法律。 -/
def otherLaw (actor : OrgId) (action : Action) (reservedToNpc : FactStatus) : FactStatus :=
  (FactStatus.ofBool (actor == npcscOrgId && action != .supplement)).and reservedToNpc.not

/-- 第三项限于全国人大闭会期间对其制定的法律作部分补充和修改。是否抵触该法基本原则须另行认定。 -/
def npcLawChange (actor : OrgId) (action : Action)
    (npcEnacted partialChange recess conflictsWithPrinciples : FactStatus) : FactStatus :=
  FactStatus.all [FactStatus.ofBool (actor == npcscOrgId && action != .enact),
    npcEnacted, partialChange, recess, conflictsWithPrinciples.not]

/-- 对两个已知布尔输入复用立法法的计算。这里只证明计算一致，2023年立法法的时间效力另行判断。 -/
private theorem known_partial_bridge (r conflict : Bool) :
    npcLawChange npcscOrgId .amend .established .established (.ofBool r) (.ofBool conflict) =
      .ofBool (art10Authority .standingCommittee (.partialNpcAmendment r (!conflict))) := by
  cases r <;> cases conflict <;> rfl

end CnLaw.Semantics.Constitution.CommitteeLegislation
