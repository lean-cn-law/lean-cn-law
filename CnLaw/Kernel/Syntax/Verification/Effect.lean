import CnLaw.Kernel.Syntax.Reference.Interpretations
import CnLaw.Kernel.Normative.Norm
import CnLaw.Kernel.Normative.EffectVerification
import CnLaw.Kernel.Syntax.Model.ScopedMembers

namespace CnLaw.Syntax
open CnLaw.Objects CnLaw.Authorization CnLaw.Organization

/-- Construct only direct competence. The origin and enumerated grant retain
their own sources. The dated query is repeated at the actual exercise, so a
chain established earlier cannot be reused beyond the source window. -/
def RetainedSentenceBinding.directPowerAt
    {Open Instant Order Holder Matter : Type}
    (binding : RetainedSentenceBinding (NumberedAuthority NKind ObjectId SourcePayloadBinding Open))
    (origin : Origin Order Holder)
    (window : LawSource.Provision → Option TemporalValidity.ProvisionWindow)
    (clock : TemporalValidity.EditionClock Instant) (now : Instant)
    (verb target : ObjectId)
    (withinScope : Instant → Matter → FactStatus) :
    Option (String × Chain Instant Order Holder ObjectId Matter) := do
  let resolve := fun t => binding.queryUseAt
    ⟨binding.model.reading, fun _ _ _ => true, fun _ _ _ _ => true, fun authority _ _ => do
      let address ← authority.simpleGrant? .power verb target
      return (address, authority.actor)⟩ window clock t ()
  let (address, actor) ← resolve now
  return (address, { origin, steps := []
                     power := ⟨binding.model.reading, actor, fun t matter =>
                       if resolve t == some (address, actor) then withinScope t matter
                       else .undetermined⟩ })

end CnLaw.Syntax
