import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.PowerVocabulary

/-! Retired packed selections. Retain the original module for callers of the
deprecated operand aliases; the authoritative model is StateInstitution.powers. -/

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax

@[deprecated "Read the action directly from powers.modelAt." (since := "2026-12-26")]
abbrev CongressActions := CnLaw.Objects.ObjectId

@[deprecated "Read the payload directly from powers.modelAt." (since := "2026-12-26")]
abbrev CongressDetails := SourcePayloadBinding

end CnLaw.Semantics.Constitution.StateInstitution
