import CnLaw.Kernel.Temporal.Edition.Ordinals
import CnLaw.Kernel.Temporal.Edition.Prepared.Proofs

namespace CnLaw.Edition

theorem EditionOrdinals.ordinal_eq_idxOf? [DecidableEq Edition] [Hashable Edition]
    (editions : List Edition) (edition : Edition) :
    (EditionOrdinals.from editions).ordinal? edition = editions.idxOf? edition := rfl

theorem EditionOrdinals.ordinal_getD_eq_idxOf [DecidableEq Edition] [Hashable Edition]
    (editions : List Edition) (edition : Edition) :
    ((EditionOrdinals.from editions).ordinal? edition).getD editions.length = editions.idxOf edition := by
  rw [EditionOrdinals.ordinal_eq_idxOf?]
  exact List.findIdx_eq_getD_findIdx?.symm
end CnLaw.Edition
