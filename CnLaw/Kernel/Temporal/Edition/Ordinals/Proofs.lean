import CnLaw.Kernel.Temporal.Edition.Ordinals
import CnLaw.Kernel.Temporal.Edition.Prepared.Rows

namespace CnLaw.Edition

theorem EditionOrdinals.ordinal_eq_idxOf? [DecidableEq Edition] [Hashable Edition]
    (editions : List Edition) (edition : Edition) :
    (EditionOrdinals.from editions).ordinal? edition = editions.idxOf? edition := rfl

theorem EditionOrdinals.ordinal_getD_eq_idxOf [DecidableEq Edition] [Hashable Edition]
    (editions : List Edition) (edition : Edition) :
    ((EditionOrdinals.from editions).ordinal? edition).getD editions.length = editions.idxOf edition := by
  rw [EditionOrdinals.ordinal_eq_idxOf?]
  exact List.findIdx_eq_getD_findIdx?.symm
theorem EditionOrdinals.contains_eq (domain : EditionOrdinals Edition) (edition : Edition) :
    domain.contains edition = (letI := domain.equal; domain.editions.contains edition) := by
  unfold EditionOrdinals.contains EditionOrdinals.ordinal?
  letI := domain.equal
  simp [List.idxOf?]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun ⟨x, m, eq⟩ => eq ▸ m, fun m => ⟨edition, m, rfl⟩⟩

end CnLaw.Edition
