import CnLaw.Kernel.Temporal.Edition.Prepared.Proofs

namespace CnLaw.Edition

/-- One immutable ordinal domain. The indexed execution is backed by an
exact kernel-checked correspondence to the registered edition list. -/
structure EditionOrdinals (Edition : Type) where
  equal : DecidableEq Edition
  hash : Hashable Edition
  editions : List Edition
  ordinals : @Std.HashMap Edition (List (Edition × Nat)) (@instBEqOfDecidableEq Edition equal) hash
  size : Nat
  valid : ∀ e : Edition, letI := equal; letI := hash;
     ((ordinals.getD e []).head?).map Prod.snd = editions.idxOf? e
  sizeValid : size = editions.length

def EditionOrdinals.from [DecidableEq Edition] [Hashable Edition] (editions : List Edition) : EditionOrdinals Edition :=
  ⟨inferInstance,inferInstance,editions,groupedRows Prod.fst editions.zipIdx,editions.length,
    fun edition => by
      change (((groupedRows Prod.fst editions.zipIdx).getD edition []).head?).map Prod.snd = editions.idxOf? edition
      rw [groupedRows_getD, List.head?_filter]
      simpa [List.idxOf?] using (List.findIdx?_eq_fst_find?_zipIdx (xs := editions) (p := fun x => x == edition)).symm,
    rfl⟩

/-- Kernel-reducible selection; the compiler uses the certified indexed
implementation below. The runtime map is never an axiom or proof oracle. -/
def EditionOrdinals.ordinal? (domain : EditionOrdinals Edition) (edition : Edition) : Option Nat :=
  letI := domain.equal
  domain.editions.idxOf? edition

private def EditionOrdinals.ordinalIndexed? (domain : EditionOrdinals Edition) (edition : Edition) : Option Nat :=
  letI := domain.equal
  letI := domain.hash
  ((domain.ordinals.getD edition []).head?).map Prod.snd

@[csimp] theorem EditionOrdinals.ordinal_compiled : @EditionOrdinals.ordinal? = @EditionOrdinals.ordinalIndexed? := by
  funext Edition domain edition
  exact (domain.valid edition).symm

def EditionOrdinals.ordinal (domain : EditionOrdinals Edition) (edition : Edition) : Nat :=
  (domain.ordinal? edition).getD domain.size


/-- A retained sentence's domain validates the entire registered window once.
Each restricted subtree uses the same actual ordinal data. -/
structure RetainedEditionDomain (Edition : Type) where
  private mk ::
  ordinals : EditionOrdinals Edition

def RetainedEditionDomain.checked [DecidableEq Edition] [Hashable Edition]
    (defaults : ArticleDefaults Edition) (editions : List Edition)
    (_window : (defaults.family.retainedWindow? defaults.windows editions).isSome = true := by decide) :
    RetainedEditionDomain Edition := ⟨EditionOrdinals.from editions⟩


end CnLaw.Edition
