import CnLaw.Kernel.Temporal.Edition.Range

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
    [DecidableEq Time] [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (lookup : PreparedWindowLookup Edition Time) (editions : List Edition)
    (_window : (lookup.retainedWindow? editions).isSome = true := by decide) :
    RetainedEditionDomain Edition := ⟨EditionOrdinals.from editions⟩


/-- Membership is the same exact ordinal lookup used by retained nodes. -/
def EditionOrdinals.contains (domain : EditionOrdinals Edition) (edition : Edition) : Bool :=
  (domain.ordinal? edition).isSome

/-- A sentence reader shares the instrument evidence and its own retained domain.
No lookup in another sentence or instrument can supply the membership witness. -/
structure QueryScope (Edition : Type) [DecidableEq Edition] [Hashable Edition] (Time : Type := Day) where
  lookup : PreparedWindowLookup Edition Time
  ordinals : EditionOrdinals Edition

def QueryScope.from [DecidableEq Edition] [Hashable Edition]
    (lookup : PreparedWindowLookup Edition Time) (editions : List Edition) : QueryScope Edition Time :=
  ⟨lookup, EditionOrdinals.from editions⟩

end CnLaw.Edition
