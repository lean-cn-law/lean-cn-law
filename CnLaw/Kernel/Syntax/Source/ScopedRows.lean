import CnLaw.Kernel.Syntax.Source.ScopeIndex
import Std.Data.TreeMap.AdditionalOperations

namespace CnLaw.Syntax.Static

/-- The original per-row source selector. A source edition must resolve
in the actual row's registered domain, never by its bare numeric ordinal. -/
def scopedRows (rows : List R) (domain : R → Edition.EditionOrdinals E)
    (window : R → Interval) (edition : E) : List R :=
  rows.filter fun row => ((domain row).ordinal? edition).any (window row).contains

/-- The prepared value is concrete data, rather than a curried function.
Lean can fully apply the latter anew on every query. -/
inductive ScopedRowIndex (E R : Type) where
  | direct (rows : List R) (domain : R → Edition.EditionOrdinals E) (window : R → Interval)
  | sparse (domain : Edition.EditionOrdinals E) (index : SourceScopeIndex R)

def ScopedRowIndex.read (prepared : ScopedRowIndex E R) (edition : E) : List R :=
  match prepared with
  | .direct rows domain window => scopedRows rows domain window edition
  | .sparse chosen index => (chosen.ordinal? edition).bind index.activeAt |>.getD []

/-- Prepare a reusable index only when the actual roster has multiple
rows in one exact ordinal domain. Mixed domains and invalid spans use
the original per-row selector; no source row is silently dropped. -/
@[noinline] def prepareScopedRows (rows : List R) (domain : R → Edition.EditionOrdinals E)
    (window : R → Interval) : ScopedRowIndex E R :=
  match rows with
  | first :: _ :: _ =>
    let chosen := domain first
    letI := chosen.equal
    if rows.all (fun row => (domain row).editions == chosen.editions) then
      match SourceScopeIndex.prepare chosen.size (rows.map fun row => (window row,row)) with
      | some index => .sparse chosen index
      | none => .direct rows domain window
    else .direct rows domain window
  | _ => .direct rows domain window

abbrev ScopedTable (Key E R : Type) (cmp : Key → Key → Ordering) :=
  Std.TreeMap Key (Thunk (ScopedRowIndex E R)) cmp

/-- Build actual index data once, with lazy per-name preparation. The
point reader consumes data and cannot rebuild the name table. -/
@[noinline] def prepareScopedTable (table : Std.TreeMap Key (List R) cmp)
    (domain : R → Edition.EditionOrdinals E) (window : R → Interval) : ScopedTable Key E R cmp :=
  table.map fun _ rows => Thunk.mk fun _ => prepareScopedRows rows domain window

def ScopedTable.read (prepared : ScopedTable Key E R cmp) (name : Key) (edition : E) : List R :=
  match prepared[name]? with
  | some index => index.get.read edition
  | none => []

end CnLaw.Syntax.Static
