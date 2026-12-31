import CnLaw.Kernel.Syntax.Source.ScopeIndex
import Std.Data.TreeMap.AdditionalOperations

namespace CnLaw.Syntax.Static

/-- The original per-row source selector. A source edition must resolve
in the actual row's registered domain, never by its bare numeric ordinal. -/
def scopedRows (rows : List R) (domain : R → Edition.EditionOrdinals E)
    (window : R → Interval) (edition : E) : List R :=
  rows.filter fun row => ((domain row).ordinal? edition).any (window row).contains

/-- Prepare a reusable index only when the actual roster has multiple
rows in one exact ordinal domain. The caller retains owner and alias
selection rules. Mixed domains and invalid spans use the original
per-row selector; no source row is silently dropped. -/
def prepareScopedRows (rows : List R) (domain : R → Edition.EditionOrdinals E)
    (window : R → Interval) : E → List R :=
  match rows with
  | first :: _ :: _ =>
    let chosen := domain first
    letI := chosen.equal
    if rows.all (fun row => (domain row).editions == chosen.editions) then
      match SourceScopeIndex.prepare chosen.size (rows.map fun row => (window row,row)) with
      | some index => fun edition =>
        (chosen.ordinal? edition).bind index.activeAt |>.getD []
      | none => scopedRows rows domain window
    else scopedRows rows domain window
  | _ => scopedRows rows domain window

/-- Build each name's selection closure at most once. The immutable
roster is preserved and unused names do not force their interval index. -/
def prepareScopedTable (table : Std.TreeMap Key (List R) cmp)
    (domain : R → Edition.EditionOrdinals E) (window : R → Interval) : Key → E → List R :=
  let prepared := table.map fun _ rows => Thunk.mk fun _ => prepareScopedRows rows domain window
  fun name edition => match prepared[name]? with
    | some index => index.get edition
    | none => []

end CnLaw.Syntax.Static
