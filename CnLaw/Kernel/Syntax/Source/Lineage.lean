namespace CnLaw.Syntax

/-- One event links groups, not the Cartesian product of all their members.
A split or merger records provenance only. It does not transfer interpretations. -/
inductive Lineage (α : Type) where
  | retained (prior next : α)
  | revised (prior next : α)
  | inserted (next : α)
  | removed (prior : α)
  | split (prior : α) (first second : α) (others : List α := [])
  | merged (first second : α) (next : α) (others : List α := [])

def Lineage.ends : Lineage α → List α × List α
  | .retained a b | .revised a b => ([a], [b])
  | .inserted b => ([], [b])
  | .removed a => ([a], [])
  | .split a b c ds => ([a], b :: c :: ds)
  | .merged a b c ds => (a :: b :: ds, [c])

/-- Each endpoint is used at most once. Only a completely unchanged
pair may be omitted. An insertion marked in the source is already explicit. -/
def Lineage.complete [DecidableEq α] (oldKeys newKeys added : List α)
    (events : List (Lineage α)) (unchanged : α → α → Bool) : Bool := Id.run do
  if oldKeys.isEmpty || newKeys.isEmpty || added.any oldKeys.contains then return false
  let events := events ++ added.map Lineage.inserted
  let left := events.flatMap (·.ends.1)
  let right := events.flatMap (·.ends.2)
  if [oldKeys, newKeys, left, right].any (fun xs => xs.eraseDups.length != xs.length) ||
      !left.all oldKeys.contains || !right.all newKeys.contains then return false
  for event in events do
    if let .retained a b := event then
      if !unchanged a b then return false
  let implicitOld := oldKeys.filter (!left.contains ·)
  let implicitNew := newKeys.filter (!right.contains ·)
  return implicitOld.length == implicitNew.length &&
    implicitOld.all fun k => implicitNew.contains k && unchanged k k

end CnLaw.Syntax
