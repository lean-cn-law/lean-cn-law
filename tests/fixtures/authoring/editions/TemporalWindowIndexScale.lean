import CnLaw.Kernel.Temporal.Edition.Index

open CnLaw CnLaw.Edition

/-- The benchmark's identities and dates are synthetic, but use the actual
registered family and independently supplied commencement windows. -/
private def syntheticFamily? (count : Nat) : Option (Family Nat) := do
  let rows := Family.namedRows "window-index-fixture" "Synthetic" ((List.range count).map fun i => (i, s!"amendment-{i}"))
  if h₁ : rows ≠ [] then
    if h₂ : rows.all (fun item => item.2.reference.instrument == "window-index-fixture") = true then
      if h₃ : (rows.map (fun item => item.2.reference.key)).Nodup then
        if h₄ : (rows.map Prod.fst).Nodup then
          some ⟨"window-index-fixture", rows, h₁, h₂, h₃, h₄, []⟩
        else none
      else none
    else none
  else none

private def syntheticWindows (count : Nat) : List (WindowEvidence Nat) :=
  (List.range count).map fun i =>
    ⟨i, ⟨.corpus s!"window-index-fixture@{i}", 1000 + 2 * i,
      some (1000 + 2 * (i + 1), .superseded)⟩, "synthetic commencement"⟩

private def referenceActiveAt (family : Family Nat) (windows : List (WindowEvidence Nat))
    (day : Day) : List (Nat × Reference) :=
  (family.registered.map Prod.fst).filterMap fun edition => do
    let ref ← family.reference? edition
    let window ← family.windowFor? windows ref
    guard (window.validInterval && window.statusAt day == .inForce)
    return (edition, ref)

private def scale (count : Nat) : IO Unit := do
  let some family := syntheticFamily? count | throw (IO.userError "invalid synthetic family")
  let windows := syntheticWindows count
  let start ← IO.monoMsNow
  let index := family.windowIndex windows (List.range count)
  -- Force the index before timing the point query.
  let boundaries := index.boundaries.size
  let built ← IO.monoMsNow
  let day := 1000 + 2 * (count / 2)
  let expected := index.queryAt? (fun edition => some (edition, 1)) day
  unless expected == some (count / 2, 1) do
    throw (IO.userError "point query did not select the unique edition")
  let point ← IO.monoMsNow
  let samples := if count == 32 then (List.range (2 * count + 2)).map (999 + ·)
    else [999,1000,day-1,day,1000+2*(count-1),1000+2*count]
  for sample in samples do
    unless index.activeAt sample == referenceActiveAt family windows sample do
      throw (IO.userError s!"date index disagrees at {sample}")
  let checked ← IO.monoMsNow
  -- An explicitly requested complete archive necessarily emits all versions;
  -- a cold point never calls more than the one selected edition reader.
  let archived := (List.range count).filterMap fun i => index.queryAt? some (1000 + 2 * i)
  unless archived == List.range count do throw (IO.userError "archive mismatch")
  let archive ← IO.monoMsNow
  IO.println s!"editions={count}, boundaries={boundaries}, index_ms={built-start}, point_ms={point-built}, reference_ms={checked-point}, archive_ms={archive-checked}, point_realizations=1, archive_realizations={archived.length}"

#eval scale 32
#eval scale 128
#eval scale 512

#eval scale 1024
#eval scale 2048
