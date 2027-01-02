import CnLaw.Kernel.Temporal.Edition.Index.Proofs
import CnLaw.Kernel.Temporal.Edition.Prepared.Rows
import CnLaw.Kernel.Syntax.Source.Article
import CnLaw.Kernel.Syntax.Source.FixedRetained

open CnLaw CnLaw.Edition CnLaw.Syntax CnLaw.LegalModel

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
  let calls ← IO.mkRef (0 : Nat)
  let expected ← index.queryAtM (fun edition => do calls.modify (· + 1); pure (some (edition, 1))) day
  unless expected == some (count / 2, 1) && (← calls.get) == 1 do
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
  IO.println s!"editions={count}, boundaries={boundaries}, index_ms={built-start}, point_ms={point-built}, reference_ms={checked-point}, archive_ms={archive-checked}, point_calls={← calls.get}, archive_realizations={archived.length}"

#eval scale 32
#eval scale 128
#eval scale 512

#eval scale 1024
#eval scale 2048

/-- Real native phrase with two changes and one source move, shared by thousands
of registered editions. The normal check realizes only the four distinct
selected structures; complete archive realization is explicitly measured apart. -/
private def structureScale (count : Nat) : IO Unit := do
  let some family := syntheticFamily? count | throw (IO.userError "invalid synthetic family")
  let windows := syntheticWindows count
  let editions := List.range count
  let defaults : ArticleDefaults Nat := ⟨family, windows, []⟩
  let started ← IO.monoMsNow
  if checked : (family.retainedWindow? windows editions).isSome = true then
    let fixed : RetainedNode Nat ReviewTypeBinding := RetainedNode.fixed (ClauseTree.writtenToken .NOUN "甲")
    let domain := RetainedEditionDomain.checked defaults.preparedWindows editions checked
    let first := RetainedNode.within domain (some (count / 4))
      (some (count / 2 - 1)) (RetainedNode.fixed (ClauseTree.writtenToken .NOUN "乙"))
    let second := RetainedNode.within domain (some (count / 2))
      none (RetainedNode.fixed (ClauseTree.writtenToken .NOUN "丙"))
    let plan := (RetainedNode.phrase .sentence "synthetic" [fixed, first, second]).withAuthoredSource (some 1)
      (fun edition => some (.sentence "1" 1 [if edition < 3 * count / 4 then 1 else 2]))
    let built ← IO.monoMsNow
    let selected := (plan (count / 2)).join
    let textOf := fun (tree : ClauseTree ReviewTypeBinding) => String.join (tree.components.map SourceComponent.text)
    unless selected.map textOf == some "甲丙" do throw (IO.userError "native point tree mismatch")
    let point ← IO.monoMsNow
    let reps := plan.structuralSelections editions
    unless reps.map Prod.fst == [0, count / 4, count / 2, 3 * count / 4] do
      throw (IO.userError "structural grouping missed a source or node change")
    unless reps.filterMap (fun row => (row.2.realize ()).map textOf) == ["甲", "甲乙", "甲丙", "甲丙"] do
      throw (IO.userError "structural realization mismatch")
    let grouped ← IO.monoMsNow
    let archiveCount := editions.foldl (fun total edition =>
      if (plan edition).join.any (fun tree => !(textOf tree).isEmpty) then total + 1 else total) 0
    unless archiveCount == count do throw (IO.userError "complete archive missing source")
    let archived ← IO.monoMsNow
    IO.println s!"native editions={count}, plan_ms={built-started}, point_ms={point-built}, grouped_ms={grouped-point}, archive_ms={archived-grouped}, grouped_realizations={reps.length}, archive_realizations={archiveCount}"
    let suffixStart ← IO.monoMsNow
    let suffix := family.recordedFrom windows (count / 2)
    unless suffix == editions.drop (count / 2) do throw (IO.userError "indexed retained suffix changed the registered order")
    let suffixEnd ← IO.monoMsNow
    let gap := windows.filter (fun row => row.edition != count / 2 + 2)
    unless family.recordedFrom gap (count / 2) == [count / 2, count / 2 + 1] do
      throw (IO.userError "recorded suffix illegally skips unverified window")
    unless (family.recordedFrom windows count).isEmpty do
      throw (IO.userError "unknown first edition selected a suffix")
    IO.println s!"suffix editions={count}, suffix_ms={suffixEnd-suffixStart}, retained={suffix.length}"
    -- An additional category change precedes every change of the text.
    -- It must identify a new shape without duplicating the children or
    -- losing the independently selected source address.
    let labelled := plan.withLabels domain
      [RetainedPhraseLabelWindow.within domain (some (count / 8)) none
        ⟨.lex .NOUN, .projection, some .appos⟩]
    let labelStarted ← IO.monoMsNow
    let labelPoint := (labelled (count / 8)).join
    unless labelPoint.any (fun tree => textOf tree == "甲" &&
        tree.value.cat.linguistic == some (.lex .NOUN) &&
        tree.value.cat.dependency == some .appos) do
      throw (IO.userError "native label-only point mismatch")
    let labelPointEnd ← IO.monoMsNow
    let labelReps := labelled.structuralSelections editions
    unless labelReps.map Prod.fst == [0, count / 8, count / 4, count / 2, 3 * count / 4] &&
        labelReps.filterMap (fun row => (row.2.realize ()).map textOf) == ["甲", "甲", "甲乙", "甲丙", "甲丙"] do
      throw (IO.userError "native label-only structural grouping mismatch")
    let labelsEnd ← IO.monoMsNow
    IO.println s!"label editions={count}, point_ms={labelPointEnd-labelStarted}, grouped_ms={labelsEnd-labelPointEnd}, grouped_realizations={labelReps.length}"

  else throw (IO.userError "synthetic retaining window not verified")

#eval structureScale 32
#eval structureScale 128
#eval structureScale 512
#eval structureScale 1024
#eval structureScale 2048
#eval structureScale 8192

/-- Validate persistence under adverse overlapping intervals, not only common disjoint editions. -/
private def conflictScale (count : Nat) : IO Unit := do
  let some family := syntheticFamily? count | throw (IO.userError "invalid synthetic family")
  let windows := (syntheticWindows count).map fun row =>
    { row with window := { row.window with ending := some (row.window.begins + 2 * count, .superseded) } }
  let start ← IO.monoMsNow
  let index := family.windowIndex windows (List.range count)
  let boundaries := index.boundaries.size
  let built ← IO.monoMsNow
  let day := 1000 + 2 * (count - 1)
  unless index.selectionAt day == .conflictingVersions do throw (IO.userError "overlap did not conflict")
  unless (index.queryAt? (fun _ => some 123) day).isNone do throw (IO.userError "conflict evaluated reader")
  let point ← IO.monoMsNow
  let active := index.activeAt day
  unless active.map Prod.fst == List.range count do throw (IO.userError "active set differs from legal window reference")
  let enumerated ← IO.monoMsNow
  unless index.selectionAt (1000 + 2 * (2 * count - 1)) == .outsideRecordedPeriods do throw (IO.userError "expired window remained active")
  IO.println s!"conflict editions={count}, boundaries={boundaries}, index_ms={built-start}, point_ms={point-built}, enumeration_ms={enumerated-point}, active={active.length}"
#eval conflictScale 32
#eval conflictScale 2048
#eval conflictScale 8192

private def equivalence : IO Unit := do
  let some family := syntheticFamily? 32 | throw (IO.userError "family")
  let normal := syntheticWindows 32
  let some first := normal.head? | throw (IO.userError "empty evidence")
  let variants := [normal, normal.reverse, normal ++ normal, normal.drop 1,
    normal ++ [⟨1000, first.window, "foreign"⟩], normal.map fun w => if w.edition == 3 then {w with source := ""} else w]
  for windows in variants do
    let prepared := family.prepareWindowLookup TemporalValidity.BoundaryClock.days windows
    let lookup := prepared.resolve
    for edition in List.range 34 do
      let expected := do
        let ref ← family.reference? edition
        let w ← family.windowFor? windows ref
        pure (ref, w)
      unless lookup edition == expected do throw (IO.userError s!"lookup mismatch: {edition}")
      unless prepared.referenceFor? edition == family.reference? edition do
        throw (IO.userError s!"reference identity mismatch: {edition}")
      if let some reference := family.reference? edition then
        unless prepared.windowForReference? reference == family.windowFor? windows reference &&
          (prepared.windowForReference? {reference with instrument := "foreign"}).isNone do
          throw (IO.userError s!"reverse source lookup mismatch: {edition}")
      else
        unless (prepared.windowForReference? ⟨family.instrument, "unknown-edition"⟩).isNone do
          throw (IO.userError "unknown reference selected")
  IO.println "exact metadata comparison passed, including foreign, duplicate, missing, unordered and empty-source evidence"
#eval equivalence

/-- Fixed text and independent commencement evidence must agree after clock
normalization; missing, duplicate and foreign evidence cannot invent a window. -/
private def pinnedEquivalence : IO Unit := do
  let some family := syntheticFamily? 32 | throw (IO.userError "family")
  let some reference := family.reference? 0 | throw (IO.userError "reference")
  let some first := (syntheticWindows 32).head? | throw (IO.userError "empty evidence")
  let pinned : PinnedVersion := ⟨reference, ⟨family.instrument, "window-index-fixture@0", "synthetic", 1000, some (1002, .superseded)⟩⟩
  let exact := { family with pinnedVersions := [(0,pinned)] }
  let foreign := { family with pinnedVersions := [(0,{ pinned with reference := ⟨"foreign",reference.key⟩ })] }
  let duplicate := { family with pinnedVersions := [(0,pinned),(0,pinned)] }
  let days := TemporalValidity.BoundaryClock.days
  unless (exact.prepareWindowLookup days []).resolve 0 == some (reference, pinned.text.validityWindow) do
    throw (IO.userError "pinned fallback not retained")
  unless (exact.prepareWindowLookup days [first]).resolve 0 == some (reference, first.window) do
    throw (IO.userError "agreeing pinned and explicit evidence not retained")
  unless ((exact.prepareWindowLookup days [{first with window := {first.window with begins := 1001}}]).resolve 0).isNone do
    throw (IO.userError "disagreeing pinned text accepted")
  unless ((exact.prepareWindowLookup days [first,first]).resolve 0).isNone do
    throw (IO.userError "duplicate commencement accepted")
  unless ((duplicate.prepareWindowLookup days []).resolve 0).isNone && ((foreign.prepareWindowLookup days []).resolve 0).isNone do
    throw (IO.userError "ambiguous or foreign pinned text accepted")
  unless ((exact.prepareWindowLookup {days with basis := "", evidenceBoundary? := fun _ => none, pointFromBoundary? := fun _ => none} [first]).resolve 0).isNone do
    throw (IO.userError "unknown clock basis accepted")
  let clock := TemporalValidity.BoundaryClock.legal "synthetic-clock"
  let precise : WindowEvidence Nat (TemporalValidity.LegalBoundary "synthetic-clock") :=
    ⟨0, ⟨.corpus "window-index-fixture@0", .timed 1000 32400 .hour, some (.date 1002,.superseded)⟩, "precise commencement"⟩
  unless (exact.prepareWindowLookup clock [precise]).resolve 0 == some (reference,precise.window) do
    throw (IO.userError "legally agreeing subday evidence was truncated")
  IO.println "pinned/duplicate/foreign/unknown-clock and precise normalization passed"
#eval pinnedEquivalence

/-- The reverse map is not needed for temporal selection. Measure deliberate
cold source-reference access separately from the reused reverse lookup. -/
private def reverseScale : IO Unit := do
  let some family := syntheticFamily? 8192 | throw (IO.userError "family")
  let lookup := family.prepareWindowLookup TemporalValidity.BoundaryClock.days (syntheticWindows 8192)
  let refs := family.registered.map (fun entry => entry.2.reference)
  let some first := refs.head? | throw (IO.userError "reference")
  let start ← IO.monoMsNow
  unless (lookup.windowForReference? first).isSome do throw (IO.userError "cold reverse lookup")
  let initialized ← IO.monoMsNow
  let count := refs.foldl (fun n ref => if (lookup.windowForReference? ref).isSome then n + 1 else n) 0
  let finish ← IO.monoMsNow
  unless count == 8192 do throw (IO.userError "reverse scale lost a registered window")
  IO.println s!"reverse editions=8192, cold_ms={initialized - start}, warm_all_ms={finish - initialized}, count={count}"
#eval reverseScale

/-- Exercise the same indexed route and selected-source reader used by generated
articles. The metadata is identical for minimal and richer native syntax;
changing a dependency with unchanged text changes the actual typed value. -/
private def nativePointScale : IO Unit := do
  let count := 8192
  let some family := syntheticFamily? count | throw (IO.userError "family")
  let windows := syntheticWindows count
  let editions := List.range count
  let lookup := family.prepareWindowLookup TemporalValidity.BoundaryClock.days windows
  let started ← IO.monoMsNow
  let index := lookup.windowIndex editions
  let boundaries := index.boundaries.size
  let scope := QueryScope.from lookup editions
  let built ← IO.monoMsNow
  if verified : (lookup.retainedWindow? editions).isSome = true then
    let domain := RetainedEditionDomain.checked lookup editions verified
    let minimal : RetainedNode Nat ReviewTypeBinding := RetainedNode.fixed (ClauseTree.writtenToken .NOUN "甲")
    let predicate := RetainedNode.fixed (ClauseTree.writtenToken .VERB "处理")
    let objectFor (role : _) := RetainedNode.fixed ((ClauseTree.writtenToken .NOUN "乙").withDependency role)
    let before := RetainedNode.within domain none (some (count / 2 - 1)) (objectFor .obj)
    let after := RetainedNode.within domain (some (count / 2)) none (objectFor .obl)
    let modifier := RetainedNode.phrase .nominal "modifier" [RetainedNode.fixed ((ClauseTree.writtenToken .ADJ "特定").withDependency .amod), minimal]
    let rich := RetainedNode.phrase .sentence "synthetic native sentence" [modifier, predicate, before, after]
    let lawModel : RetainedInterpretation Nat ReviewTypeBinding Bool := {
      conclusion := "synthetic dependency switch", scopeNote := "fixture only",
      evaluate := fun _ tree => some (tree.subtrees.any (fun node => node.value.cat.dependency == some .obj)) }
    let address := fun _ : Nat => some (ArticleId.ordinary 1, "1")
    let makeReader (tree : RetainedNode Nat ReviewTypeBinding) :=
      RetainedSource.declaredQueryAt? `syntheticPoint scope (RetainedSource.fromDeclaredTree lookup address tree lawModel)
    let calls ← IO.mkRef (0 : Nat)
    let counted (tree : RetainedNode Nat ReviewTypeBinding) := fun edition => do
      calls.modify (·+1)
      pure ((makeReader tree edition).map fun q => (q.value.expected, q.reading.source.quotation))
    let beforeDate := 1000 + 2 * (count / 2 - 1)
    let afterDate := beforeDate + 2
    let smallStart ← IO.monoMsNow
    let small ← index.queryAtM (counted minimal) afterDate
    let smallEnd ← IO.monoMsNow
    let richBefore ← index.queryAtM (counted rich) beforeDate
    let richAfter ← index.queryAtM (counted rich) afterDate
    let richEnd ← IO.monoMsNow
    unless small.map Prod.fst == some false && richBefore.map Prod.fst == some true &&
        richAfter.map Prod.fst == some false &&
        richBefore.map Prod.snd == richAfter.map Prod.snd &&
        (← calls.get) == 3 do throw (IO.userError "native point query or attachment interpretation mismatch")
    let absent ← index.queryAtM (counted rich) 999
    let conflicting := family.windowIndex (windows.map fun row =>
      {row with window := {row.window with ending := some (row.window.begins + 2*count,.superseded)}}) editions
    let overlap ← conflicting.queryAtM (counted rich) afterDate
    let incomplete := family.windowIndex (windows.drop 1) editions
    -- The omitted first window makes its own interval unresolved. A different,
    -- independently verified active window remains selectable.
    let missing ← incomplete.queryAtM (counted rich) 1000
    unless index.selectionAt 999 == .outsideRecordedPeriods &&
        conflicting.selectionAt afterDate == .conflictingVersions &&
        incomplete.selectionAt 1000 == .incompleteEvidence &&
        absent.isNone && overlap.isNone && missing.isNone && (← calls.get) == 3 do
      throw (IO.userError "an unresolved temporal route called the native reader")
    IO.println s!"native_point editions={count}, boundaries={boundaries}, setup_ms={built-started}, minimal_ms={smallEnd-smallStart}, rich_two_ms={richEnd-smallEnd}, hit_calls={← calls.get}, unresolved_calls=0"
  else throw (IO.userError "invalid fixture scope")
#eval nativePointScale

/-- Actual compact fixed source and the same temporal lookup as generated
author code. Count calls into the actual typed model reader, not just a
selection callback which returns a dummy edition number. -/
private def compactFixedScale (count : Nat) : IO Unit := do
  let some family := syntheticFamily? count | throw (IO.userError "family")
  let editions := List.range count
  let windows := syntheticWindows count
  let original ← match family.reference? 0 with
    | some reference => pure reference
    | none => throw (IO.userError "base reference")
  let base : LegalModel Nat := ⟨{
    source := LawSource.SourceText.inEdition original 1 "1" "甲处理乙",
    conclusion := "fixture", scopeNote := "fixture only", methods := [.literal],
    assumptions := ["preserved assumption"] }, 7⟩
  let tree : ClauseTree ReviewTypeBinding := ClauseTree.phrase .sentence "fixture"
    [ClauseTree.writtenToken .NOUN "甲", ClauseTree.writtenToken .VERB "处理",
      ClauseTree.writtenToken .NOUN "乙"]
  let started ← IO.monoMsNow
  let lookup := family.prepareWindowLookup TemporalValidity.BoundaryClock.days windows
  let scope := QueryScope.from lookup editions
  let index := lookup.windowIndex editions
  let source := RetainedSource.fromFixedModel scope base tree
  let reader := RetainedSource.declaredModelAt? scope source
  let boundaries := index.boundaries.size
  let built ← IO.monoMsNow
  let calls ← IO.mkRef (0 : Nat)
  let read := fun e => do
    calls.modify (· + 1)
    pure (reader e)
  let middle := count / 2
  let day := 1000 + 2 * middle
  let before ← index.queryAtM read (day - 1)
  let after ← index.queryAtM read day
  let firstRead ← IO.monoMsNow
  unless before.any (fun m => m.provision.edition == s!"amendment-{middle-1}") &&
      after.any (fun m => m.provision.edition == s!"amendment-{middle}" &&
        m.expected == 7 && m.quotation == "甲处理乙" &&
        m.reading.assumptions == ["preserved assumption"]) && (← calls.get) == 2 do
    throw (IO.userError "compact fixed model lost its exact printing or typed evidence")
  for _ in [:100] do
    unless (← index.queryAtM read day).any (·.expected == 7) do
      throw (IO.userError "warm fixed point query missing")
  let warmed ← IO.monoMsNow
  let conflict := family.windowIndex (windows.map fun row =>
    {row with window := {row.window with ending := some (row.window.begins + 2*count,.superseded)}}) editions
  let incomplete := family.windowIndex (windows.drop 1) editions
  let outside ← index.queryAtM read 999
  let overlap ← conflict.queryAtM read day
  let missing ← incomplete.queryAtM read 1000
  unless outside.isNone && overlap.isNone && missing.isNone &&
      index.selectionAt 999 == .outsideRecordedPeriods &&
      conflict.selectionAt day == .conflictingVersions &&
      incomplete.selectionAt 1000 == .incompleteEvidence && (← calls.get) == 102 do
    throw (IO.userError "unresolved fixed route invoked a model reader")
  -- Archival work is measured only after normal point queries. Count model
  -- realizations explicitly; no historical tree array is necessary.
  let archiveStart ← IO.monoMsNow
  let mut archiveCount := 0
  for edition in editions do
    if (← read edition).isSome then archiveCount := archiveCount + 1
  let archiveEnd ← IO.monoMsNow
  unless archiveCount == count && (← calls.get) == 102 + count do
    throw (IO.userError "explicit compact archive does not cover exact domain")
  IO.println s!"fixed_models editions={count} boundaries={boundaries} fixed_trees=1 setup_ms={built-started} cold_two_reads_ms={firstRead-built} warm100_ms={warmed-firstRead} point_realizations=102 unresolved_realizations=0 explicit_archive_realizations={archiveCount} archive_ms={archiveEnd-archiveStart}"

#eval compactFixedScale 32
#eval compactFixedScale 1024
#eval compactFixedScale 8192

/-- Date-only evidence on a day containing an intraday amendment must not
select either reading. Exact clock observations may select both sides. -/
private def compactPreciseBoundary : IO Unit := do
  let some family := syntheticFamily? 2 | throw (IO.userError "family")
  let clock := TemporalValidity.BoundaryClock.legal "synthetic-clock"
  let cut : TemporalValidity.LegalBoundary "synthetic-clock" := .timed 1002 32400 .hour
  let windows : List (WindowEvidence Nat (TemporalValidity.LegalBoundary "synthetic-clock")) :=
    [⟨0, ⟨.corpus "window-index-fixture@0", .date 1000, some (cut,.superseded)⟩, "fixture"⟩,
      ⟨1, ⟨.corpus "window-index-fixture@1", cut, some (.date 1004,.superseded)⟩, "fixture"⟩]
  let original ← match family.reference? 0 with
    | some reference => pure reference
    | none => throw (IO.userError "base reference")
  let base : LegalModel Nat := ⟨{
    source := LawSource.SourceText.inEdition original 1 "1" "甲",
    conclusion := "fixture", scopeNote := "fixture only", methods := [.literal] }, 7⟩
  let tree : ClauseTree ReviewTypeBinding := ClauseTree.writtenToken .NOUN "甲"
  let lookup := family.prepareWindowLookup clock windows
  let scope := QueryScope.from lookup [0,1]
  let index := lookup.windowIndex [0,1]
  let reader := RetainedSource.declaredModelAt? scope (RetainedSource.fromFixedModel scope base tree)
  unless (index.queryAtObservation? reader (.date 1002)).isNone &&
      index.selectionAtObservation (.date 1002) == .incompleteEvidence &&
      (index.queryAtObservation? reader (.timed 1002 28800 .hour)).any
        (·.provision.edition == "amendment-0") &&
      (index.queryAtObservation? reader cut).any (·.provision.edition == "amendment-1") do
    throw (IO.userError "ambiguous date or exact time selected the wrong fixed printing")
  IO.println "fixed precise boundary: date-only unresolved, both exact clock observations selected"
#eval compactPreciseBoundary
