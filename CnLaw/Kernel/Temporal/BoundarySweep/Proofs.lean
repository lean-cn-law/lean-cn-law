import CnLaw.Kernel.Temporal.BoundarySweep
import Std.Data.TreeMap.Lemmas
import Init.Omega

namespace CnLaw.TemporalBoundary

theorem applyEvent_lookup (active : Std.TreeMap Nat Value)
    (event : Event Value Time) (key : Nat) :
    (applyEvent active event)[key]? =
      if event.ordinal = key then
        if event.begins then some event.value else none
      else active[key]? := by
  unfold applyEvent
  split <;> simp_all [Std.TreeMap.getElem?_insert, Std.TreeMap.getElem?_erase]

/-- For any ordered prefix of the real sweep, the lookup is determined
by its last event at this row ordinal; other ordinals never change it. -/
theorem foldEvents_lookup (events : List (Event Value Time))
    (active : Std.TreeMap Nat Value) (key : Nat) :
    (events.foldl applyEvent active)[key]? =
      match events.reverse.find? (fun event => event.ordinal == key) with
      | some event => if event.begins then some event.value else none
      | none => active[key]? := by
  induction events generalizing active with
  | nil => simp
  | cons event rest ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.find?_append]
    cases h : rest.reverse.find? (fun event => event.ordinal == key) with
    | some last => simp
    | none =>
      simp [applyEvent_lookup, List.find?_cons]
      by_cases eq : event.ordinal = key <;> simp [eq, BEq.beq]

theorem foldSweep_active [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (events : List (Event Value Time)) (state : SweepState Value Time) :
    (events.foldl sweepStep state).1 = events.foldl applyEvent state.1 := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest ih => simp only [List.foldl_cons, ih, sweepStep]

theorem sweepStep_back [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (event : Event Value Time) (state : SweepState Value Time) :
    (sweepStep state event).2.back? =
      some (event.boundary,applyEvent state.1 event) := by
  simp [sweepStep]

/-- Each actual emitted cut's final snapshot represents its processed
prefix. Equal-cut replacement must preserve the last event's state. -/
theorem prefixSnapshot_lookup [LT Time] [DecidableRel ((· < ·) : Time → Time → Prop)]
    (processed : List (Event Value Time)) (event : Event Value Time)
    (state : SweepState Value Time) (key : Nat) :
    ((sweepStep (processed.foldl sweepStep state) event).2.back?).map
      (fun row => row.2[key]?) =
      some (match (processed ++ [event]).reverse.find? (fun e => e.ordinal == key) with
        | some e => if e.begins then some e.value else none
        | none => state.1[key]?) := by
  rw [sweepStep_back]
  simp only [Option.map_some, foldSweep_active]
  have h := foldEvents_lookup (processed ++ [event]) state.1 key
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
  rw [h]
  generalize (processed ++ [event]).reverse.find? (fun e => e.ordinal == key) = found
  cases found <;> rfl

/-- The prefix at an ordinal contains exactly the actual events at or
before the point. For a unique valid closed window, its last event at
that row key gives the original active-window predicate. -/
theorem closedWindow_lookup (events : List (Event Value Nat))
    (key start stop point : Nat) (value : Value)
    (valid : start ≤ stop)
    (ordered : events.Pairwise fun a b => a.boundary ≤ b.boundary)
    (rowEvents : (events.filter (fun event => event.ordinal == key)).Perm
      [⟨start,key,value,true⟩, ⟨stop+1,key,value,false⟩]) :
    ((events.filter (fun event => event.boundary ≤ point)).foldl applyEvent
      (∅ : Std.TreeMap Nat Value))[key]? =
      if start ≤ point ∧ point ≤ stop then some value else none := by
  have pairs : events.filter (fun event => event.ordinal == key) =
      [⟨start,key,value,true⟩, ⟨stop+1,key,value,false⟩] := by
    apply List.Perm.eq_of_pairwise (le := fun a b => a.boundary ≤ b.boundary) _ (ordered.filter _) _ rowEvents
    · intro a b ha hb ab ba
      have ha' := rowEvents.mem_iff.mp ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha' hb
      rcases ha' with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all <;> omega
    · simp [List.pairwise_cons]
      omega
  rw [foldEvents_lookup, ← List.getLast?_filter]
  rw [List.filter_filter]
  rw [show (fun (event : Event Value Nat) => event.ordinal == key && (event.boundary ≤ point)) =
      (fun event => (event.boundary ≤ point) && event.ordinal == key) from
    funext fun event => Bool.and_comm ..]
  rw [← List.filter_filter, pairs]
  by_cases hstart : start ≤ point <;> by_cases hstop : stop + 1 ≤ point
  · simp [hstart,hstop]
    omega
  · simp [hstart,hstop]
    omega
  · omega
  · simp [hstart,hstop]

/-- Binary search selects the exact cut count whenever the actual
snapshot array has its monotone true-prefix boundary. -/
theorem upperBound_exact (boundaries : Boundaries Value Time)
    (atOrBefore : Time → Bool) (cut fuel lo hi : Nat)
    (bounded : hi ≤ boundaries.size)
    (lower : lo ≤ cut) (upper : cut ≤ hi)
    (enough : hi-lo ≤ fuel)
    (prefixAt : ∀ i row, boundaries[i]? = some row →
      atOrBefore row.1 = decide (i < cut)) :
    upperBound boundaries atOrBefore fuel lo hi = cut := by
  induction fuel generalizing lo hi with
  | zero =>
    have e : lo = cut := by omega
    simp [upperBound,e]
  | succ fuel ih =>
    by_cases stop : lo ≥ hi
    · have e : lo = cut := by omega
      rw [upperBound, ite_eq_left stop]
      exact e
    · have midBound : lo + (hi-lo)/2 < boundaries.size := by omega
      rw [upperBound]
      rw [ite_eq_right stop]
      dsimp only
      rw [Array.getElem?_eq_getElem midBound]
      simp only
      rw [prefixAt _ _ (Array.getElem?_eq_getElem midBound)]
      by_cases before : lo + (hi-lo)/2 < cut
      · simp [before]
        apply ih <;> omega
      · simp [before]
        apply ih <;> omega

private def lastAt (boundaries : Boundaries Value Nat) (point : Nat) :
    Std.TreeMap Nat Value :=
  (((boundaries.toList.filter (fun row => row.1 ≤ point)).getLast?).map Prod.snd).getD ∅

private theorem sweepStep_lastAt (state : SweepState Value Nat) (event : Event Value Nat)
    (point : Nat)
    (prior : ∀ row ∈ state.2.toList, row.1 ≤ event.boundary) :
    lastAt (sweepStep state event).2 point =
      if event.boundary ≤ point then applyEvent state.1 event else lastAt state.2 point := by
  unfold sweepStep lastAt
  rw [Array.toList_push]
  rw [← Array.getLast?_toList]
  cases last : state.2.toList.getLast? with
  | none =>
    have empty : state.2.toList = [] := List.getLast?_eq_none_iff.mp last
    simp [empty]
    split <;> simp_all
  | some row =>
    obtain ⟨earlier, eq⟩ := List.getLast?_eq_some_iff.mp last
    have le : row.1 ≤ event.boundary := prior row (by simp [eq])
    by_cases same : row.1 = event.boundary
    · have notlt : ¬row.1 < event.boundary := by omega
      have notgt : ¬event.boundary < row.1 := by omega
      simp [Array.toList_pop,eq,List.filter_append,same]
      split <;> simp_all
    · have lt : row.1 < event.boundary := by omega
      simp [lt,eq,List.filter_append]
      split <;> simp_all

private theorem sweepStep_geometry (state : SweepState Value Nat) (event : Event Value Nat)
    (ordered : state.2.toList.Pairwise fun a b => a.1 < b.1)
    (prior : ∀ row ∈ state.2.toList, row.1 ≤ event.boundary) :
    (sweepStep state event).2.toList.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ row ∈ (sweepStep state event).2.toList, row.1 ≤ event.boundary := by
  unfold sweepStep
  rw [Array.toList_push, ← Array.getLast?_toList]
  cases last : state.2.toList.getLast? with
  | none =>
    have empty : state.2.toList = [] := List.getLast?_eq_none_iff.mp last
    simp [empty]
  | some row =>
    obtain ⟨earlier, eq⟩ := List.getLast?_eq_some_iff.mp last
    have le : row.1 ≤ event.boundary := prior row (by simp [eq])
    rw [eq,List.pairwise_append] at ordered
    by_cases same : row.1 = event.boundary
    · simp only [Option.any_some, same, Nat.lt_irrefl, decide_false, Bool.not_false,
        Bool.and_self, ite_true, Array.toList_pop, eq, List.dropLast_append_cons,
        List.dropLast_singleton, List.append_nil]
      constructor
      · apply List.pairwise_append.mpr
        refine ⟨ordered.1, by simp, ?_⟩
        intro a ha b hb
        have hb' : b = (event.boundary,applyEvent state.1 event) := by simpa using hb
        subst b
        have h := ordered.2.2 a ha row (by simp)
        simp only
        omega
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · have h := ordered.2.2 a ha row (by simp)
          omega
        · have ha' : a = (event.boundary,applyEvent state.1 event) := by simpa using ha
          subst a
          exact Nat.le_refl _
    · have lt : row.1 < event.boundary := by omega
      simp only [Option.any_some, decide_eq_true lt, Bool.not_true,
        Bool.false_and, Bool.false_eq_true, ite_false, eq]
      constructor
      · apply List.pairwise_append.mpr
        refine ⟨List.pairwise_append.mpr ordered, by simp, ?_⟩
        intro a ha b hb
        have hb' : b = (event.boundary,applyEvent state.1 event) := by simpa using hb
        subst b
        rcases List.mem_append.mp ha with ha | ha
        · have h := ordered.2.2 a ha row (by simp)
          simp only
          omega
        · have ha' : a = row := by simpa using ha
          subst a
          exact lt
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact prior a (by rw [eq]; exact ha)
        · have ha' : a = (event.boundary,applyEvent state.1 event) := by simpa using ha
          subst a
          exact Nat.le_refl _

private theorem foldSweep_geometry (events : List (Event Value Nat)) (state : SweepState Value Nat)
    (ordered : events.Pairwise fun a b => a.boundary ≤ b.boundary)
    (sorted : state.2.toList.Pairwise fun a b => a.1 < b.1)
    (prior : ∀ row ∈ state.2.toList, ∀ e ∈ events, row.1 ≤ e.boundary) :
    (events.foldl sweepStep state).2.toList.Pairwise fun a b => a.1 < b.1 := by
  induction events generalizing state with
  | nil => exact sorted
  | cons event rest ih =>
    rw [List.foldl_cons]
    rw [List.pairwise_cons] at ordered
    obtain ⟨nextSorted,nextBound⟩ := sweepStep_geometry state event sorted
      (fun row hr => prior row hr event (by simp))
    apply ih (sweepStep state event) ordered.2 nextSorted
    intro row hr e he
    exact Nat.le_trans (nextBound row hr) (ordered.1 e he)

private theorem foldSweep_lastAt (events : List (Event Value Nat)) (state : SweepState Value Nat)
    (point : Nat)
    (ordered : events.Pairwise fun a b => a.boundary ≤ b.boundary)
    (sorted : state.2.toList.Pairwise fun a b => a.1 < b.1)
    (prior : ∀ row ∈ state.2.toList, ∀ e ∈ events, row.1 ≤ e.boundary) :
    lastAt (events.foldl sweepStep state).2 point =
      let chosen := events.filter (fun e => e.boundary ≤ point)
      if chosen.isEmpty then lastAt state.2 point else chosen.foldl applyEvent state.1 := by
  induction events generalizing state with
  | nil => rfl
  | cons event rest ih =>
    rw [List.foldl_cons]
    rw [List.pairwise_cons] at ordered
    have prev := fun row hr => prior row hr event (by simp)
    obtain ⟨nextSorted,nextBound⟩ := sweepStep_geometry state event sorted prev
    rw [ih (sweepStep state event) ordered.2 nextSorted
      (fun row hr e he => Nat.le_trans (nextBound row hr) (ordered.1 e he))]
    rw [sweepStep_lastAt state event point prev]
    by_cases active : event.boundary ≤ point
    · simp [active,sweepStep]
      intro noneActive
      have empty : rest.filter (fun e => e.boundary ≤ point) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp [show ¬e.boundary ≤ point from by have h := noneActive e he; omega]
      rw [empty]
      rfl
    · have absent : rest.filter (fun e => e.boundary ≤ point) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        have h := ordered.1 e he
        simp
        omega
      simp [active,absent]

private theorem sortedCut {rows : List (Nat × Std.TreeMap Nat Value)}
    (ordered : rows.Pairwise fun a b => a.1 < b.1) (point : Nat) :
    let count := (rows.filter (fun row => row.1 ≤ point)).length
    (∀ i row, rows[i]? = some row → (row.1 ≤ point ↔ i < count)) ∧
    (rows.filter (fun row => row.1 ≤ point)).getLast? =
      if count = 0 then none else rows[count-1]? := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    rw [List.pairwise_cons] at ordered
    have ih := ih ordered.2
    by_cases active : row.1 ≤ point
    · simp only [List.filter_cons, decide_eq_true active, ite_true, List.length_cons]
      constructor
      · intro i r located
        cases i with
        | zero =>
          simp at located
          subst r
          simp [active]
        | succ i =>
          simpa using ih.1 i r located
      · cases filtered : rest.filter (fun row => row.1 ≤ point) with
        | nil => simp
        | cons next tail =>
          have h := ih.2
          rw [filtered] at h
          simp at h
          simp [h]
    · have absent : rest.filter (fun r => r.1 ≤ point) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro r hr
        have h := ordered.1 r hr
        simp
        omega
      simp only [List.filter_cons, decide_eq_false active, Bool.false_eq_true, ite_false, absent, List.length_nil, List.getLast?_nil, ite_true, and_true]
      intro i r located
      cases i with
      | zero =>
        simp at located
        subst r
        simp [active]
      | succ i =>
        have hr : r ∈ rest := List.mem_of_getElem? located
        have h := ordered.1 r hr
        simp
        omega

theorem activeSetAt_eq_fold (events : List (Event Value Nat)) (point : Nat) :
    activeSetAt (sweep events) point =
      ((events.mergeSort (fun a b => !(b.boundary < a.boundary))).filter (fun e => e.boundary ≤ point)).foldl applyEvent ∅ := by
  let orderedEvents := events.mergeSort (fun a b => !(b.boundary < a.boundary))
  have ordered : orderedEvents.Pairwise fun a b => a.boundary ≤ b.boundary := by
    apply List.Pairwise.imp
      (R := fun a b : Event Value Nat => (!(b.boundary < a.boundary)) = true)
    · intro a b h
      simp at h
      omega
    · apply List.pairwise_mergeSort
      · intro a b c ab bc
        simp at *
        omega
      · intro a b
        simp
        omega
  let state : SweepState Value Nat := (∅,#[])
  let snapshots := (orderedEvents.foldl sweepStep state).2
  have sorted := foldSweep_geometry orderedEvents state ordered (by simp [state]) (by simp [state])
  have selected := foldSweep_lastAt orderedEvents state point ordered (by simp [state]) (by simp [state])
  have cut := sortedCut sorted point
  let n := (snapshots.toList.filter (fun row => row.1 ≤ point)).length
  have nBound : n ≤ snapshots.size := by
    change _ ≤ snapshots.toList.length
    exact List.length_filter_le _ _
  have exactSearch : upperBound snapshots (fun boundary => !(point < boundary))
      snapshots.size 0 snapshots.size = n := by
    apply upperBound_exact <;> try omega
    intro i row located
    have h := cut.1 i row (by simpa [snapshots] using located)
    by_cases active : row.1 ≤ point
    · have h' : i < n := h.mp active
      have no : ¬point < row.1 := by omega
      simp [no,h']
    · have no : ¬i < n := fun hi => active (h.mpr hi)
      have lt : point < row.1 := by omega
      simp [lt,no,n]
  change (selectionAt snapshots point).active = _
  unfold selectionAt
  rw [exactSearch]
  have hLast := cut.2
  change (snapshots.toList.filter (fun row => row.1 ≤ point)).getLast? =
    (if n = 0 then none else snapshots.toList[n-1]?) at hLast
  rw [Array.getElem?_toList] at hLast
  have search : ((if n == 0 then none else snapshots[n-1]?).map Prod.snd).getD ∅ =
      lastAt snapshots point := by
    unfold lastAt
    rw [hLast]
    by_cases zero : n = 0 <;> simp [zero]
  dsimp only
  rw [search]
  change lastAt snapshots point = _
  change lastAt snapshots point = _ at selected
  rw [selected]
  change (if _ then _ else _) = _
  split
  · rename_i h
    have empty : (orderedEvents.filter (fun e => e.boundary ≤ point)) = [] := by
      simpa using h
    simp [state,lastAt,empty,orderedEvents]
  · rfl

theorem closedEvents_key (rows : List Value) (bounds : Value → Nat × Nat)
    (base key : Nat) :
    (closedEvents rows bounds base).filter (fun e => e.ordinal == key) =
      if base ≤ key then
        match rows[key-base]? with
        | some value => [⟨(bounds value).1,key,value,true⟩,⟨(bounds value).2+1,key,value,false⟩]
        | none => []
      else [] := by
  induction rows generalizing base with
  | nil => simp [closedEvents]
  | cons value rest ih =>
    rw [closedEvents]
    simp only [List.zipIdx_cons, List.flatMap_cons, List.filter_append]
    change _ ++ (closedEvents rest bounds (base+1)).filter _ = _
    rw [ih]
    by_cases eq : base = key
    · subst key
      simp [show ¬base+1 ≤ base from by omega]
    · by_cases prior : base < key
      · have next : base+1 ≤ key := by omega
        have offset : key-base = (key-(base+1))+1 := by omega
        simp [eq, next, Nat.le_of_lt prior, offset]
      · have outside : ¬base ≤ key := by omega
        have next : ¬base+1 ≤ key := by omega
        simp [eq,outside,next]

theorem closedEvents_activeLookup (rows : List Value) (bounds : Value → Nat × Nat)
    (valid : ∀ value ∈ rows, (bounds value).1 ≤ (bounds value).2) (key point : Nat) :
    (activeSetAt (sweep (closedEvents rows bounds)) point)[key]? =
      (rows[key]?).filter (fun row => (bounds row).1 ≤ point ∧ point ≤ (bounds row).2) := by
  rw [activeSetAt_eq_fold]
  let events := closedEvents rows bounds
  let orderedEvents := events.mergeSort (fun a b => !(b.boundary < a.boundary))
  have ordered : orderedEvents.Pairwise fun a b => a.boundary ≤ b.boundary := by
    apply List.Pairwise.imp
      (R := fun a b : Event Value Nat => (!(b.boundary < a.boundary)) = true)
    · intro a b h
      simp at h
      omega
    · apply List.pairwise_mergeSort
      · intro a b c ab bc
        simp at *
        omega
      · intro a b
        simp
        omega
  have rowPerm := (List.mergeSort_perm events (fun a b => !(b.boundary < a.boundary))).filter
    (fun e => e.ordinal == key)
  have exactRows := closedEvents_key rows bounds 0 key
  simp only [Nat.zero_le, ite_true, Nat.sub_zero] at exactRows
  change (events.filter (fun e => e.ordinal == key)) = _ at exactRows
  rw [exactRows] at rowPerm
  change ((orderedEvents.filter (fun e => e.boundary ≤ point)).foldl applyEvent ∅)[key]? = _
  cases h : rows[key]? with
  | some value =>
    rw [h] at rowPerm
    have v := valid value (List.mem_of_getElem? h)
    rw [closedWindow_lookup orderedEvents key (bounds value).1 (bounds value).2 point value v ordered rowPerm]
    simp [Option.filter]
  | none =>
    rw [h] at rowPerm
    have no := rowPerm.eq_nil
    rw [foldEvents_lookup, ← List.getLast?_filter, List.filter_filter]
    rw [show (fun (e : Event Value Nat) => e.ordinal == key && (e.boundary ≤ point)) =
      (fun e => (e.boundary ≤ point) && e.ordinal == key) from funext fun e => Bool.and_comm ..]
    rw [← List.filter_filter,no]
    simp

private theorem zipIdx_ordered (rows : List Value) (base : Nat) :
    (rows.zipIdx base).Pairwise fun a b => a.2 < b.2 := by
  induction rows generalizing base with
  | nil => simp
  | cons row rest ih =>
    rw [List.zipIdx_cons,List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro x hx
    have h := List.le_snd_of_mem_zipIdx hx
    simp
    omega

private theorem filtered_zipIdx_values (rows : List Value) (predicate : Value → Bool) (base : Nat) :
    ((rows.zipIdx base).filter (fun row => predicate row.1)).map Prod.fst =
      rows.filter predicate := by
  induction rows generalizing base with
  | nil => simp
  | cons row rest ih =>
    rw [List.zipIdx_cons]
    cases h : predicate row <;> simp [h,ih]

/-- Complete representation correctness: actual persistent-map sweep,
binary lookup and ordered traversal return the original filtered rows,
including repeated equal values at different input ordinals. -/
theorem closedEvents_activeList (rows : List Value) (bounds : Value → Nat × Nat)
    (valid : ∀ value ∈ rows, (bounds value).1 ≤ (bounds value).2) (point : Nat) :
    (activeSetAt (sweep (closedEvents rows bounds)) point).toList.map Prod.snd =
      rows.filter (fun row => (bounds row).1 ≤ point ∧ point ≤ (bounds row).2) := by
  let predicate := fun row : Value => decide ((bounds row).1 ≤ point ∧ point ≤ (bounds row).2)
  let active := activeSetAt (sweep (closedEvents rows bounds)) point
  let expected := ((rows.zipIdx).filter (fun row => predicate row.1)).map (fun row => (row.2,row.1))
  have leftSorted : active.toList.Pairwise fun a b => a.1 < b.1 := by
    apply (Std.TreeMap.ordered_keys_toList (t := active)).imp
    intro a b h
    exact Nat.compare_eq_lt.mp h
  have rightSorted : expected.Pairwise fun a b => a.1 < b.1 := by
    exact List.pairwise_map.mpr ((zipIdx_ordered rows 0).filter _)
  have membership : ∀ pair, pair ∈ active.toList ↔ pair ∈ expected := by
    intro pair
    rcases pair with ⟨key,value⟩
    rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
    change _ = some value ↔ _
    rw [closedEvents_activeLookup rows bounds valid key point]
    simp only [expected,List.mem_map,List.mem_filter,Prod.mk.injEq]
    constructor
    · intro found
      cases h : rows[key]? with
      | none => simp [h] at found
      | some row =>
        have h' : predicate row = true ∧ row = value := by
          simpa [h, predicate, Option.filter] using found
        exact ⟨(row,key),⟨List.mk_mem_zipIdx_iff_getElem?.mpr h,h'.1⟩,rfl,h'.2⟩
    · intro ⟨row,⟨located,passes⟩,sameKey,sameValue⟩
      rcases row with ⟨row,index⟩
      simp at sameKey sameValue
      subst key
      subst value
      have h := List.mk_mem_zipIdx_iff_getElem?.mp located
      simpa [h,predicate,Option.filter] using passes
  have leftUnique : active.toList.Nodup := leftSorted.imp (fun h eq => by rw [eq] at h; exact Nat.lt_irrefl _ h)
  have rightUnique : expected.Nodup := rightSorted.imp (fun h eq => by rw [eq] at h; exact Nat.lt_irrefl _ h)
  have perm := (List.perm_ext_iff_of_nodup leftUnique rightUnique).mpr membership
  have same : active.toList = expected := by
    apply List.Perm.eq_of_pairwise (le := fun a b => a.1 ≤ b.1) _
      (leftSorted.imp Nat.le_of_lt) (rightSorted.imp Nat.le_of_lt) perm
    intro a b ha hb ab ba
    have key : a.1 = b.1 := Nat.le_antisymm ab ba
    have h₁ := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp ha
    have h₂ := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp ((membership b).mpr hb)
    rw [key] at h₁
    exact Prod.ext key (Option.some.inj (h₁.symm.trans h₂))
  change active.toList.map Prod.snd = _
  rw [same]
  unfold expected
  rw [List.map_map]
  change ((rows.zipIdx.filter (fun row => predicate row.1)).map Prod.fst) = rows.filter predicate
  exact filtered_zipIdx_values rows predicate 0

end CnLaw.TemporalBoundary
