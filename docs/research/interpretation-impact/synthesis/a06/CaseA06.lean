import InputA06

namespace A06
open Joint637 S7 S7.Finite

/-- Domain of this replay. No inherited parents, no gaps, a single fault. -/
def simple (e : Event) : Bool :=
  e.budget == 1 && e.nodes.all (fun n => n.closed && n.parents.isEmpty) &&
  e.claims.all (fun c => e.nodes.any (fun n => n.name == c.source))

def masks (e : Event) : Bank := [] :: e.causes.map fun c => [c]
def active (e : Event) (c : Claim) (f : Row) : Bool :=
  e.nodes.any fun n => n.name == c.source && !marked f n.direct
def blockers (e : Event) (r : String) (f : Row) : Row :=
  (e.claims.filter fun c => active e c f && !(c.permits.contains r)).map Claim.name
def challenges (e : Event) : Bank :=
  e.bad.flatMap fun r => (masks e).map (blockers e r)
def possible (e : Event) (p : Row) (r : String) : Bool :=
  (masks e).any fun f => !(marked p (blockers e r f))
def answers (e : Event) (p : Row) : Row := e.states.filter (possible e p)
def ids (e : Event) : Row := e.claims.map Claim.name
def fee (e : Event) (p : Row) : Nat :=
  ((e.claims.filter fun c => p.contains c.name).map Claim.fee).sum

/-- Both sides use one simultaneous mask for the whole candidate. -/
theorem removeBad (e : Event) (p : Row) :
    check (challenges e) p = true ↔ ∀ r ∈ e.bad, possible e p r = false := by
  simp [check,challenges,possible,List.all_eq_true]

def oldBank := challenges a05
def newBank := challenges a06
def wide := ids a05
def tight := ids a06

theorem frozen :
    simple a05 = true ∧ simple a06 = true ∧
    a06.prev = a05.id ∧ a05.group = a06.group ∧ a05.question = a06.question ∧
    a05.states = a06.states ∧ a05.bad = a06.bad ∧ a05.trigger = a06.trigger ∧
    a05.budget = a06.budget ∧ a05.causes = a06.causes ∧ a05.nodes = a06.nodes ∧
    a06.claims = a05.claims.filter (fun c => c.name != "n") ∧
    wide.Nodup ∧ tight.Nodup ∧ within tight wide = true := by decide

theorem oldRows : oldBank =
    [["n","transcript","original"],["original"],["n","transcript"]] := by decide

theorem newRows : newBank =
    [["transcript","original"],["original"],["transcript"]] := by decide

theorem oldTrue (p : Row) : check oldBank p = true ↔
    "original" ∈ p ∧ ("n" ∈ p ∨ "transcript" ∈ p) := by
  rw [oldRows]
  simp [check,marked]
  grind

theorem newTrue (p : Row) : check newBank p = true ↔
    "original" ∈ p ∧ "transcript" ∈ p := by
  rw [newRows]
  simp [check,marked]
  grind

/-- Row 0 has a concrete common witness even for a subset of the full intake:
    fault i disables p, the only item that objects to row 0. -/
theorem anchor (p : Row) : possible a06 p "0" = true := by
  have n : ["i"] ∈ masks a06 := by decide
  have empty : blockers a06 "0" ["i"] = [] := by decide
  apply List.any_eq_true.mpr
  exact ⟨["i"],n,by rw [empty];rfl⟩

theorem exactImage (p : Row) :
    answers a06 p = (if check newBank p then ["0"] else ["0","1"]) := by
  have r : a06.states = ["0","1"] := by decide
  have bad : check newBank p = true ↔ possible a06 p "1" = false := by
    have d : a06.bad = ["1"] := by decide
    rw [newBank,removeBad,d]
    simp
  unfold answers
  rw [r]
  cases v : check newBank p <;> cases w : possible a06 p "1" <;>
    simp [v,w,anchor] at bad ⊢

theorem insideWhen (u : Row) (h : within tight u = true) :
    Scope.inside (bank newBank) (holds u) := by
  have allFit : newBank.all (fun r => within r tight) = true := by decide
  rintro r ⟨q,m,rfl⟩ i x
  exact (S7.Finite.sub tight u).mp h i
    ((S7.Finite.sub q tight).mp (List.all_eq_true.mp allFit q m) i x)

theorem fitsSmall : Scope.inside (bank newBank) (holds tight) :=
  insideWhen tight (by decide)
theorem fitsBig : Scope.inside (bank newBank) (holds wide) :=
  insideWhen wide (by decide)

theorem plans :
    residual oldBank newBank wide = [["transcript"]] ∧
    residual oldBank newBank tight = [] := by decide

/-- The extra row is necessary exactly when a possible old pass still
    lacks transcript. No assumption of independence between its items. -/
theorem skipCriterion (menu : Row → Prop) :
    (∀ p, menu p → check oldBank p = true → check newBank p = true) ↔
      ¬∃ p, menu p ∧ "original" ∈ p ∧ "n" ∈ p ∧ "transcript" ∉ p := by
  constructor
  · rintro pass ⟨p,h,o,n,no⟩
    exact no ((newTrue p).mp (pass p h ((oldTrue p).mpr ⟨o,Or.inl n⟩))).2
  · intro no p m before
    obtain ⟨o,r⟩ := (oldTrue p).mp before
    apply (newTrue p).mpr
    refine ⟨o,?_⟩
    rcases r with n|t
    · exact Classical.byContradiction fun missing => no ⟨p,m,o,n,missing⟩
    · exact t

/-- If all subsets of the stated upper bound are possible and the target
    rows fit, a skip is safe exactly when n is ruled out. -/
theorem rosterCriterion (u : Row) (h : within tight u = true) :
    (∀ p, within p u = true → check oldBank p = true → check newBank p = true)
      ↔ "n" ∉ u := by
  rw [skipCriterion (fun p => within p u = true)]
  have o := (S7.Finite.sub tight u).mp h "original" (by unfold holds; decide)
  change "original" ∈ u at o
  constructor
  · intro no n
    exact no ⟨["n","original"],by simp [within,n,o],by decide,by decide,by decide⟩
  · rintro no ⟨p,m,_,n,_⟩
    exact no ((S7.Finite.sub p u).mp m "n" n)

theorem requiresTranscript (z : Bank)
    (part : Scope.rowsIn (bank z) (bank newBank))
    (ok : Scope.good (bank oldBank) (bank newBank) (bank z) (holds wide)) :
    (bank z).row (holds ["transcript"]) := by
  apply necessaryRows oldBank newBank wide fitsBig z part ok
  rw [plans.1]
  exact ⟨["transcript"],by simp,rfl⟩

theorem noEmptyAfterRevoke :
    ¬ Scope.good (bank oldBank) (bank newBank) (bank []) (holds wide) := by
  intro valid
  have h := requiresTranscript [] (by rintro _ ⟨q,h,_⟩; cases h) valid
  obtain ⟨q,m,_⟩ := h
  cases m

theorem actualFailure :
    let p : Row := ["n","original"]
    within p wide = true ∧ within p tight = false ∧ check oldBank p = true ∧
    check (residual oldBank newBank tight) p = true ∧ check newBank p = false ∧
    answers a06 p = ["0","1"] ∧ answers a05 p = ["0"] := by decide

end A06
