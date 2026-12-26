import CaseA06

namespace A06
open Joint637 S7 S7.Finite

/-- This is the engineering test: every member of one entire old row
    belongs to the target row or has an independently evidenced exit. -/
def inferred (a : Bank) (retired r : Row) : Bool :=
  a.any fun q => within q (r ++ retired)

def clearOf (p retired : Row) := ∀ i ∈ p, i ∉ retired

theorem inheritedHit (a : Bank) (retired p r : Row)
    (priorPass : check a p = true) (clear : clearOf p retired)
    (justified : inferred a retired r = true) : marked p r = true := by
  obtain ⟨q,h,s⟩ := List.any_eq_true.mp justified
  obtain ⟨i,mem,x⟩ := (checked a p).mp priorPass (holds q) ⟨q,h,rfl⟩
  have t := (S7.Finite.sub q (r ++ retired)).mp s i x
  exact (found p r).mpr ⟨i,mem,(List.mem_append.mp t).resolve_right (clear i mem)⟩

/-- Preserve the actual list of failed obligations, including all tags,
    their order and multiplicity. A mere equivalence of pass bits is weaker. -/
def pending {Tag : Type} (project : Tag → Row) (p : Row) (xs : List Tag) :=
  xs.filter fun x => !(marked p (project x))

def retain {Tag : Type} (project : Tag → Row) (a : Bank) (retired : Row) (xs : List Tag) :=
  xs.filter fun x => !(inferred a retired (project x))

theorem sameFailures {Tag : Type} (project : Tag → Row)
    (a : Bank) (retired p : Row) (xs : List Tag)
    (priorPass : check a p = true) (clear : clearOf p retired) :
    pending project p (retain project a retired xs) = pending project p xs := by
  unfold pending retain
  rw [List.filter_filter]
  apply List.filter_congr
  intro t _
  cases h : inferred a retired (project t) with
  | false => simp
  | true => simp [inheritedHit a retired p _ priorPass clear h]

structure Challenge where
  state : String
  fault : Row
  choices : Row
  deriving DecidableEq

def target : List Challenge :=
  a06.bad.flatMap fun r => (masks a06).map fun f => ⟨r,f,blockers a06 r f⟩

def dead (head : Ledger) (t : Option Token) : Row :=
  if live head t then ["n"] else []
def probes (head : Ledger) (t : Option Token) :=
  retain Challenge.choices oldBank (dead head t) target
def permitted (head : Ledger) (t : Option Token) : Row := inventory tight wide head t

theorem names (p : Row) (h : Ledger) (t : Option Token)
    (hp : within p (permitted h t) = true) : clearOf p (dead h t) := by
  intro i hi
  have m := (S7.Finite.sub _ _).mp hp i hi
  unfold permitted inventory at m
  unfold dead
  cases yes : live h t with
  | false => simp
  | true =>
    simp [yes] at m
    intro k
    have e : i = "n" := by simpa using k
    subst i
    exact (show ¬holds tight "n" by unfold holds; decide) m

theorem exactDiagnostics (h : Ledger) (t : Option Token) (p : Row)
    (old : check oldBank p = true) (hp : within p (permitted h t) = true) :
    pending Challenge.choices p (probes h t) = pending Challenge.choices p target :=
  sameFailures _ _ _ _ _ old (names p h t hp)

/-- This identity is specific to A05/A06. On a bank containing a dominated
    new row the Boolean minimum need not reproduce the diagnostic trace. -/
theorem operational (h : Ledger) (t : Option Token) :
    (probes h t).map Challenge.choices = residual oldBank newBank (permitted h t) ∧
    probes h t =
      if live h t then [] else [⟨"1",["i"],["transcript"]⟩] := by
  unfold probes dead permitted inventory
  cases live h t <;> decide

theorem minimalProbes (h : Ledger) (t : Option Token) :
    Scope.least (bank oldBank) (bank newBank)
      (bank ((probes h t).map Challenge.choices)) (holds (permitted h t)) := by
  rw [(operational h t).1]
  apply Scope.executableLeast
  unfold permitted inventory
  split
  · exact fitsSmall
  · exact fitsBig

/-- Cost here is the number of row queries per old pass, with a single
    preselected subset of actual target rows. This is not a time bound. -/
theorem minimumCount (h : Ledger) (t : Option Token) (z : Bank)
    (part : Scope.rowsIn (bank z) (bank newBank))
    (ok : Scope.good (bank oldBank) (bank newBank) (bank z) (holds (permitted h t))) :
    (probes h t).length ≤ z.length := by
  have mem := (minimalProbes h t).2.2 (bank z) part ok
  rw [(operational h t).2] at mem ⊢
  cases hv : live h t with
  | false =>
    rw [hv] at mem
    cases z with
    | nil =>
      obtain ⟨q,m,_⟩ := mem (holds ["transcript"]) ⟨_,List.mem_cons_self,rfl⟩
      cases m
    | cons => simp
  | true => simp

def winner1 : Row := ["original","transcript"]
def winner2 : Row := ["mention","original","transcript"]
def priorWinners : Bank := [winner1,winner2]

theorem fixedWinners : ∀ p ∈ priorWinners, check oldBank p = true ∧ check newBank p = true ∧
    within p tight = true ∧ fee a05 p = 3 ∧ fee a06 p = 3 := by decide

/-- The label of a failed obligation must name the same joint fault. -/
theorem failReason (h : Ledger) (t : Option Token)
    (missing : live h t = false) :
    pending Challenge.choices ["n","original"] (probes h t) =
       [⟨"1",["i"],["transcript"]⟩] := by
  rw [(operational h t).2,missing]
  decide

end A06
