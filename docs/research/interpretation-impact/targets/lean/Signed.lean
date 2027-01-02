import Forest
import Cover

namespace Signed
open Forest35
variable {K Q C : Type}

/-- Status of a question, polarity of requested content, and quoted/historical scope. -/
structure Frame where
  active : Bool := true
  negative : Bool := false
  current : Bool := true
  deriving DecidableEq, Repr

inductive Op where
  | keep | outer | inner | history
  deriving DecidableEq, Repr

def step (op : Op) (f : Frame) : Frame :=
  match op with
  | .keep => f
  | .outer => {f with active := !f.active}
  | .inner => {f with negative := !f.negative}
  | .history => {f with current := false}

abbrev Goal (Q : Type) := Q × Bool
structure Reading (K Q : Type) where
  obj : K → Option Q
  op : K → Op

def leaf (f : Frame) (q : Option Q) : List (Goal Q) :=
  if f.active && f.current then q.toList.map (fun x => (x,f.negative)) else []

/-- A structural generation pass. A fork combines independently scoped branches.
    Inner negation is a change in requested direction on all leaves under its binder. -/
def generate (r : Reading K Q) : Tree K → Frame → List (Goal Q)
  | .leaf k, f => leaf f (r.obj k)
  | .front k t, f | .back k t, f => generate r t (step (r.op k) f)
  | .fork _ a b, f => generate r a f ++ generate r b f

/-- Independent specification by choosing a single root-to-leaf path. -/
inductive Trace (r : Reading K Q) : Tree K → Frame → Goal Q → Prop where
  | atObj {k f q} (obj : r.obj k = some q) (on : f.active = true) (now : f.current = true) :
      Trace r (.leaf k) f (q,f.negative)
  | pre {k t f g} (path : Trace r t (step (r.op k) f) g) : Trace r (.front k t) f g
  | post {k t f g} (path : Trace r t (step (r.op k) f) g) : Trace r (.back k t) f g
  | left {k a b f g} (path : Trace r a f g) : Trace r (.fork k a b) f g
  | right {k a b f g} (path : Trace r b f g) : Trace r (.fork k a b) f g

theorem path_iff (r : Reading K Q) (t : Tree K) (f : Frame) (g : Goal Q) :
    g ∈ generate r t f ↔ Trace r t f g := by
  constructor
  · induction t generalizing f with
    | leaf k =>
      cases f with
      | mk a n c =>
        cases h : r.obj k <;> cases a <;> cases c <;> simp [generate,leaf,h]
        rintro rfl
        exact .atObj h rfl rfl
    | front k x ih => exact fun m => .pre (ih _ m)
    | back k x ih => exact fun m => .post (ih _ m)
    | fork k a b ha hb =>
      intro m
      exact (List.mem_append.mp m).elim (fun h => .left (ha f h)) (fun h => .right (hb f h))
  · intro h
    induction h with
    | atObj e a c => simp [generate,leaf,e,a,c]
    | pre _ ih => exact ih
    | post _ ih => exact ih
    | left _ ih => exact List.mem_append.mpr (.inl ih)
    | right _ ih => exact List.mem_append.mpr (.inr ih)

def books [DecidableEq C] (d : List (Tok K)) (word : Tok K → List C)
    (ok : Tree K → Bool) (r : Reading K Q) (s : List C) :=
  ((forest d word s).filter ok).map (fun t => generate r t {})

theorem readings [DecidableEq C] (d : List (Tok K)) (word : Tok K → List C)
    (ok : Tree K → Bool) (r : Reading K Q) (s : List C) (gs : List (Goal Q)) :
    gs ∈ books d word ok r s ↔
      ∃ t, licensed d word s t ∧ ok t = true ∧ generate r t {} = gs := by
  simp only [books,List.mem_map,List.mem_filter,exactForest,and_assoc]

theorem source_iff [DecidableEq C] (d : List (Tok K)) (word : Tok K → List C)
    (ok : Tree K → Bool) (r : Reading K Q) (s : List C) (g : Goal Q) :
    (∃ gs ∈ books d word ok r s, g ∈ gs) ↔
      ∃ t, licensed d word s t ∧ ok t = true ∧ Trace r t {} g := by
  constructor
  · rintro ⟨gs,m,i⟩
    obtain ⟨t,l,v,rfl⟩ := (readings ..).mp m
    exact ⟨t,l,v,(path_iff ..).mp i⟩
  · rintro ⟨t,l,v,h⟩
    exact ⟨_,(readings ..).mpr ⟨t,l,v,rfl⟩,(path_iff ..).mpr h⟩

theorem inner_outer (q : Q) :
    leaf (step .outer {}) (some q) = [] ∧
    leaf (step .inner {}) (some q) = [(q,true)] ∧
    leaf (step .inner (step .outer {})) (some q) = [] := by
  exact ⟨rfl,rfl,rfl⟩

theorem commute (f : Frame) :
    step .outer (step .inner f) = step .inner (step .outer f) ∧
    step .inner (step .inner f) = f ∧ step .outer (step .outer f) = f := by
  cases f; simp [step]

theorem history_stays (r : Reading K Q) (t : Tree K) (f : Frame) (h : f.current = false) :
    generate r t f = [] := by
  induction t generalizing f with
  | leaf k => simp [generate,leaf,h]
  | front k x ih | back k x ih =>
    apply ih
    cases e : r.op k <;> simp [step,h]
  | fork k a b ha hb => simp [generate,ha f h,hb f h]

end Signed

#print axioms Signed.path_iff
#print axioms Signed.readings
#print axioms Signed.source_iff
#print axioms Signed.inner_outer
#print axioms Signed.commute
#print axioms Signed.history_stays
