import Basis63
import Index63
import Search63
/-!
Construct an executable decoder from the confirmed raw fields. Filling a
field is permitted only after the actual domain and support test have passed.
Omitted fields are for evaluating the projection, never asserted as facts.
-/
namespace Circuit63
open Cards63 Merits63 Boundary63 Plan63 Tokens63 Source63 Index63

def listOf (l : Bool) : List Scheme :=
  [false,true].flatMap fun u =>
    [⟨u,.substance⟩,⟨u,.parallel⟩] ++ if l then [⟨u,.channel⟩] else []
theorem listed (l : Bool) (r : Scheme) : Menu l r ↔ r ∈ listOf l := by
  rcases r with ⟨u,v⟩
  unfold Menu
  cases l <;> cases u <;> cases v <;> decide

def pinnedSites (src : Corpus Doc) (l : Bool) :=
  ∀ r, Menu l r → ∀ g, ∀ m ∈ consulted r g, Fits src m
theorem present (l : Bool) : pinnedSites sheet l :=
  fun r _ g => (precise r g _).mp (pinned r g)

def execute (src : Corpus Doc) (x : Facts) (r : Scheme) : Option Pair := do
  let f ← extract src r .configure
  let g ← extract src r .block
  return (result f x, result g x)
theorem kernel {src l r} (h : pinnedSites src l) (m : Menu l r) (x) :
    execute src x r = some (joint x r) := by
  have t (g) := (precise r g src).mpr (h r m g)
  simp [execute,t,preserved,joint]
def compute (src : Corpus Doc) (l : Bool) (x : Facts) (y : Pair) : Bool :=
  (listOf l).any fun r => execute src x r == some y
theorem computes {src l} (h : pinnedSites src l) (x y) :
    compute src l x y = true ↔ May x (Menu l) y := by
  rw [compute,List.any_eq_true]
  constructor
  · rintro ⟨r,m,t⟩
    have q := (listed _ _).mpr m
    rw [kernel h q] at t
    exact ⟨r,q,Option.some.inj (eq_of_beq t)⟩
  · rintro ⟨r,m,rfl⟩
    exact ⟨r,(listed _ _).mp m,by simp [kernel h m]⟩

def observe (t : List Fact) (x : Facts) := t.map x
def readKey : List Fact → List Bool → Fact → Bool
  | i::t,b::r,k => if i = k then b else readKey t r k
  | _,_,_ => false

theorem readBack (t : List Fact) (x : Facts) (k) (m : k ∈ t) :
    readKey t (observe t x) k = x k := by
  induction t with
  | nil => contradiction
  | cons i t ih =>
    rw [observe,List.map_cons,readKey]
    split
    next h => rw [h]
    next h => exact ih ((List.mem_cons.mp m).resolve_left (Ne.symm h))

def restore (t : List Fact) (bs : List Bool) (k : Fact) : Bool :=
  if k ∈ t then readKey t bs k
  else if k = .near then readKey t bs .shownNear else false

theorem retained (t x) : Essential63.Agree t x (restore t (observe t x)) := by
  intro i m
  simp [restore,m,readBack]

theorem viable {s l t x} (c : Spectrum63.catalogue s l ⊆ t) (u : D s x) :
    D s (restore t (observe t x)) := by
  have pa : Fact.active ∈ t := c (by cases s <;> cases l <;> decide)
  have pd : Fact.defect ∈ t := c (by cases s <;> cases l <;> decide)
  have pm : Fact.shownNear ∈ t := c (by cases s <;> cases l <;> decide)
  have pj : Fact.shownDefect ∈ t := c (by cases s <;> cases l <;> decide)
  have r := retained t x
  constructor
  · intro h
    rw [← r _ pa]
    apply u.1
    by_cases q : Fact.through ∈ t
    · exact (r _ q).trans h
    · simp [restore,q] at h
  · intro hs
    obtain ⟨m,n⟩ := u.2 hs
    rw [← r _ pm,← r _ pj,← r _ pd]
    refine ⟨?_,n⟩
    intro b
    by_cases q : Fact.near ∈ t
    · exact (r _ q).symm.trans (m b)
    · simp [restore,q,readBack _ x _ pm,b]

def decoder (src : Corpus Doc) (l : Bool) (t : List Fact) (bs : List Bool) (y : Pair) :=
  compute src l (restore t bs) y

theorem reconstruct {src s l t x} (sited : pinnedSites src l)
    (c : Spectrum63.catalogue s l ⊆ t) (u : D s x) (y) :
    decoder src l t (observe t x) y = true ↔ May x (Menu l) y := by
  rw [decoder,computes sited]
  have ok := viable c u
  have eq := (Spectrum63.tight s l t).1.mpr c x _ u ok (retained t x)
  change feasible x l = feasible (restore t (observe t x)) l at eq
  rw [← envelope ok.1,← envelope u.1,← eq]

end Circuit63
