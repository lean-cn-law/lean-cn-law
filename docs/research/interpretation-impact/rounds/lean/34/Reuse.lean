namespace Reuse34
open CnLaw.Interpretation
variable {A B C I K Q : Type}

def covers (xs : List (Candidate A)) (ys : List (Candidate B))
    (d t : Nat) (x : A) (y : B) :=
  ∀ c ∈ xs, c.eligibleAt d x →
    ∃ b ∈ ys, b.eligibleAt t y ∧ (c.holds x ↔ b.holds y)
theorem move (xs : List (Candidate A)) (ys : List (Candidate B))
    (d t : Nat) (x : A) (y : B) (p : Prop)
    (f : covers xs ys d t x y) (b : covers ys xs t d y x) :
    ConclusionAt xs d x p → ConclusionAt ys t y p := by
  rintro ⟨⟨c,m,h⟩,k⟩
  obtain ⟨v,u,e,_⟩ := f c m h
  refine ⟨⟨v,u,e⟩,?_⟩
  intro w l a
  obtain ⟨z,i,g,eq⟩ := b w l a
  exact eq.trans (k z i g)
theorem sameAnswer (xs : List (Candidate A)) (ys : List (Candidate B))
    (d t : Nat) (x : A) (y : B)
    (f : covers xs ys d t x y) (b : covers ys xs t d y x) (p : Prop) :
    ConclusionAt xs d x p ↔ ConclusionAt ys t y p :=
  ⟨move xs ys d t x y p f b,move ys xs t d y x p b f⟩
def profile (xs : List (Candidate A)) (d : Nat) (x : A) (k : I → A)
    (c : Candidate A) (i : I) := c ∈ xs ∧ c.eligibleAt d x ∧ c.holds (k i)
def Stable (ok : K → Prop) (left right : K → Q) :=
  ∀ k, ok k → left k = right k
theorem interval {lo d hi : K → Prop} (a : ∀ k, lo k → d k) (b : ∀ k, d k → hi k)
    (l r : K → Q) :
    (Stable hi l r → Stable d l r) ∧ (¬Stable lo l r → ¬Stable d l r) :=
  ⟨fun h k p => h k (b _ p),fun h v => h fun k p => v k (a _ p)⟩
theorem ambiguity (lo hi : K → Prop) (sub : ∀ k, lo k → hi k) (l r : K → Q)
    (s : Stable lo l r) (u : ¬Stable hi l r) :
    ∃ d e : K → Prop, (∀ k, lo k → d k) ∧ (∀ k, d k → hi k) ∧
      (∀ k, lo k → e k) ∧ (∀ k, e k → hi k) ∧ Stable d l r ∧ ¬Stable e l r :=
  ⟨lo,hi,fun _ h => h,sub,sub,fun _ h => h,s,u⟩
def Paired (a : A → I → Q) (b : B → I → Q) :=
  ∀ x, ∃ y, ∀ i, a x i = b y i
theorem compose (a : A → I → Q) (b : B → I → Q) (c : C → I → Q)
    (h : Paired a b) (j : Paired b c) : Paired a c := by
  intro x
  obtain ⟨y,e⟩ := h x
  obtain ⟨z,k⟩ := j y
  exact ⟨z,fun i => (e i).trans (k i)⟩
theorem projection (a : A → I → Q) (b : B → I → Q) (h : Paired a b) :
    ∀ i x, ∃ y, a x i = b y i := by
  intro i x
  obtain ⟨y,p⟩ := h x
  exact ⟨y,p i⟩
def old (x _ : Bool) := x
def next (x i : Bool) := Bool.xor x i
theorem disconnected :
    (∀ i x, ∃ y, old x i = next y i) ∧
    (∀ i y, ∃ x, old x i = next y i) ∧ ¬ Paired old next := by
  refine ⟨fun i x => ⟨Bool.xor x i,?_⟩,fun i y => ⟨next y i,rfl⟩,?_⟩
  · cases x <;> cases i <;> rfl
  · intro h
    obtain ⟨y,e⟩ := h false
    have f := e false
    have g := e true
    cases y <;> contradiction

def doc (title : String) : Candidate Bool :=
  { id := "test", provisionId := "calibration", methods := [],
    basis := ⟨.guidingCase,title,"",none,none,""⟩,status := .admissibleOpen,
    applies := fun _ => True, holds := fun b => b = true }
theorem remains (s t : String) (d : Nat) (x : Bool) :
    covers [doc s] [doc t] d d x x := by
  intro c m _
  rw [List.mem_singleton.mp m]
  exact ⟨doc t,by simp,⟨rfl,rfl,trivial⟩,Iff.rfl⟩
theorem changedOrigin (s t : String) (ne : s ≠ t) (d : Nat) (x : Bool) :
    (∀ p : Prop, ConclusionAt [doc s] d x p ↔ ConclusionAt [doc t] d x p) ∧
    (doc s).basis.sourceTitle ≠ (doc t).basis.sourceTitle :=
  ⟨sameAnswer _ _ _ _ _ _ (remains s t d x) (remains t s d x),ne⟩
theorem compare (x y : Bool) :
    (NodeObservation.compareKnown (some x) (some y) = .sameHere ↔ x = y) ∧
    NodeObservation.compareKnown none (some y) = .unresolved := by
  cases x <;> cases y <;> decide
theorem sharedUnknown :
    (∀ x : Bool, (x && !x) = false) ∧
      NodeObservation.andKnown none none = none := by
  exact ⟨fun x => by cases x <;> rfl,rfl⟩
end Reuse34

#print axioms Reuse34.move
#print axioms Reuse34.sameAnswer
#print axioms Reuse34.interval
#print axioms Reuse34.ambiguity
#print axioms Reuse34.compose
#print axioms Reuse34.projection
#print axioms Reuse34.disconnected
#print axioms Reuse34.remains
#print axioms Reuse34.changedOrigin
#print axioms Reuse34.compare
#print axioms Reuse34.sharedUnknown
