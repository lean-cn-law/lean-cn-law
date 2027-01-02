import Partial59
namespace Except59
open Surface59 Reading59
structure Split where
  gate : Txt
  payload : Txt
  left : Txt
  right : Txt
  deriving Repr, DecidableEq

def sep := "的，".toList
def dl := "，但".toList
def alt := "或者".toList
def stop := "的除外。".toList
def showText (a : Split) :=
  a.gate ++ (sep ++ (a.payload ++ (dl ++ (a.left ++ (alt ++ (a.right ++ stop))))))
def real (a : Split) := !a.gate.isEmpty && !a.payload.isEmpty &&
   !a.left.isEmpty && !a.right.isEmpty
def options (text : Txt) : List Split :=
  (cuts text sep).flatMap fun f => (cuts f.2 dl).flatMap fun g =>
    (cuts g.2 alt).flatMap fun j =>
      (((cuts j.2 stop).filter fun z => z.2.isEmpty).map
        (fun z => Split.mk f.1 g.1 j.1 z.1)).filter real

theorem exactSplit (text : Txt) (a : Split) :
    a ∈ options text ↔ showText a = text ∧ real a = true := by
  constructor
  · intro hm
    obtain ⟨⟨b,t⟩,m,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨⟨c,u⟩,n,h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨d,v⟩,o,h⟩ := List.mem_flatMap.mp h
    obtain ⟨h,ok⟩ := List.mem_filter.mp h
    obtain ⟨⟨e,w⟩,l,rfl⟩ := List.mem_map.mp h
    obtain ⟨p,hp⟩ := List.mem_filter.mp l
    have e1 := ((splitIff _ _ _ _).mp m).2
    have e2 : t = c ++ (dl ++ u) := ((splitIff _ _ _ _).mp n).2
    have e3 : u = d ++ (alt ++ v) := ((splitIff _ _ _ _).mp o).2
    have e4 : v = e ++ (stop ++ w) := ((splitIff _ _ _ _).mp p).2
    have empty : w = [] := by simpa using hp
    exact ⟨by simp only [showText,e1,e2,e3,e4,empty,List.append_nil],ok⟩
  · rintro ⟨rfl,ok⟩
    refine List.mem_flatMap.mpr ⟨(a.gate,a.payload ++ (dl ++ (a.left ++ (alt ++ (a.right ++ stop))))),
      (splitIff _ _ _ _).mpr ⟨by decide,rfl⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨(a.payload,a.left ++ (alt ++ (a.right ++ stop))),
      (splitIff _ _ _ _).mpr ⟨by decide,rfl⟩,?_⟩
    refine List.mem_flatMap.mpr ⟨(a.left,a.right ++ stop),
      (splitIff _ _ _ _).mpr ⟨by decide,rfl⟩,?_⟩
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(a.right,[]),?_,rfl⟩,ok⟩
    exact List.mem_filter.mpr ⟨(splitIff _ _ _ _).mpr ⟨by decide,by simp⟩,rfl⟩

-- Use a pair of argument positions, not the spellings of the two conditions as a shared key.
def fact (g l r : Bool) : Option Bool → Bool
  | none => g
  | some false => l
  | some true => r
def applies (g l r : Bool) := branch [false,true] false (fact g l r)
theorem meaning (g l r : Bool) :
    applies g l r = true ↔ g = true ∧ l = false ∧ r = false := by
  cases g <;> cases l <;> cases r <;> decide

theorem fromText {a : Split} {text : Txt} (ok : a ∈ options text)
    (keep : List (Option Bool)) :
    showText a = text ∧ real a = true ∧
    (Local58.Depends keep (branch [false,true] false) ↔
      fields [false,true] ⊆ keep) := by
  obtain ⟨m,n⟩ := (exactSplit _ _).mp ok
  exact ⟨m,n,least _ (by decide) _ _⟩

structure File (I : Type) where
  inScope : I → Bool
  collision : I → Bool
  replaced : I → Bool
  offeredAsGround : I → Bool

-- The second coordinate is an independently scoped duty, never suppressed by the first's exception.
def view {I : Type} (x : File I) (i : I) :=
  (applies (x.inScope i) (x.collision i) (x.replaced i),x.offeredAsGround i)
theorem localView {I : Type} (x y : File I) (i : I)
    (g : x.inScope i = y.inScope i) (l : x.collision i = y.collision i)
    (r : x.replaced i = y.replaced i) (p : x.offeredAsGround i = y.offeredAsGround i) :
    view x i = view y i := by simp only [view,g,l,r,p]

def witness (who purpose : Bool) : File Bool :=
  ⟨fun _ => true,fun i => i == who,fun _ => false,fun i => i || purpose⟩
theorem switched :
    (∃ i, (witness true true).collision i = true) ∧
    (∃ i, (witness false true).collision i = true) ∧
    view (witness true true) false = (true,true) ∧
    view (witness false true) false = (false,true) ∧
    view (witness true false) false = (true,false) :=
  ⟨⟨true,rfl⟩,⟨false,rfl⟩,rfl,rfl,rfl⟩
end Except59
#print axioms Except59.exactSplit
#print axioms Except59.meaning
#print axioms Except59.fromText
#print axioms Except59.localView
#print axioms Except59.switched
