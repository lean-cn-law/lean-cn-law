import Restore59
namespace Address59
open Surface59 Mask59 Share59
def frame (l s r : Txt) (i j : Nat) : Frame :=
  ⟨l.take i,l.drop i,s,r.take (r.length-j),r.drop (r.length-j)⟩
def atCut (l s r : Txt) (f : Frame) :=
  f.pre ++ f.x = l ∧ f.sign = s ∧ f.y ++ f.tailPart = r ∧ f.x ≠ [] ∧ f.y ≠ []
def key (f : Frame) := (f.pre.length,f.tailPart.length)

theorem coordinates (l s r : Txt) (i j : Nat) (hi : i < l.length) (hj : j < r.length) :
    atCut l s r (frame l s r i j) ∧ key (frame l s r i j) = (i,j) := by
  have x : l.drop i ≠ [] := List.length_pos_iff.mp (by rw [List.length_drop]; omega)
  have y : r.take (r.length-j) ≠ [] :=
    List.length_pos_iff.mp (by rw [List.length_take]; omega)
  simp [atCut,frame,key,List.take_append_drop,x,y,Nat.min_eq_left (Nat.le_of_lt hi)]
  all_goals omega

theorem allCoordinates {l s r : Txt} {f : Frame} (m : atCut l s r f) :
    (key f).1 < l.length ∧ (key f).2 < r.length ∧ frame l s r (key f).1 (key f).2 = f := by
  obtain ⟨hl,hs,hr,x,y⟩ := m
  subst l
  subst s
  subst r
  have := List.length_pos_iff.mpr x
  have hh := List.length_pos_iff.mpr y
  simp [key,frame,this,hh]

def rectangle (l s r : Txt) := (List.range l.length).flatMap fun i =>
  (List.range r.length).map fun j => frame l s r i j
theorem rectangleIff (l s r : Txt) (f : Frame) :
    f ∈ rectangle l s r ↔ atCut l s r f := by
  constructor
  · intro h
    obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
    exact (coordinates l s r i j (List.mem_range.mp hi) (List.mem_range.mp hj)).1
  · intro h
    obtain ⟨i,j,e⟩ := allCoordinates h
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr i,
      List.mem_map.mpr ⟨_,List.mem_range.mpr j,e⟩⟩

theorem size (l s r : Txt) : (rectangle l s r).length = l.length * r.length := by
  have h (xs : List Nat) : (xs.flatMap fun i =>
      (List.range r.length).map fun j => frame l s r i j).length = xs.length*r.length := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  exact (h _).trans (by rw [List.length_range])

theorem extracted {l s r : Txt} {ss : List Txt} (ok : s ∈ ss) (n : s ≠ [])
    {f : Frame} (h : atCut l s r f) : f ∈ frames ss (l ++ (s ++ r)) := by
  obtain ⟨e,g,v,x,y⟩ := h
  subst l
  subst r
  subst s
  exact (frameIff _ _ _).mpr ⟨ok,n,x,y,rfl⟩
end Address59
#print axioms Address59.coordinates
#print axioms Address59.allCoordinates
#print axioms Address59.rectangleIff
#print axioms Address59.size
#print axioms Address59.extracted
