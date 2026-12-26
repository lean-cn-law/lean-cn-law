import Front60
namespace Ellipsis60
open Surface59
-- Grammar and lexical policy are explicit inputs. Duplicate spellings retain all positions.
abbrev Window := Txt × Txt × Txt
def windows (s start stop : Txt) : List Window :=
  (cuts s start).flatMap fun a => (cuts a.2 stop).map fun b => (a.1,b.1,b.2)
theorem located (s start stop l v r : Txt) :
    (l,v,r) ∈ windows s start stop ↔
      start ≠ [] ∧ stop ≠ [] ∧ s = l ++ (start ++ (v ++ (stop ++ r))) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨x,y⟩,n,e⟩ := List.mem_map.mp h
    simp at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨p,hp⟩ := (splitIff s start a b).mp m
    obtain ⟨q,hq⟩ := (splitIff b stop x y).mp n
    exact ⟨p,q,by rw [hp,hq]⟩
  · rintro ⟨p,q,e⟩
    exact List.mem_flatMap.mpr ⟨(l,v ++ (stop ++ r)),(splitIff _ _ _ _).mpr ⟨p,e⟩,
      List.mem_map.mpr ⟨(v,r),(splitIff _ _ _ _).mpr ⟨q,rfl⟩,rfl⟩⟩

inductive Seg (allow : Txt → Bool) (sep : Txt) : Txt → List Txt → Prop where
  | one {w} : w ≠ [] → allow w = true → Seg allow sep w [w]
  | more {w t xs} : w ≠ [] → allow w = true → sep ≠ [] → Seg allow sep t xs →
        Seg allow sep (w ++ (sep ++ t)) (w :: xs)
variable {allow : Txt → Bool} {sep t : Txt} {xs : List Txt}
def valid (ok : Txt → Bool) (w : Txt) := !w.isEmpty && ok w
theorem check (ok : Txt → Bool) (w : Txt) :
    valid ok w = true ↔ w ≠ [] ∧ ok w = true := by simp [valid]
def scan (ok : Txt → Bool) (sep : Txt) : Nat → Txt → List (List Txt)
  | 0, _ => []
  | f+1, txt =>
    (if valid ok txt then [[txt]] else []) ++
    (cuts txt sep).flatMap fun p =>
      if valid ok p.1 then (scan ok sep f p.2).map (p.1 :: ·) else []
theorem sound (f : Nat) (m : xs ∈ scan allow sep f t) : Seg allow sep t xs := by
  induction f generalizing t xs with
  | zero => simp [scan] at m
  | succ f ih =>
    rw [scan,List.mem_append] at m
    rcases m with one | more
    · split at one
      · rename_i h
        obtain rfl := List.mem_singleton.mp one
        exact .one ((check _ _).mp h).1 ((check _ _).mp h).2
      · simp at one
    · obtain ⟨⟨w,z⟩,mc,k⟩ := List.mem_flatMap.mp more
      obtain ⟨ne,eq⟩ := (splitIff t sep w z).mp mc
      split at k
      · rename_i h
        obtain ⟨l,m,rfl⟩ := List.mem_map.mp k
        obtain ⟨nz,hz⟩ := (check allow w).mp h
        rw [eq]
        exact .more nz hz ne (ih m)
      · simp at k

theorem size (d : Seg allow sep t xs) : xs ≠ [] ∧ xs.length ≤ t.length := by
  induction d with
  | one hm _ => exact ⟨by simp,by have := List.length_pos_iff.mpr hm; simp only [List.length_cons,List.length_nil]; omega⟩
  | more hm _ _ _ ih =>
    have h := List.length_pos_iff.mpr hm
    simp only [List.length_cons,List.length_append]
    exact ⟨by simp,by omega⟩
theorem complete (d : Seg allow sep t xs) (f : Nat) (room : xs.length ≤ f) :
    xs ∈ scan allow sep f t := by
  induction d generalizing f with
  | @one w h a =>
    cases f with
    | zero => simp at room
    | succ f =>
      rw [scan,List.mem_append]
      exact Or.inl (by simp [(check _ _).mpr ⟨h,a⟩])
  | @more w t xs h a n _ ih =>
    cases f with
    | zero => simp at room
    | succ f =>
      rw [scan,List.mem_append]
      refine Or.inr (List.mem_flatMap.mpr ⟨(w,t),(splitIff _ _ _ _).mpr ⟨n,rfl⟩,?_⟩)
      change w :: xs ∈ (if valid allow w then (scan allow sep f t).map (w :: ·) else [])
      rw [ite_eq_left ((check allow w).mpr ⟨h,a⟩)]
      exact List.mem_map.mpr ⟨xs,ih _ (Nat.le_of_succ_le_succ room),rfl⟩
def parts (allow : Txt → Bool) (sep t : Txt) := scan allow sep t.length t
theorem allParts : xs ∈ parts allow sep t ↔ Seg allow sep t xs :=
  ⟨sound _,fun d => complete d _ (size d).2⟩

def generate (ok : Txt → Bool) (start sep stop input : Txt) : List (Window × List Txt) :=
  (windows input start stop).flatMap fun win =>
    (parts ok sep win.2.1).map (win,·)
theorem occurrence (start stop input l r : Txt) :
    ((l,t,r),xs) ∈ generate allow start sep stop input ↔
      start ≠ [] ∧ stop ≠ [] ∧ input = l ++ (start ++ (t ++ (stop ++ r))) ∧ Seg allow sep t xs := by
  constructor
  · intro h
    obtain ⟨z,m,e⟩ := List.mem_flatMap.mp h
    obtain ⟨ys,p,e⟩ := List.mem_map.mp e
    have q := Prod.mk.inj e
    change z = (l,t,r) ∧ ys = xs at q
    obtain ⟨rfl,rfl⟩ := q
    obtain ⟨a,b,g⟩ := (located _ _ _ _ _ _).mp m
    exact ⟨a,b,g,allParts.mp p⟩
  · rintro ⟨a,b,e,d⟩
    exact List.mem_flatMap.mpr ⟨(l,t,r),(located _ _ _ _ _ _).mpr ⟨a,b,e⟩,
      List.mem_map.mpr ⟨xs,allParts.mpr d,rfl⟩⟩
end Ellipsis60

#print axioms Ellipsis60.located
#print axioms Ellipsis60.check
#print axioms Ellipsis60.sound
#print axioms Ellipsis60.size
#print axioms Ellipsis60.complete
#print axioms Ellipsis60.allParts
#print axioms Ellipsis60.occurrence
