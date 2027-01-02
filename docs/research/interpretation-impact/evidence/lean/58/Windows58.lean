import Scan58
import Trace58
namespace Windows58
open Scan58 Trace58
variable {U V I : Type}
abbrev Window (U : Type) := Nat × List U

-- A dictionary-free fallback. Repeated substrings keep their distinct locations.
def windows (t : List U) : List (Window U) :=
  (List.range t.length).flatMap fun i =>
    (List.range (t.length - i)).map fun j => (i,(t.drop i).take (j+1))

theorem allWindows {t w : List U} {i : Nat} :
    (i,w) ∈ windows t ↔ w ≠ [] ∧ Occurs t i w := by
  rw [windows,List.mem_flatMap]
  constructor
  · rintro ⟨k,_,m⟩
    obtain ⟨j,r,h⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    have le : j+1 ≤ (t.drop k).length := by
      rw [List.length_drop]
      exact Nat.succ_le_of_lt (List.mem_range.mp r)
    constructor
    · have hlen : ((t.drop k).take (j+1)).length = j+1 := by
        rw [List.length_take,Nat.min_eq_left le]
      intro e
      simp [e] at hlen
    · refine ⟨t.take k, (t.drop k).drop (j+1), ?_,?_⟩
      · rw [List.length_drop] at le
        rw [List.length_take,Nat.min_eq_left (by omega)]
      · rw [List.take_append_drop,List.take_append_drop]
  · rintro ⟨hn,oc⟩
    have b := span hn oc
    refine ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
    refine ⟨w.length-1,List.mem_range.mpr (by omega),?_⟩
    obtain ⟨l,r,hi,ht⟩ := oc
    have pos : w.length-1+1 = w.length := by omega
    rw [pos,ht,← hi,List.drop_left,List.take_left]

theorem subscan [DecidableEq U] {t w : List U} {i : Nat} {d : List (List U)} :
    (i,w) ∈ scan t d ↔ w ∈ d ∧ (i,w) ∈ windows t := by
  rw [scan_iff,allWindows]

-- No selected nonempty phrase may be discarded merely because the dictionary was silent.
structure Part (V U I : Type) where
  id : V
  body : List U
  links : List V
  unresolved : List I

variable [DecidableEq V]
def row (p : Part V U I) : Row V (Window U) I :=
  ⟨p.id,p.links,windows p.body,p.unresolved⟩

def refer (d : List (Part V U I)) := arcs (d.map row)
def inventory (d : List (Part V U I)) (s : V) := extract (d.map row) s
def At (d : List (Part V U I)) (s x : V) (i : Nat) (w : List U) :=
  Path (refer d) s x ∧ w ≠ [] ∧ ∃ p ∈ d, p.id = x ∧ Occurs p.body i w

theorem inventoryIff {d : List (Part V U I)} {s x : V} {i : Nat} {w : List U} :
    (x,Need.atom (i,w)) ∈ inventory d s ↔ At d s x i w := by
  rw [inventory,exactNeeds]
  constructor
  · rintro ⟨h,r,m,e,mc⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    obtain ⟨hn,ho⟩ := allWindows.mp mc
    exact ⟨h,hn,p,hp,e,ho⟩
  · rintro ⟨h,hn,p,hp,e,ho⟩
    exact ⟨h,row p,List.mem_map.mpr ⟨p,hp,rfl⟩,e,allWindows.mpr ⟨hn,ho⟩⟩

theorem unresolvedIff {d : List (Part V U I)} {s x : V} {site : I} :
    (x,Need.resolve site) ∈ inventory d s ↔
      Path (refer d) s x ∧ ∃ p ∈ d, p.id = x ∧ site ∈ p.unresolved := by
  rw [inventory,exactNeeds]
  constructor
  · rintro ⟨h,r,m,e,mc⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    exact ⟨h,p,hp,e,mc⟩
  · rintro ⟨h,p,hp,e,mc⟩
    exact ⟨h,row p,List.mem_map.mpr ⟨p,hp,rfl⟩,e,mc⟩

theorem absentIff {d : List (Part V U I)} {s x : V} :
    (x,Need.supply) ∈ inventory d s ↔ Path (refer d) s x ∧ ∀ p ∈ d, p.id ≠ x := by
  rw [inventory,exactNeeds]
  simp [Owes,Trace58.keys,refer,Function.comp_def,row]

theorem fromDictionary [DecidableEq U] {d : List (Part V U I)} {s x : V}
    {i : Nat} {w : List U} {p : Part V U I} {words : List (List U)}
    (path : Path (refer d) s x) (m : p ∈ d) (idp : p.id = x) (hit : (i,w) ∈ scan p.body words) :
    (x,Need.atom (i,w)) ∈ inventory d s := by
  have hw := (subscan.mp hit).2
  obtain ⟨hn,ho⟩ := allWindows.mp hw
  exact inventoryIff.mpr ⟨path,hn,p,m,idp,ho⟩

-- Compression that loses an occurrence cannot be universal over all interpretations.
theorem dropBlind {T : Type} [DecidableEq T] (selected : List T) (t : T)
    (miss : t ∉ selected) :
    ∃ f g : T → Bool, (∀ a ∈ selected, f a = g a) ∧ f t ≠ g t := by
  refine ⟨fun _ => false, fun a => decide (a = t),?_,by simp⟩
  intro a ha
  have ne : a ≠ t := fun e => miss (e ▸ ha)
  simp [ne]
end Windows58
#print axioms Windows58.allWindows
#print axioms Windows58.subscan
#print axioms Windows58.inventoryIff
#print axioms Windows58.unresolvedIff
#print axioms Windows58.absentIff
#print axioms Windows58.fromDictionary
#print axioms Windows58.dropBlind
