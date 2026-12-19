import Ask63
import Pool63
import Concrete63

/-!
Querying which of several correlated readings are licensed. With a fixed fact
row, ask whether an allowed reading belongs to a group described only by
scope/procedure/channel flags. An answer to such a question needs external
support. A missing search result is not a negative answer.
-/
namespace Groups63
open Cards63 Merits63 Boundary63 Ask63 Pool63

inductive Zone where
  | baseLine | modifier | stricter
  deriving DecidableEq, Repr
def group (x : Facts) (l : Bool) (r : Scheme) : Zone :=
  if first x && !r.narrow then .modifier
  else if second x l && get (test x) r then .stricter else .baseLine

def zones (x : Facts) (l : Bool) : List Zone :=
  [.baseLine] ++ (if first x then [.modifier] else []) ++
    (if second x l then [.stricter] else [])

def value (x : Facts) : Zone → Pair
  | .baseLine => joint x ⟨true,.substance⟩
  | .modifier => (false,false)
  | .stricter => (true,true)

theorem member (x l r) : group x l r ∈ zones x l := by
  cases h : first x <;> cases v : second x l <;>
    cases s : r.narrow <;> cases t : get (test x) r <;> simp [zones,group,h,v,s,t]

theorem length (x l) : (zones x l).length = 1 + (ask x l).length := by
  cases h : first x <;> cases v : second x l <;> simp [zones,ask,h,v]

theorem encode {x} (a : allowed x) {l r} (m : Menu l r) :
    joint x r = value x (group x l r) := by
  unfold group
  split
  next h =>
    simp [first] at h
    obtain ⟨⟨b,_⟩,q⟩ := h
    simp [value,joint,output,q,b]
  next h =>
    have e : kind x r.narrow = kind x true := by
      apply same_scope x r ⟨true,.substance⟩
      intro q
      simpa [q] using h
    split
    next t =>
      obtain ⟨j,g⟩ := Bool.and_eq_true _ _ |>.mp t
      obtain ⟨k,w,n⟩ := (Ask63.split x l).mp j
      have k' : get (test x) ⟨false,r.way⟩ = true := by
        cases u : proc x <;> simp [test,u,Ask63.get] at g ⊢ <;> exact g
      have bad : (!proc x || !x .through) = true := by simp; grind
      have d := select x a r.way
      rw [k',w,bad] at d
      simp [joint,output,value,e,k,d]
    next z =>
      have equal : code x l r = code x l ⟨true,.substance⟩ := by
        apply (bits ..).mpr
        refine ⟨?_,?_⟩
        · intro q
          simpa [q] using h
        · intro j
          cases u : proc x <;> simp [j,Ask63.get,test,u] at z ⊢ <;> grind
      exact sufficient a m (base l true) equal

theorem realised {x} (a : allowed x) (l) (q : Zone) (h : q ∈ zones x l) :
    May x (Menu l) (value x q) := by
  cases q with
  | baseLine => exact ⟨_,base l true,rfl⟩
  | modifier =>
    simp [zones] at h
    apply (off x l).mpr
    cases t : first x
    · simp [t] at h
    · exact (show kind x false = false ∧ kind x true = true by simpa [first] using t).1
  | stricter =>
    simp [zones] at h
    apply (blocked a l).mpr
    cases t : second x l
    · simp [t] at h
    · simp [second] at t
      exact ⟨t.1.1,t.2⟩

theorem collisionFree (x l) : ( (zones x l).map (value x)).Nodup := by
  cases p : first x <;> cases q : second x l <;>
    simp [zones,p,q,value,joint,output,consent] <;> simp [first,second] at p q <;> grind

def table (x l) (i : Fin (zones x l).length) := value x ((zones x l).get i)

theorem nodup_indices {α : Type} {s : List α} (d : s.Nodup)
    (i j : Nat) (u : i < s.length) (v : j < s.length)
    (h : s[i] = s[j]) : i = j := by
  induction s generalizing i j with
  | nil => simp at u
  | cons a t ih =>
    obtain ⟨k,g⟩ := List.nodup_cons.mp d
    cases i <;> cases j
    · rfl
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h
      exact False.elim (k (h ▸ List.getElem_mem ..))
    · simp only [List.getElem_cons_zero,List.getElem_cons_succ] at h
      exact False.elim (k (h.symm ▸ List.getElem_mem ..))
    · exact congrArg Nat.succ (ih g _ _ (Nat.lt_of_succ_lt_succ u)
        (Nat.lt_of_succ_lt_succ v) h)

theorem chart {x} (a : allowed x) (l) :
    Chart (Menu l) (joint x) (table x l) := by
  constructor
  · intro i
    exact realised a l _ (List.get_mem ..)
  · intro r m
    obtain ⟨i,t⟩ := List.mem_iff_get.mp (member x l r)
    exact ⟨i,by rw [encode a m];exact congrArg (value x) t⟩
  · intro i j e
    have nd := collisionFree x l
    apply Fin.ext
    refine nodup_indices nd _ _ (by simp) (by simp) ?_
    simpa [table] using e

def licensed {x l} (s : Pool (Menu l)) (q) :=
  ∃ r, s.val r ∧ group x l r = q

theorem queried {x} (a : allowed x) {l} (s : Pool (Menu l)) (g : Pair) :
    out (joint x) s g ↔ ∃ q ∈ zones x l, licensed (x:=x) s q ∧ value x q = g := by
  constructor
  · rintro ⟨r,m,rfl⟩
    exact ⟨_,member x l r,⟨_,m,rfl⟩,(encode a (s.property.2 r m)).symm⟩
  · rintro ⟨q,_,⟨r,m,rfl⟩,rfl⟩
    exact ⟨r,m,encode a (s.property.2 r m)⟩

def costOf (x l) := if (ask x l).length = 0 then 0 else (zones x l).length

theorem optimal {x} (a : allowed x) (l b) :
    Bits54.channel (W:=Pool (Menu l)) (out (joint x)) b ↔ costOf x l ≤ b := by
  unfold costOf
  split
  next h =>
    rw [Pool63.capacity (chart a l),length,h]
    have := Nat.two_pow_pos b
    simpa using Nat.succ_le_of_lt this
  next h => exact Pool63.sharp (chart a l) (by rw [length]; omega)

theorem two_vs_three (l : Bool) (s : Bool) :
    Plan63.D s Concrete63.hidden ∧ (ask Concrete63.hidden l).length = 2 ∧
    costOf Concrete63.hidden l = 3 ∧
    ¬ Bits54.channel (W:=Pool (Menu l)) (out (joint Concrete63.hidden)) 2 ∧
    Bits54.channel (W:=Pool (Menu l)) (out (joint Concrete63.hidden)) 3 := by
  have a : Plan63.D s Concrete63.hidden := by cases s <;> decide
  have e : costOf Concrete63.hidden l = 3 := by cases l <;> decide
  rw [optimal a.1,optimal a.1,e]
  exact ⟨a,by cases l <;> decide,rfl,by decide,by decide⟩
end Groups63
