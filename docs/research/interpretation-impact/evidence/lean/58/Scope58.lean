import Decode58
import Local58
namespace Scope58
open Decode58 Local58
variable {U F H : Type}

-- Controlled fragment. Guards accumulate to the end of one paragraph.
-- Every action observes only guards that appeared strictly before it.
inductive Op (F H : Type) where
  | gate (a : F) (polarity : Bool)
  | give (name : H)
  deriving DecidableEq, Repr
abbrev Row (F H : Type) := H × List (F × Bool)
abbrev Word (U F H : Type) := Entry U (Op F H)

def interpret (w : Env F) : List (Op F H) → List H
  | [] => []
  | .give h :: t => h :: interpret w t
  | .gate f b :: t => if w f = b then interpret w t else []

def add (f : F) (b : Bool) (x : Row F H) : Row F H := (x.1,(f,b)::x.2)
def compile : List (Op F H) → List (Row F H)
  | [] => []
  | .give h :: t => (h,[]) :: compile t
  | .gate f b :: t => (compile t).map (add f b)

def active (w : Env F) (r : Row F H) :=
  if r.2.all (fun e => w e.1 == e.2) then some r.1 else none
def run (w : Env F) (rs : List (Row F H)) : List H := rs.filterMap (active w)

theorem prepend (w : Env F) (rs : List (Row F H)) (f : F) (b : Bool) :
    run w (rs.map (add f b)) = if w f = b then run w rs else [] := by
  induction rs with
  | nil => simp [run]
  | cons r rs ih =>
    unfold run at *
    rw [List.map_cons,List.filterMap_cons,ih]
    by_cases h : w f = b
    · have eq : active w (add f b r) = active w r := by
        have yes : (w (f,b).1 == (f,b).2) = true := by
          change (w f == b) = true
          rw [h]
          cases b <;> rfl
        unfold active
        change (if ((f,b)::r.2).all (fun e => w e.1 == e.2) then some r.1 else none) = _
        rw [List.all_cons,yes,Bool.true_and]
      rw [eq,ite_eq_left h,ite_eq_left h,List.filterMap_cons]
    · have no : active w (add f b r) = none := by simp [h,active,add]
      rw [no,ite_eq_right h,ite_eq_right h]

theorem correct (p : List (Op F H)) (w : Env F) : run w (compile p) = interpret w p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | give h =>
      change h :: run w (compile t) = h :: interpret w t
      rw [ih]
    | gate f b => rw [compile,prepend,ih,interpret]

def conditions : List (Op F H) → List (F × Bool)
  | [] => []
  | .gate a v :: rest => (a,v)::conditions rest
  | .give _ :: rest => conditions rest

theorem before (p : List (Op F H)) (name : H) (gs : List (F × Bool)) :
    (name,gs) ∈ compile p ↔
      ∃ l r, p = l ++ .give name :: r ∧ gs = conditions l := by
  induction p generalizing gs with
  | nil =>
    constructor
    · simp [compile]
    · rintro ⟨l,r,h,_⟩
      cases l <;> simp at h
  | cons a t ih =>
    constructor
    · intro h
      cases a with
      | give u =>
        rcases List.mem_cons.mp h with e|m
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
          exact ⟨[],t,rfl,rfl⟩
        · obtain ⟨l,r,he,f⟩ := (ih _).mp m
          exact ⟨.give u::l,r,by simp [he],f⟩
      | gate f b =>
        obtain ⟨⟨u,v⟩,m,e⟩ := List.mem_map.mp h
        change (u,(f,b)::v) = (name,gs) at e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        obtain ⟨l,r,he,q⟩ := (ih _).mp m
        exact ⟨.gate f b::l,r,by simp [he],by simp [conditions,q]⟩
    · rintro ⟨l,r,e,q⟩
      cases l with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        subst gs
        exact List.mem_cons_self
      | cons x xs =>
        obtain ⟨rfl,he⟩ := List.cons.inj e
        have m := (ih _).mpr ⟨xs,r,he,rfl⟩
        subst gs
        cases a with
        | give u => exact List.mem_cons_of_mem _ m
        | gate f b => exact List.mem_map.mpr ⟨_,m,rfl⟩

abbrev Tagged (H : Type) := Nat × Nat × H
def locate (i : Nat) (e : Word U F H) : Op F (Tagged H) :=
  match e.label with
  | .gate a b => .gate a b
  | .give h => .give (i,i+e.word.length,h)

def mark : Nat → List (Word U F H) → List (Op F (Tagged H))
  | _,[] => []
  | i,x::xs => locate i x :: mark (i+x.word.length) xs

def size (p : List (Word U F H)) := (p.flatMap Entry.word).length

theorem split (l r : List (Word U F H)) (i : Nat) :
    mark i (l ++ r) = mark i l ++ mark (i+size l) r := by
  induction l generalizing i with
  | nil => simp [mark,size]
  | cons a t ih => simp only [List.cons_append,mark,ih,List.flatMap_cons,size,
      List.length_append,Nat.add_assoc]

theorem locateIff (p : List (Word U F H)) (h : Tagged H) (gs : List (F × Bool)) (i : Nat) :
    (h,gs) ∈ compile (mark i p) ↔
    ∃ l e r a, p = l ++ e::r ∧ e.label = Op.give a ∧
      h = (i+size l,i+size l+e.word.length,a) ∧ gs = conditions (mark i l) := by
  constructor
  · induction p generalizing i gs with
    | nil =>
      intro m
      simp [mark,compile] at m
    | cons x xs ih =>
      intro m
      cases lab : x.label with
      | gate f b =>
        simp only [mark,locate,lab,compile] at m
        obtain ⟨⟨u,v⟩,inT,eq⟩ := List.mem_map.mp m
        change (u,(f,b)::v) = (h,gs) at eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨l,e,r,a,ep,j,k,c⟩ := ih _ _ inT
        exact ⟨x::l,e,r,a,by simp [ep],j,by simpa [size,Nat.add_assoc] using k,
          by simp [mark,locate,lab,conditions,c]⟩
      | give name =>
        simp only [mark,locate,lab,compile] at m
        rcases List.mem_cons.mp m with eq|inT
        · obtain ⟨_,_⟩ := Prod.mk.inj eq
          exact ⟨[],x,xs,name,rfl,lab,by simpa [size] using (Prod.mk.inj eq).1,
            (Prod.mk.inj eq).2⟩
        · obtain ⟨l,e,r,a,ep,j,k,c⟩ := ih _ _ inT
          exact ⟨x::l,e,r,a,by simp [ep],j,by simpa [size,Nat.add_assoc] using k,
            by simp [mark,locate,lab,conditions,c]⟩
  · rintro ⟨l,e,r,a,rfl,j,rfl,rfl⟩
    rw [before,split,mark]
    exact ⟨mark i l,mark (i+size l+e.word.length) r,by simp [locate,j],rfl⟩

variable [DecidableEq U]
def read (d : List (Word U F H)) (t : List U) :=
  (parse d t).map (fun p => compile (mark 0 p))

theorem phraseIff (d : List (Word U F H)) (t : List U) (name : Tagged H) (gs : List (F × Bool)) :
    (∃ result ∈ read d t, (name,gs) ∈ result) ↔
    ∃ l e r a, Valid d t (l ++ e::r) ∧ e.label = Op.give a ∧
      name = (size l,size l+e.word.length,a) ∧ gs = conditions (mark 0 l) := by
  constructor
  · rintro ⟨rs,m,h⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,e,r,a,rfl,j,q,c⟩ := (locateIff p name gs 0).mp h
    exact ⟨l,e,r,a,parseIff.mp hp,j,by simpa using q,c⟩
  · rintro ⟨l,e,r,a,v,j,q,c⟩
    exact ⟨_,List.mem_map.mpr ⟨_,parseIff.mpr v,rfl⟩,
      (locateIff _ _ _ _).mpr ⟨l,e,r,a,rfl,j,by simpa using q,c⟩⟩

variable [DecidableEq F] [DecidableEq H]
def verify (d : List (Word U F H)) (t : List U) (claim : List (Row F (Tagged H))) :=
  let rs := read d t
  !rs.isEmpty && rs.all (fun p => decide (p = claim))

theorem verifyIff (d : List (Word U F H)) (t : List U) (claim : List (Row F (Tagged H))) :
    verify d t claim = true ↔ (∃ p, Valid d t p) ∧
       ∀ p, Valid d t p → compile (mark 0 p) = claim := by
  have yes : (read d t).isEmpty = false ↔ ∃ p, Valid d t p := by
    constructor
    · intro h
      by_cases a : ∃ p, Valid d t p
      · exact a
      · have z : parse d t = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun p hp => a ⟨p,parseIff.mp hp⟩
        simp [read,z] at h
    · rintro ⟨p,h⟩
      have m : compile (mark 0 p) ∈ read d t := List.mem_map.mpr ⟨p,parseIff.mpr h,rfl⟩
      cases e : read d t with
      | nil => simp [e] at m
      | cons => rfl
  simp only [verify,Bool.and_eq_true,Bool.not_eq_true',yes,List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨m,a⟩
    exact ⟨m,fun p hp => a _ (List.mem_map.mpr ⟨p,parseIff.mpr hp,rfl⟩)⟩
  · rintro ⟨m,a⟩
    refine ⟨m,?_⟩
    intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    exact a p (parseIff.mp hp)

theorem preserve (d : List (Word U F H)) (t : List U) (claim : List (Row F (Tagged H)))
    (pass : verify d t claim = true) :
    (∃ p, Valid d t p) ∧ ∀ p, Valid d t p → ∀ w, run w claim = interpret w (mark 0 p) := by
  obtain ⟨nonempty,all⟩ := (verifyIff d t claim).mp pass
  exact ⟨nonempty,fun p hp w => by rw [← all p hp,correct]⟩
end Scope58
#print axioms Scope58.prepend
#print axioms Scope58.correct
#print axioms Scope58.before
#print axioms Scope58.split
#print axioms Scope58.locateIff
#print axioms Scope58.phraseIff
#print axioms Scope58.verifyIff
#print axioms Scope58.preserve
