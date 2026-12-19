import Compact57
import Glue57
namespace Stop57
open Limit57
variable {I B : Type}

def same (s t : (I → B) → Prop) (qs : List (List I × (I → B))) :=
  ∀ q, q ∈ qs → (ans s q ↔ ans t q)
def finiteStop (s : (I → B) → Prop) := ∃ qs, ∀ t, same s t qs → t = s

theorem finiteObstruction (s : (Nat → Bool) → Prop) (x : Nat → Bool) (sx : s x)
    (qs : List (List Nat × (Nat → Bool))) :
    ∃ a b, same s a qs ∧ same s b qs ∧ a ≠ b := by
  let d := qs.flatMap Prod.fst
  let n := d.sum+1
  let y := fun i => if i = n then !(x i) else x i
  have ne : x ≠ y := by
    intro e
    have eq := congrFun e n
    cases ex : x n <;> simp [y,ex] at eq
  have co (q) (mq : q ∈ qs) : probe q x ↔ probe q y := by
    have bound (i : Nat) (l : List Nat) (hi : i ∈ l) : i ≤ l.sum := by
      induction l with
      | nil => simp at hi
      | cons a t ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp hi with rfl | hm
        · omega
        · have := ih hm
          omega
    have eq (i : Nat) (hi : i ∈ q.1) : y i = x i := by
      have le := bound i d (List.mem_flatMap.mpr ⟨q,mq,hi⟩)
      exact ite_eq_right (show i ≠ n by unfold n; omega)
    exact ⟨fun p i hi => (eq i hi).trans (p i hi),fun p i hi => (eq i hi).symm.trans (p i hi)⟩
  refine ⟨fun z => s z ∨ z = y, fun z => s z ∧ z ≠ y,?_,?_,?_⟩
  · intro q mq
    constructor
    · rintro ⟨z,sz,mz⟩
      exact ⟨z,Or.inl sz,mz⟩
    · rintro ⟨z,h,mz⟩
      rcases h with sz | rfl
      · exact ⟨z,sz,mz⟩
      · exact ⟨x,sx,(co q mq).mpr mz⟩
  · intro q mq
    constructor
    · rintro ⟨z,sz,mz⟩
      by_cases e : z = y
      · subst z
        exact ⟨x,⟨sx,ne⟩,(co q mq).mpr mz⟩
      · exact ⟨z,⟨sz,e⟩,mz⟩
    · rintro ⟨z,h,mz⟩
      exact ⟨z,h.1,mz⟩
  · intro e
    have b : s y ∧ y ≠ y := Eq.mp (congrFun e y) (Or.inr rfl)
    exact b.2 rfl

theorem finiteStopIff (s : (Nat → Bool) → Prop) : finiteStop s ↔ ∀ x, ¬s x := by
  constructor
  · rintro ⟨qs,u⟩ x sx
    obtain ⟨a,b,ha,hb,ne⟩ := finiteObstruction s x sx qs
    exact ne ((u a ha).trans (u b hb).symm)
  · intro empty
    refine ⟨[([],blank)],fun t f => funext fun x => propext ⟨?_,fun sx => False.elim (empty x sx)⟩⟩
    intro tx
    have h := (f ([],blank) (by simp)).mpr ⟨x,tx,by simp [probe,agree]⟩
    obtain ⟨z,sz,_⟩ := h
    exact False.elim (empty z sz)

-- A publicly constrained alternative class, with no bound on its number of rules.
def Scoped (bags : List (List I)) (s : (I → B) → Prop) :=
  ∃ (C : Type) (rule : C → (I → B) → Prop), (∀ x, s x ↔ ∀ c, rule c x) ∧
    ∀ c, ∃ d : {a // a ∈ bags}, Glue57.LocalOn (fun i => i ∈ d.val) (rule c)

theorem localExact (bags : List (List I)) (s : (I → B) → Prop) (h : Scoped bags s) (x : I → B) :
    (∀ d, d ∈ bags → ans s (d,x)) ↔ s x := by
  obtain ⟨C,r,sem,cov⟩ := h
  have e := Glue57.recover (bag := fun d : {a // a ∈ bags} => fun i => i ∈ d.val) sem cov x
  exact ⟨fun g => e.mp fun d => g _ d.property,fun sx d hd => e.mpr sx ⟨d,hd⟩⟩

theorem patterns (d : List I) (defval : B) (colors : List B) (all : ∀ b, b ∈ colors) :
    ∃ rows : List (I → B), ∀ x, ∃ y, y ∈ rows ∧ agree x y d := by
  classical
  induction d with
  | nil => exact ⟨[fun _ => defval],fun _ => ⟨_,List.mem_singleton.mpr rfl,by simp [agree]⟩⟩
  | cons i t ih =>
    obtain ⟨l,p⟩ := ih
    let set (b : B) (x : I → B) := fun j => if j = i then b else x j
    refine ⟨colors.flatMap (fun b => l.map (set b)),fun x => ?_⟩
    obtain ⟨y,my,ay⟩ := p x
    refine ⟨set (x i) y,List.mem_flatMap.mpr ⟨x i,all _,List.mem_map.mpr ⟨y,my,rfl⟩⟩,?_⟩
    intro j hj
    by_cases e : j = i
    · subst j
      simp [set]
    · simpa [set,e] using ay j ((List.mem_cons.mp hj).resolve_left e)

theorem finitePlan (bags : List (List I)) (defval : B) (colors : List B) (all : ∀ b, b ∈ colors) :
    ∃ qs, ∀ s t : (I → B) → Prop, Scoped bags s → Scoped bags t → same s t qs → s = t := by
  let tables := fun d : List I => Classical.choose (patterns d defval colors all)
  refine ⟨bags.flatMap (fun d => (tables d).map (fun row => (d,row))),?_⟩
  intro s t hs ht eq
  funext x
  apply propext
  rw [← localExact bags s hs,← localExact bags t ht]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  obtain ⟨y,my,ay⟩ := Classical.choose_spec (patterns d defval colors all) x
  have a (v : (I → B) → Prop) : ans v (d,x) ↔ ans v (d,y) := by
    constructor
    · rintro ⟨z,h,mz⟩
      exact ⟨z,h,fun i hi => (mz i hi).trans (ay i hi)⟩
    · rintro ⟨z,h,mz⟩
      exact ⟨z,h,fun i hi => (mz i hi).trans (ay i hi).symm⟩
  exact (a s).trans ((eq (d,y) (List.mem_flatMap.mpr
    ⟨d,hd,List.mem_map.mpr ⟨y,my,rfl⟩⟩)).trans (a t).symm)
end Stop57
#print axioms Stop57.finiteObstruction
#print axioms Stop57.finiteStopIff
#print axioms Stop57.localExact
#print axioms Stop57.patterns
#print axioms Stop57.finitePlan
