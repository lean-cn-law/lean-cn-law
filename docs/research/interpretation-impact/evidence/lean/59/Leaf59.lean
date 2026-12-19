import Reduct58
namespace Leaf59
open Local58 Decide58 Reduct58
inductive Gate where
  | conj | disj | unlessR | impliesR | exclusive
  deriving Repr, DecidableEq

def useGate : Gate → Bool → Bool → Bool
  | .conj, a,b => a && b
  | .disj, a,b => a || b
  | .unlessR, a,b => a && !b
  | .impliesR, a,b => !a || b
  | .exclusive, a,b => a != b

theorem both (op : Gate) :
    (∀ x, ∃ a b, useGate op a b = x) ∧
    (∃ b, ∀ x y, useGate op x b = useGate op y b → x = y) ∧
    (∃ a, ∀ x y, useGate op a x = useGate op a y → x = y) := by
  cases op <;> decide

inductive Tree (F : Type) where
  | atom (a : F)
  | fork (g : Gate) (p q : Tree F)
  deriving Repr, DecidableEq
variable {F : Type}
def leaves : Tree F → List F
  | .atom a => [a]
  | .fork _ p q => leaves p ++ leaves q
def eval : Tree F → Env F → Bool
  | .atom a,e => e a
  | .fork g p q,e => useGate g (eval p e) (eval q e)
def Apart (p q : Tree F) := ∀ a ∈ leaves p, a ∉ leaves q
def Once : Tree F → Prop
  | .atom _ => True
  | .fork _ p q => Once p ∧ Once q ∧ Apart p q

theorem sufficesAll (t : Tree F) : Depends (leaves t) (eval t) := by
  induction t with
  | atom a => exact fun _ _ h => h a List.mem_cons_self
  | fork g p q il ir =>
    intro u v h
    simp only [eval,il u v (fun _ m => h _ (List.mem_append_left _ m)),
      ir u v (fun _ m => h _ (List.mem_append_right _ m))]

variable [DecidableEq F]
def join (p : Tree F) (u v : Env F) : Env F := fun a => if a ∈ leaves p then u a else v a

theorem joint {p q : Tree F} (dis : Apart p q) (u v : Env F) :
    eval p (join p u v) = eval p u ∧ eval q (join p u v) = eval q v := by
  constructor
  · exact sufficesAll p _ _ fun a m => ite_eq_left m
  · exact sufficesAll q _ _ fun a m => ite_eq_right (fun l => dis _ l m)

theorem surj {t : Tree F} (ok : Once t) (z : Bool) : ∃ e, eval t e = z := by
  induction t generalizing z with
  | atom a => exact ⟨fun _ => z,rfl⟩
  | fork op p q il ir =>
    obtain ⟨l,r,d⟩ := ok
    obtain ⟨a,b,c⟩ := (both op).1 z
    obtain ⟨u,h⟩ := il l a
    obtain ⟨v,j⟩ := ir r b
    obtain ⟨m,n⟩ := joint d u v
    exact ⟨join p u v,by simp only [eval,m,n,h,j,c]⟩

theorem key {t : Tree F} (ok : Once t) (a : F) (m : a ∈ leaves t) :
    Pivotal (eval t) a := by
  induction t with
  | atom f =>
    have : a = f := List.mem_singleton.mp m
    exact ⟨fun _ => false,by simp [eval,setAt,this]⟩
  | fork g p q il ir =>
    obtain ⟨l,r,d⟩ := ok
    rcases List.mem_append.mp m with ma|ma
    · obtain ⟨u,diff⟩ := il l ma
      obtain ⟨b,inj⟩ := (both g).2.1
      obtain ⟨v,value⟩ := surj r b
      have lit (x : Bool) : setAt a x (join p u v) = join p (setAt a x u) v := by
        funext i
        by_cases e : i = a
        · subst i; simp [join,setAt,ma]
        · simp [join,setAt,e]
      have hit (x : Bool) : eval (.fork g p q) (setAt a x (join p u v)) =
          useGate g (eval p (setAt a x u)) b := by
        obtain ⟨e,f⟩ := joint d (setAt a x u) v
        simp only [eval,lit,e,f,value]
      exact ⟨join p u v,fun h => diff (inj _ _ ((hit _).symm.trans (h.trans (hit _))))⟩
    · obtain ⟨v,diff⟩ := ir r ma
      obtain ⟨b,inj⟩ := (both g).2.2
      obtain ⟨u,value⟩ := surj l b
      have notLeft : a ∉ leaves p := fun h => d a h ma
      have lit (x : Bool) : setAt a x (join p u v) = join p u (setAt a x v) := by
        funext i
        by_cases e : i = a
        · subst i; simp [join,setAt,notLeft]
        · simp [join,setAt,e]
      have hit (x : Bool) : eval (.fork g p q) (setAt a x (join p u v)) =
          useGate g b (eval q (setAt a x v)) := by
        obtain ⟨e,f⟩ := joint d u (setAt a x v)
        simp only [eval,lit,e,f,value]
      exact ⟨join p u v,fun h => diff (inj _ _ ((hit _).symm.trans (h.trans (hit _))))⟩

theorem least {t : Tree F} (ok : Once t) (keep : List F) :
    Depends keep (eval t) ↔ leaves t ⊆ keep := by
  rw [necessarySufficient _ _ _ (sufficesAll t)]
  exact ⟨fun h a ha => h a ha (key ok a ha),fun sub _ ha _ => sub ha⟩

theorem every (ts : List (Tree F)) (clean : ∀ t ∈ ts, Once t) (keep : List F) :
    (∀ t ∈ ts, Depends keep (eval t)) ↔ ts.flatMap leaves ⊆ keep := by
  constructor
  · intro h a m
    obtain ⟨t,mt,ma⟩ := List.mem_flatMap.mp m
    exact (least (clean t mt) keep).mp (h t mt) ma
  · intro h t mt
    exact (least (clean t mt) keep).mpr (fun _ ma => h (List.mem_flatMap.mpr ⟨t,mt,ma⟩))

-- Dropping independent occurrence semantics invalidates necessity.
def repeatKey : Tree Unit := .fork .unlessR (.atom ()) (.atom ())
theorem aliasGap : (leaves repeatKey ≠ []) ∧ Depends [] (eval repeatKey) := by
  refine ⟨by decide,fun u v _ => ?_⟩
  simp [eval,repeatKey,useGate]
end Leaf59
#print axioms Leaf59.both
#print axioms Leaf59.sufficesAll
#print axioms Leaf59.joint
#print axioms Leaf59.surj
#print axioms Leaf59.key
#print axioms Leaf59.least
#print axioms Leaf59.every
#print axioms Leaf59.aliasGap
