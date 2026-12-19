import Scope60
import Surface59
namespace Forest60
open Scope60
-- Deliberately keep all bracketings. The terminals include atom IDs from a separate lexicon.
inductive Op where
  | conj | disj | exc
  deriving DecidableEq, Repr
inductive Tick where
  | var (i : Nat) | neg | op (o : Op)
  deriving DecidableEq, Repr
abbrev Word := List Tick
abbrev Tree := Cond Nat
def binary : Op → Tree → Tree → Tree
  | .conj => Cond.conj
  | .disj => Cond.disj
  | .exc => Cond.exc
def dump : Tree → Word
  | .atom i => [.var i]
  | .neg t => .neg :: dump t
  | .conj t u => dump t ++ (.op .conj :: dump u)
  | .disj t u => dump t ++ (.op .disj :: dump u)
  | .exc t u => dump t ++ (.op .exc :: dump u)
def leaves : Word → List Tree
  | [.var i] => [.atom i]
  | _ => []
def unary (go : Word → List Tree) : Word → List Tree
  | .neg :: s => (go s).map Cond.neg
  | _ => []
def ops := [Op.conj,Op.disj,Op.exc]
def branches (go : Word → List Tree) (s : Word) : List Tree :=
  ops.flatMap fun o => (Surface59.cuts s [.op o]).flatMap fun lr =>
    (go lr.1).flatMap fun l => (go lr.2).map (binary o l)
def search : Nat → Word → List Tree
  | 0,_ => []
  | f+1,s => leaves s ++ (unary (search f) s ++ branches (search f) s)
def parse (s : Word) := search s.length s

theorem leafOk {s : Word} {t : Tree} (h : t ∈ leaves s) : dump t = s := by
  unfold leaves at h
  split at h
  · rw [List.mem_singleton] at h
    subst t
    rfl
  · contradiction
theorem unaryOk {s : Word} {t : Tree} {go : Word → List Tree}
    (ih : ∀ u v, v ∈ go u → dump v = u) (h : t ∈ unary go s) : dump t = s := by
  unfold unary at h
  split at h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    rw [dump,ih _ _ hv]
  · contradiction
theorem branchOk {s : Word} {t : Tree} {go : Word → List Tree}
    (ih : ∀ u v, v ∈ go u → dump v = u) (h : t ∈ branches go s) : dump t = s := by
  obtain ⟨o,_,j⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨a,b⟩,hcut,k⟩ := List.mem_flatMap.mp j
  obtain ⟨l,hl,g⟩ := List.mem_flatMap.mp k
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp g
  have ha : dump l = a := ih _ _ hl
  have hb : dump r = b := ih _ _ hr
  rw [((Surface59.splitIff _ _ _ _).mp hcut).2]
  cases o <;> simp only [binary,dump,ha,hb,List.cons_append,List.nil_append]
theorem sound (f : Nat) (s : Word) (t : Tree) (h : t ∈ search f s) : dump t = s := by
  induction f generalizing s t with
  | zero => contradiction
  | succ f ih =>
    simp only [search,List.mem_append] at h
    rcases h with g|g|g
    · exact leafOk g
    · exact unaryOk ih g
    · exact branchOk ih g

theorem insertBoth (o : Op) (l r : Tree) (f : Nat)
    (ih : ∀ t : Tree, (dump t).length ≤ f → t ∈ search f (dump t))
    (h : (dump (binary o l r)).length ≤ f+1) :
    binary o l r ∈ search (f+1) (dump (binary o l r)) := by
  have d : dump (binary o l r) = dump l ++ (.op o :: dump r) := by cases o <;> rfl
  rw [d] at h
  simp only [List.length_append,List.length_cons] at h
  rw [search,List.mem_append,List.mem_append]
  refine Or.inr (Or.inr (List.mem_flatMap.mpr ⟨o,?_,?_⟩))
  · cases o <;> simp [ops]
  refine List.mem_flatMap.mpr ⟨(dump l,dump r),(Surface59.splitIff _ _ _ _).mpr ⟨by simp,d⟩,?_⟩
  exact List.mem_flatMap.mpr ⟨l,ih _ (by omega),List.mem_map.mpr ⟨r,ih _ (by omega),rfl⟩⟩

theorem nonempty (t : Tree) : 0 < (dump t).length := by
  cases t <;> simp [dump] <;> omega
theorem enough (f : Nat) (t : Tree) (h : (dump t).length ≤ f) :
    t ∈ search f (dump t) := by
  induction f generalizing t with
  | zero => exact False.elim (Nat.not_lt_of_ge h (nonempty t))
  | succ f ih =>
    cases t with
    | atom a => simp [dump,search,leaves]
    | neg u =>
      simp only [dump,List.length_cons] at h
      rw [search,List.mem_append,List.mem_append]
      exact Or.inr (Or.inl (List.mem_map.mpr ⟨u,ih u (by omega),rfl⟩))
    | conj l r => exact insertBoth .conj l r f ih h
    | disj l r => exact insertBoth .disj l r f ih h
    | exc l r => exact insertBoth .exc l r f ih h

theorem allParses (s : Word) (t : Tree) : t ∈ parse s ↔ dump t = s := by
  constructor
  · exact sound _ _ _
  · intro h
    subst s
    exact enough _ _ (Nat.le_refl _)

def outputs (s : Word) (v : Nat → Bool) :=
  (parse s).map fun t => run v (compile .pos t)
theorem answers (s : Word) (v : Nat → Bool) (b : Bool) :
    b ∈ outputs s v ↔ ∃ t, dump t = s ∧ eval v t = b := by
  simp only [outputs,List.mem_map,allParses,compile_exact,signed]

def text : Word := [.neg,.var 0,.op .conj,.var 1]
theorem ambiguity (v : Nat → Bool) (h : v 1 = false) :
    false ∈ outputs text v ∧ true ∈ outputs text v := by
  constructor
  · exact (answers _ _ _).mpr ⟨.conj (.neg (.atom 0)) (.atom 1),rfl,by simp [eval,h]⟩
  · exact (answers _ _ _).mpr ⟨.neg (.conj (.atom 0) (.atom 1)),rfl,by simp [eval,h]⟩
end Forest60

#print axioms Forest60.leafOk
#print axioms Forest60.unaryOk
#print axioms Forest60.branchOk
#print axioms Forest60.sound
#print axioms Forest60.insertBoth
#print axioms Forest60.nonempty
#print axioms Forest60.enough
#print axioms Forest60.allParses
#print axioms Forest60.answers
#print axioms Forest60.ambiguity
