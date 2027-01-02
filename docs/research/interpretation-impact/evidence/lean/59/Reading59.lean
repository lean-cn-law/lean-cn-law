import Reduct58
import Items59
namespace Reading59
open Local58 Reduct58 Decide58
variable {F : Type}
def fields (xs : List F) := none :: xs.map some
def branch (xs : List F) (pol : Bool) (e : Env (Option F)) : Bool :=
  e none && (xs.any (fun x => e (some x)) == pol)
def norm (xs : List F) (pol : Bool) (e : Env (Option F)) : Prop :=
  e none = true ∧ ((∃ x ∈ xs, e (some x) = true) ↔ pol = true)

theorem readIff (xs : List F) (pol : Bool) (e : Env (Option F)) :
    branch xs pol e = true ↔ norm xs pol e := by
  unfold branch norm
  rw [Bool.and_eq_true,beq_iff_eq]
  have h (a b : Bool) : a = b ↔ (a = true ↔ b = true) := by cases a <;> cases b <;> decide
  rw [h _ pol,List.any_eq_true]

theorem enough (xs : List F) (pol : Bool) :
    Depends (fields xs) (branch xs pol) := by
  intro u v eq
  have item (x : F) (m : x ∈ xs) : u (some x) = v (some x) :=
    eq _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,m,rfl⟩))
  apply Bool.eq_iff_iff.mpr
  rw [readIff,readIff]
  unfold norm
  have m : (∃ x ∈ xs, u (some x) = true) ↔ ∃ x ∈ xs, v (some x) = true :=
    exists_congr fun x => and_congr_right fun mx => by rw [item x mx]
  exact and_congr (by rw [eq _ List.mem_cons_self]) (iff_congr m Iff.rfl)

variable [DecidableEq F]

theorem each (xs : List F) (nonempty : xs ≠ []) (pol : Bool)
    (a : Option F) (ha : a ∈ fields xs) : Pivotal (branch xs pol) a := by
  cases a with
  | none =>
    refine ⟨fun _ => pol,?_⟩
    cases xs with
    | nil => contradiction
    | cons h t =>
      cases pol <;> simp [branch,setAt]
  | some x =>
    have mx : x ∈ xs := by simpa [fields] using ha
    let base : Env (Option F) := fun v => v.isNone
    have low : (xs.any fun i => setAt (some x) false base (some i)) = false := by
      simp [base,setAt]
    have high : (xs.any fun i => setAt (some x) true base (some i)) = true :=
      List.any_eq_true.mpr ⟨x,mx,by simp [setAt]⟩
    refine ⟨base,?_⟩
    simp only [branch,low,high]
    cases pol <;> simp [setAt,base]

theorem least (xs : List F) (nonempty : xs ≠ []) (pol : Bool) (kept : List (Option F)) :
    Depends kept (branch xs pol) ↔ fields xs ⊆ kept := by
  rw [necessarySufficient _ _ _ (enough xs pol)]
  exact ⟨fun h a ha => h a ha (each xs nonempty pol a ha),fun sub _ ha _ => sub ha⟩

theorem fromText {head : String} {tail : Items59.Rows} {h : Surface59.Head} {bs : Items59.Rows}
    (m : (h,bs) ∈ Items59.blocks head tail) (kept : List (Option Nat)) :
    Surface59.render h = head.toList ∧ Items59.Numbered Items59.labels (Items59.takes tail) bs ∧
    (Depends kept (branch (List.range bs.length) true) ↔
      fields (List.range (Items59.takes tail).length) ⊆ kept) := by
  obtain ⟨_,_,_,r,_,num,n⟩ := (Items59.blockIff _ _ _ _).mp m
  have hne : List.range bs.length ≠ [] := by
    intro e
    have := congrArg List.length e
    simp at this
    exact n this
  rw [(Items59.aligned num).1]
  exact ⟨r,num,least _ hne _ _⟩
end Reading59
#print axioms Reading59.readIff
#print axioms Reading59.enough
#print axioms Reading59.each
#print axioms Reading59.least
#print axioms Reading59.fromText
