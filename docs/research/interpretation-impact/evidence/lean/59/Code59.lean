import Closure59
namespace Code59
open Closure59
variable {N : Type} [DecidableEq N] (b : Book N) (cols s t : List N)
def image : List N := cols.filter fun n => decide (n ∈ close b s)
def code : Option (List N) := if allowed b s then some (image b cols s) else none
def Out (v : N → Prop) (s : List N) := Extends s v
def EqualUnder : Prop := ∀ v, Model b v → (Out v s ↔ Out v t)

theorem readBack (sub : t ⊆ cols) (eq : code b cols s = code b cols t) {v : N → Prop}
    (m : Model b v) (p : Extends s v) : Extends t v := by
  have yes := (existsModel b s).mpr ⟨v,m,p⟩
  unfold code at eq
  rw [ite_eq_left yes] at eq
  split at eq
  · have same := Option.some.inj eq
    intro x h
    have mem : x ∈ image b cols t := List.mem_filter.mpr
      ⟨sub h,decide_eq_true (seedKept b t x h)⟩
    rw [← same] at mem
    exact below b s m.1 p (of_decide_eq_true (List.mem_filter.mp mem).2)
  · contradiction

theorem cohere (ok : EqualUnder b s t) :
    code b cols s = code b cols t := by
  have yes : (allowed b s = true ↔ allowed b t = true) := by
    rw [existsModel,existsModel]
    exact exists_congr fun v => and_congr_right (ok v)
  unfold code
  by_cases a : allowed b s = true
  · have bs := (allowedIff b s).mp a
    have bt := (allowedIff b t).mp (yes.mp a)
    rw [ite_eq_left a,ite_eq_left (yes.mp a)]
    apply congrArg some
    have h : (fun x => decide (x ∈ close b s)) = (fun x => decide (x ∈ close b t)) := by
      funext x
      have e : In b s x ↔ In b t x :=
        ⟨below b s bt.1 ((ok _ bt).mpr (seedKept b t)),
         below b t bs.1 ((ok _ bs).mp (seedKept b s))⟩
      simp only [In] at e
      simp only [e]
    unfold image
    rw [h]
  · rw [ite_eq_right a,ite_eq_right (mt yes.mpr a)]

theorem iffAll (hs : s ⊆ cols) (ht : t ⊆ cols) :
    code b cols s = code b cols t ↔ EqualUnder b s t := by
  constructor
  · intro eq v m
    exact ⟨readBack b cols s t ht eq m,readBack b cols t s hs eq.symm m⟩
  · exact cohere b cols s t

-- A directed failure yields one minimal countermodel for that direction.
def stepOk : Bool := t.all fun n => entails b s n

theorem stepIff :
    stepOk b s t = true ↔ ∀ v, Model b v → Out v s → Out v t := by
  unfold stepOk
  rw [List.all_eq_true]
  exact ⟨fun h v m p n hn => (entailsIff b s n).mp (h n hn) v m p,
    fun h n hn => (entailsIff b s n).mpr fun v m p => h v m p n hn⟩

theorem firstModel :
    stepOk b s t = false ↔ Model b (In b s) ∧ ¬ Extends t (In b s) := by
  constructor
  · intro h
    have fail : ¬ ∀ v, Model b v → Out v s → Out v t := by
      intro pass
      have := (stepIff b s t).mpr pass
      simp [h] at this
    have a : allowed b s = true := by
      apply Classical.byContradiction
      intro no
      exact fail (fun v m p => False.elim (no ((existsModel b s).mpr ⟨v,m,p⟩)))
    exact ⟨(allowedIff b s).mp a,fun mt => fail fun _ m p n hn =>
      below b s m.1 p (mt n hn)⟩
  · rintro ⟨m,miss⟩
    cases e : stepOk b s t with
    | true => exact (miss ((stepIff b s t).mp e _ m (seedKept b s))).elim
    | false => rfl
end Code59
#print axioms Code59.readBack
#print axioms Code59.cohere
#print axioms Code59.iffAll
#print axioms Code59.stepIff
#print axioms Code59.firstModel
