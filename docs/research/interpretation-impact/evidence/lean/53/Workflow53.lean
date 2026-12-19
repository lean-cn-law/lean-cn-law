import Synthesis53
import Revision53
import Expiry53
import Tariff52
import Memo53
namespace Workflow53
open Inbox53 Disposition53 History53 Memo53
variable {J X A E V : Type} [DecidableEq J] [DecidableEq X] [DecidableEq A] [DecidableEq V]
  (flow : J → X → List (A × X)) (r : Batch J A) (js : List J) (init : List X)
  (u : X → E → X) (v : X → V) (xs : List X) (es : List E) (old : X)

/-- The old state is externally fixed. Future operations are part of the
contract. The verdict does not issue or renew a signature. -/
def restart :=
  let ys := solve flow r js init
  let db := cache u v xs es
  !ys.isEmpty && ys.all fun x => (row db old x).isEmpty

theorem restartIff (dummy : A) (listed : ∀ x, x ∈ xs) (events : ∀ e, e ∈ es) :
    restart flow r js init u v xs es old = true ↔
      (∃ x, consistent flow js init r x) ∧
      ∀ x, consistent flow js init r x → ∀ w : List E,
        future u v old w = future u v x w := by
  let ys := solve flow r js init
  have full : ∀ a, a ∈ ys ↔ consistent flow js init r a :=
    Inbox53.exact flow r dummy js init
  have live : (!ys.isEmpty) = true ↔ ∃ x, consistent flow js init r x := by
    have h : (!ys.isEmpty) = true ↔ ys ≠ [] := by cases ys <;> simp
    rw [h]
    constructor
    · intro h
      obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil ys h
      exact ⟨x,(full x).mp m⟩
    · rintro ⟨x,p⟩ e
      have m := (full x).mpr p
      rw [e] at m
      cases m
  change ((!ys.isEmpty) && ys.all (fun x => (row (cache u v xs es) old x).isEmpty)) = true ↔ _
  rw [Bool.and_eq_true,live,List.all_eq_true]
  have niltest (ls : List (List E)) : ls.isEmpty = true ↔ ls = [] := by cases ls <;> simp
  simp only [niltest,full,equivalent u v xs es listed events,funext_iff]

theorem now (dummy : A) (listed : ∀ x, x ∈ xs) (events : ∀ e, e ∈ es)
    (passed : restart flow r js init u v xs es old = true) :
    signal (solve flow r js init) v (v old) = .retained := by
  obtain ⟨live,c⟩ := (restartIff flow r js init u v xs es old dummy listed events).mp passed
  apply (signalExact _ _ (Inbox53.exact flow r dummy js init) _ _ _).mpr
  exact ⟨live,fun x m => (c x m []).symm⟩

/-- On a live batch, failed restart has an admissible endpoint and a shortest
separating suffix for that pair. The minimum refers to that endpoint. -/
theorem diagnostic (dummy : A) (listed : ∀ x, x ∈ xs) (events : ∀ e, e ∈ es)
    (live : ∃ x, consistent flow js init r x)
    (failed : restart flow r js init u v xs es old = false) :
    ∃ x, consistent flow js init r x ∧ ∃ w ∈ row (cache u v xs es) old x,
      w.length ≤ xs.length - Rank53.rank xs v ∧ future u v old w ≠ future u v x w ∧
      ∀ z : List E, z.length < w.length → future u v old z = future u v x z := by
  have contra : ¬ ∀ x, consistent flow js init r x → future u v old = future u v x := by
    intro stops
    have eq := (restartIff flow r js init u v xs es old dummy listed events).mpr
      ⟨live,fun x m => congrFun (stops x m)⟩
    exact Bool.false_ne_true (failed.symm.trans eq)
  obtain ⟨x,h⟩ := Classical.not_forall.mp contra
  have m : consistent flow js init r x := Classical.byContradiction
    fun no => h (fun a => (no a).elim)
  have nonempty : row (cache u v xs es) old x ≠ [] :=
    fun d => h (fun _ => (equivalent u v xs es listed events _ _).mp d)
  obtain ⟨w,q⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact ⟨x,m,w,q,witness u v xs es listed events _ _ _ _ q⟩

open Targets53 Revision53 in
theorem specific :
    let states : List Flags := [(false,false),(false,true),(true,false),(true,true)]
    decideFor [1,2] switched none = .retained ∧
    restart Revision53.flow switched [1,2] [start] put limited states Revision53.events start = false ∧
    restart Revision53.flow switched [1,2] [start] (fun _ (_ : Unit) => (false,false))
      limited states [()] start = true ∧
    restart Revision53.flow ((2,true,true)::switched) [1,2] [start]
      put limited states Revision53.events start = false := by decide
end Workflow53

#print axioms Workflow53.restartIff
#print axioms Workflow53.now
#print axioms Workflow53.diagnostic
#print axioms Workflow53.specific
