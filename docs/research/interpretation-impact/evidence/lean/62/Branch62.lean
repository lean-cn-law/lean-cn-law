import Converge62
import Closed62
/-!
Constructing a finite observation cover is a classical existence statement.
Its premises do not give an algorithm for finding legal realizations.
A disjunction can work even if no conjunction works on its own.
-/
namespace Branch62
open Core62 Isolation62 Converge62 Weak62 Release62
variable {W G K : Type} {A : (W → Prop) → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop}

theorem partition (e : K → W → Prop) (tests : List K) (U : W → Prop) :
    ∃ ws : List W, ws.length ≤ 2 ^ tests.length ∧ (∀ v ∈ ws, U v) ∧
      ∀ w, U w → ∃ v ∈ ws, ∀ k ∈ tests, e k w ↔ e k v := by
  induction tests generalizing U with
  | nil =>
    by_cases h : ∃ v, U v
    · obtain ⟨v,hv⟩ := h
      exact ⟨[v],by simp,by simpa using hv,fun w _ => ⟨v,by simp,by simp⟩⟩
    · exact ⟨[],by simp,by simp,fun w hw => False.elim (h ⟨w,hw⟩)⟩
  | cons k ks ih =>
    obtain ⟨pos,s,x,r⟩ := ih (fun w => U w ∧ e k w)
    obtain ⟨neg,t,y,f⟩ := ih (fun w => U w ∧ ¬e k w)
    refine ⟨pos ++ neg,?_,?_,?_⟩
    · simp only [List.length_append,List.length_cons,Nat.pow_succ]
      omega
    · intro w h
      rcases List.mem_append.mp h with z|z
      · exact (x w z).1
      · exact (y w z).1
    · intro w u
      by_cases h : e k w
      · obtain ⟨v,z,a⟩ := r w ⟨u,h⟩
        refine ⟨v,List.mem_append.mpr (.inl z),fun j m => ?_⟩
        rcases List.mem_cons.mp m with rfl|b
        · exact ⟨fun _ => (x v z).2,fun _ => h⟩
        · exact a _ b
      · obtain ⟨v,z,a⟩ := f w ⟨u,h⟩
        refine ⟨v,List.mem_append.mpr (.inr z),fun j m => ?_⟩
        rcases List.mem_cons.mp m with rfl|b
        · exact ⟨fun u => False.elim (h u),fun u => False.elim ((y v z).2 u)⟩
        · exact a _ b

theorem finite_signatures (e : K → W → Prop) (tests : List K) (allK : ∀ k, k ∈ tests) :
    ∃ ws, Cover e ws ∧ ws.length ≤ 2 ^ tests.length := by
  obtain ⟨ws,t,_,a⟩ := partition e tests (fun _ => True)
  refine ⟨ws,fun w => ?_,t⟩
  obtain ⟨v,z,b⟩ := a w trivial
  exact ⟨v,z,fun k => (b k (allK k)).mp,fun k => (b k (allK k)).mpr⟩

theorem bound (tests : List K) (allK : ∀ k, k ∈ tests) :
    ∃ n ≤ 2 ^ tests.length, Stage A e q o n = Core A e q o := by
  obtain ⟨ws,c,s⟩ := finite_signatures e tests allK
  exact ⟨_,s,terminates c⟩

/-- Acceptance of the combined finding conveys less information than saying
which branch held. Two different witnesses must be allowed to coexist. -/
def one (X : Option Bool → Prop) := ∀ w, X w
def test (k : Bool) (w : Option Bool) := w = some k
def answer (k : Option Bool) (w : Option Bool) := w = k
def allowed (k : Option Bool) := k ≠ none
def anyTest (w : Option Bool) := ∃ k, test k w

theorem either : Up test anyTest ∧ Prior one anyTest answer allowed := by
  refine ⟨?_,fun X x => ⟨⟨some true,x _,true,rfl⟩,fun g => ⟨?_,?_⟩⟩⟩
  · rintro w v inc ⟨k,z⟩
    exact ⟨k,inc _ z⟩
  · intro h
    cases g with
    | none => exact False.elim (h rfl)
    | some k => exact ⟨some k,x _,⟨k,rfl⟩,rfl⟩
  · rintro ⟨v,_,⟨k,t⟩,b⟩
    change v = some k at t
    change v = g at b
    subst g
    simp [allowed,t]

theorem no_conjunction (s : Bool → Prop) :
    ¬Seen one (Pass test s) answer allowed := by
  intro valid
  obtain ⟨X,x,z⟩ := valid.1
  have eq := valid.2 X x z
  have meet (k : Bool) : Pass test s (some k) := by
    obtain ⟨w,_,v,t⟩ := (eq (some k)).mp (by simp [allowed])
    exact (show w = some k from t) ▸ v
  have empty (k : Bool) (h : s k) : False := by
    have d : some false = some true :=
      (show some false = some k from meet false k h).trans (meet true k h).symm
    cases d
  exact (eq none).mpr ⟨none,x _,fun k a => False.elim (empty k a),rfl⟩ rfl

end Branch62
