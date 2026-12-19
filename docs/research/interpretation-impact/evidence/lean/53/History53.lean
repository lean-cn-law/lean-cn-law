import Disposition53
import Rank53
namespace History53
open Rank53
variable {X E V K Y Z : Type}
variable (u : X → E → X) (v : X → V)
def future (x : X) (w : List E) := v (w.foldl u x)
def untilD (n : Nat) (x y : X) := ∀ w : List E, w.length ≤ n → future u v x w = future u v y w
def code (n : Nat) (x : X) (w : List E) :=
  if w.length ≤ n then some (future u v x w) else none

theorem eqCode (n : Nat) (x y : X) :
    code u v n x = code u v n y ↔ untilD u v n x y := by
  constructor
  · intro h w a
    simpa [code,a] using congrFun h w
  · intro h
    funext w
    unfold code
    split
    · exact congrArg some (h w (by assumption))
    · rfl

theorem next (n : Nat) (x y : X) :
    untilD u v (n+1) x y ↔ v x = v y ∧ ∀ e, untilD u v n (u x e) (u y e) := by
  constructor
  · exact fun h => ⟨h [] (by simp),fun e w a => h (e::w) (by simpa)⟩
  · rintro ⟨e,h⟩ (_|⟨a,w⟩) m
    · exact e
    · exact h a w (by simpa using m)

theorem propagate (k : X → K) (target : ∀ x y, k x = k y → v x = v y)
    (update : ∀ x y, k x = k y → ∀ e, k (u x e) = k (u y e)) :
    ∀ x y, k x = k y → future u v x = future u v y := by
  intro x y e
  funext w
  induction w generalizing x y with
  | nil => exact target _ _ e
  | cons a w ih => exact ih _ _ (update _ _ e a)

theorem canonical :
    (∀ x y, future u v x = future u v y → v x = v y) ∧
    ∀ x y, future u v x = future u v y → ∀ e, future u v (u x e) = future u v (u y e) :=
  ⟨fun _ _ h => congrFun h [],fun _ _ h e => funext fun w => congrFun h (e::w)⟩

theorem plateau (n : Nat) (closed : ∀ x y, untilD u v n x y → untilD u v (n+1) x y) :
    ∀ x y, untilD u v n x y → future u v x = future u v y := by
  intro x y e
  refine propagate u v (code u v n) ?_ ?_ x y ((eqCode _ _ _ _ _).mpr e)
  · intro a b eq
    exact (eqCode _ _ _ _ _).mp eq [] (by simp)
  · intro a b eq s
    exact (eqCode _ _ _ _ _).mpr (((next u v n a b).mp
      (closed a b ((eqCode _ _ _ _ _).mp eq))).2 s)

/-- If a proper refinement splits a cell, the number of cells rises. -/
theorem strict [DecidableEq Y] [DecidableEq Z] (xs : List X) (f : X → Y) (g : X → Z)
    (sub : ∀ x y, g x = g y → f x = f y) (a b : X) (ma : a ∈ xs)
    (same : f a = f b) (diff : g a ≠ g b) (mb : b ∈ xs) :
    rank xs f < rank xs g := by
  let k := fun x => if g x = g a then g b else g x
  have preserve (x : X) : ∃ t ∈ xs, k x = g t ∨ x ∉ xs := by
    by_cases m : x ∈ xs
    · by_cases e : g x = g a
      · exact ⟨b,mb,.inl (by simp [k,e])⟩
      · exact ⟨x,m,.inl (by simp [k,e])⟩
    · exact ⟨b,mb,.inr m⟩
  have st : stable xs k f := by
    intro x _ y _ e
    have comp (l r : X) (z : k l = g r) : f l = f r := by
      unfold k at z
      split at z
      · rename_i h
        exact (sub _ _ h).trans (same.trans (sub _ _ z))
      · exact sub _ _ z
    by_cases c : g y = g a
    · have h : k y = g b := by simp [k,c]
      exact (comp x b (e.trans h)).trans (comp y b h).symm
    · exact comp x y (e.trans (by simp [k,c]))
  have notin : g a ∉ tags k xs := by
    intro m
    obtain ⟨x,_,e⟩ := (member _ _ _).mp m
    unfold k at e
    split at e
    · exact diff e.symm
    · contradiction
  have fresh := List.nodup_cons.mpr ⟨notin,unique k xs⟩
  have cut : g a :: tags k xs ⊆ tags g xs := by
    intro z m
    rcases List.mem_cons.mp m with rfl|u
    · exact (member _ _ _).mpr ⟨_,ma,rfl⟩
    obtain ⟨x,mx,rfl⟩ := (member _ _ _).mp u
    obtain ⟨t,mt,eq⟩ := preserve x
    exact (member _ _ _).mpr ⟨t,mt,(eq.resolve_right (fun h => h mx)).symm⟩
  exact Nat.le_trans (Nat.succ_le_succ (contracts xs k f st)) (fresh.length_le_of_subset cut)

def gap (n : Nat) := ∃ x y, untilD u v n x y ∧ future u v x ≠ future u v y

theorem split (n : Nat) (bad : gap u v n) :
    ∃ x y, untilD u v n x y ∧ ¬ untilD u v (n+1) x y := by
  obtain ⟨x,y,k,f⟩ := bad
  apply Classical.byContradiction
  intro h
  exact f (plateau u v n (fun a b z => Classical.byContradiction
    (fun q => h ⟨a,b,z,q⟩)) x y k)

variable [DecidableEq V] (xs : List X)
open Classical in
theorem growth (listed : ∀ x, x ∈ xs) (n : Nat) (h : gap u v n) :
    rank xs v + n < rank xs (code u v (n+1)) := by
  induction n with
  | zero =>
    obtain ⟨x,y,p,q⟩ := split u v 0 h
    exact strict xs v _ (fun a b e => (eqCode u v 1 a b).mp e [] (by simp)) x y
      (listed _) (p [] (by simp)) (fun e => q ((eqCode _ _ _ _ _).mp e)) (listed _)
  | succ n ih =>
    obtain ⟨x,y,p,q⟩ := split u v (n+1) h
    have prior : gap u v n := by
      obtain ⟨a,b,eq,d⟩ := h
      exact ⟨a,b,fun w m => eq w (by omega),d⟩
    have inc := strict xs (code u v (n+1)) (code u v (n+1+1))
      (fun a b e => (eqCode _ _ _ _ _).mpr
        (fun w m => (eqCode _ _ _ _ _).mp e w (by omega))) x y (listed _)
      ((eqCode _ _ _ _ _).mpr p) (fun e => q ((eqCode _ _ _ _ _).mp e)) (listed _)
    have less := ih prior
    omega

/-- An exhaustive register of n states and g current values gives an
n-g depth cutoff. This bound concerns suffix LENGTH, not number of tests. -/
theorem cutoff (listed : ∀ x, x ∈ xs) (x y : X) :
    untilD u v (xs.length - rank xs v) x y ↔ future u v x = future u v y := by
  classical
  refine ⟨fun p => Classical.byContradiction fun f => ?_,fun h w _ => congrFun h w⟩
  have low := growth u v xs listed _ ⟨x,y,p,f⟩
  have upper (k : X → List E → Option V) : rank xs k ≤ xs.length := by
    have cn := contracts xs id k (fun a _ b _ e => congrArg k e)
    have lim : rank xs (@id X) ≤ xs.length := (unique _ _).length_le_of_subset
      (fun a m => by obtain ⟨t,mt,rfl⟩ := (member _ _ _).mp m; exact mt)
    exact Nat.le_trans cn lim
  have high := upper (code u v (xs.length - rank xs v+1))
  omega

def test (es : List E) : Nat → X → X → Bool
  | 0, x, y => decide (v x = v y)
  | n+1, x, y => decide (v x = v y) && es.all fun e => test es n (u x e) (u y e)

theorem check (es : List E) (allEvents : ∀ e, e ∈ es) (listed : ∀ x, x ∈ xs) (x y : X) :
    test u v es (xs.length-rank xs v) x y = true ↔ future u v x = future u v y := by
  have t (n : Nat) (a b : X) : test u v es n a b = true ↔ untilD u v n a b := by
    induction n generalizing a b with
    | zero =>
      simp only [test,decide_eq_true_eq]
      constructor
      · intro h w m
        cases w
        · exact h
        · simp at m
      · exact fun h => h [] (by simp)
    | succ n ih =>
      rw [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,next]
      simp [ih,allEvents]
  exact (t _ x y).trans (cutoff u v xs listed x y)
end History53

#print axioms History53.eqCode
#print axioms History53.next
#print axioms History53.propagate
#print axioms History53.canonical
#print axioms History53.plateau
#print axioms History53.strict
#print axioms History53.split
#print axioms History53.growth
#print axioms History53.cutoff
#print axioms History53.check
