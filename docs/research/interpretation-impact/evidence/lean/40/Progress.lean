import Certificate
namespace Stop40
open Cert40
variable {A X W Q B V : Type}

/-- Retire a row permanently only after a lower witness or exclusion.
    No-new-action is a reported obstruction, never a proof of equality. -/
def remains [DecidableEq A] (l u : Nat → List A) (n : Nat) (a : A) :=
  decide (a ∈ u n ∧ a ∉ l n)
def track [DecidableEq A] (l u : Nat → List A) (n : Nat) :=
  (pending (l 0) (u 0)).filter (remains l u n)
theorem tracked [DecidableEq A] (l u : Nat → List A)
    (up : ∀ n k, n ≤ k → ∀ a ∈ l n, a ∈ l k)
    (down : ∀ n k, n ≤ k → ∀ a ∈ u k, a ∈ u n) (n : Nat) (a : A) :
    a ∈ track l u n ↔ a ∈ u n ∧ a ∉ l n := by
  simp only [track,List.mem_filter,remains,decide_eq_true_eq,pendingSpec]
  exact ⟨And.right,fun p => ⟨⟨down 0 n (Nat.zero_le n) _ p.1,
    fun m => p.2 (up 0 n (Nat.zero_le n) _ m)⟩,p⟩⟩

theorem drops [DecidableEq A] (l u : Nat → List A)
    (up : ∀ n k, n ≤ k → ∀ a ∈ l n, a ∈ l k)
    (down : ∀ n k, n ≤ k → ∀ a ∈ u k, a ∈ u n) (n : Nat)
    (resolved : ∃ a, a ∈ u n ∧ a ∉ l n ∧ (a ∉ u (n+1) ∨ a ∈ l (n+1))) :
    (track l u (n+1)).length < (track l u n).length := by
  have eq : track l u (n+1) = (track l u n).filter (remains l u (n+1)) := by
    unfold track
    rw [List.filter_filter]
    have h : (fun a => remains l u (n+1) a && remains l u n a) = remains l u (n+1) := by
      funext a
      cases z : remains l u (n+1) a with
      | false => simp
      | true =>
        have v := of_decide_eq_true z
        have prev : remains l u n a = true := decide_eq_true
          ⟨down n _ (Nat.le_succ n) a v.1,fun m => v.2 (up n _ (Nat.le_succ n) a m)⟩
        simp [prev]
    rw [h]
  rw [eq,List.length_filter_lt_length_iff_exists]
  obtain ⟨a,yes,no,why⟩ := resolved
  refine ⟨a,(tracked _ _ up down n a).mpr ⟨yes,no⟩,fun h => ?_⟩
  have k := of_decide_eq_true h
  exact why.elim (fun f => f k.1) k.2

/-- At most the initial number of distinct disputed labels until equality
    OR a step with a concrete residual but no label retired. -/
theorem endOrStall [DecidableEq A] (l u : Nat → List A)
    (up : ∀ n k, n ≤ k → ∀ a ∈ l n, a ∈ l k)
    (down : ∀ n k, n ≤ k → ∀ a ∈ u k, a ∈ u n) :
    ∃ n, n ≤ (pending (l 0) (u 0)).length ∧
      ((∀ a ∈ u n, a ∈ l n) ∨
       ((∃ a, a ∈ u n ∧ a ∉ l n) ∧ ∀ a ∈ u n, a ∉ l n → a ∈ u (n+1) ∧ a ∉ l (n+1))) := by
  classical
  let done := fun n => (∀ a ∈ u n, a ∈ l n) ∨
       ((∃ a, a ∈ u n ∧ a ∉ l n) ∧ ∀ a ∈ u n, a ∉ l n → a ∈ u (n+1) ∧ a ∉ l (n+1))
  have prog : ∀ n, ¬ Limit20.closedAt (fun n (_ : Unit) => done n)
      (fun _ _ => True) n → (track l u (n+1)).length < (track l u n).length := by
    intro n h
    apply drops l u up down n
    apply Classical.byContradiction
    intro miss
    apply h
    intro _ _
    by_cases ex : ∃ a, a ∈ u n ∧ a ∉ l n
    · refine .inr ⟨ex,fun a p m => ⟨?_,?_⟩⟩
      · exact Classical.byContradiction fun t => miss ⟨a,p,m,.inl t⟩
      · exact fun t => miss ⟨a,p,m,.inr t⟩
    · exact .inl fun a p => Classical.byContradiction fun q => ex ⟨a,p,q⟩
  obtain ⟨n,k,h⟩ := Limit20.budget _ _ (fun n => (track l u n).length) prog
  exact ⟨n,Nat.le_trans k List.filter_sublist.length_le,h () trivial⟩

/-- Finite external design. One explicit separating question per adverse pair,
    or return the actual pair for which the entire menu fails. -/
def solve (hit : A → Q → Bool) (menu : List Q) : List A → Except A (List Q)
  | [] => .ok []
  | a::xs => match menu.find? (hit a) with
    | none => .error a
    | some q => (solve hit menu xs).map (List.cons q)

def audited (hit : A → Q → Bool) (menu xs : List Q) (rows : List A) :=
  xs.length ≤ rows.length ∧ (∀ q ∈ xs, q ∈ menu) ∧
  ∀ a ∈ rows, ∃ q ∈ xs, hit a q = true

theorem solved (hit : A → Q → Bool) (menu : List Q) (rows : List A) :
    match solve hit menu rows with
    | .ok xs => audited hit menu xs rows
    | .error a => a ∈ rows ∧ ∀ q ∈ menu, hit a q ≠ true := by
  induction rows with
  | nil => simp [solve,audited]
  | cons a rest ih =>
    rw [solve]
    cases h : menu.find? (hit a) with
    | none => exact ⟨List.mem_cons_self, List.find?_eq_none.mp h⟩
    | some q =>
      have good := List.find?_some h
      have inside := List.mem_of_find?_eq_some h
      cases g : solve hit menu rest with
      | error b =>
        rw [g] at ih
        exact ⟨List.mem_cons_of_mem _ ih.1,ih.2⟩
      | ok ys =>
        rw [g] at ih
        refine ⟨Nat.succ_le_succ ih.1,fun u m => ?_,fun b m => ?_⟩
        · rcases List.mem_cons.mp m with rfl|u
          · exact inside
          · exact ih.2.1 _ u
        · rcases List.mem_cons.mp m with rfl|b
          · exact ⟨q,List.mem_cons_self,good⟩
          · obtain ⟨w,j,k⟩ := ih.2.2 _ b
            exact ⟨w,List.mem_cons_of_mem _ j,k⟩

theorem decisive [DecidableEq B] (s bad : W → Prop) (view : W → V) (extra : W → Q → B)
    (rows : List (W × W)) (menu : List Q)
    (indexed : ∀ x y, (x,y) ∈ rows ↔ s x ∧ s y ∧ view x = view y ∧ bad x ∧ ¬bad y) :
    match solve (fun xy q => decide (extra xy.1 q ≠ extra xy.2 q)) menu rows with
    | .ok qs => qs.length ≤ rows.length ∧ (∀ q ∈ qs, q ∈ menu) ∧
      Observe39.exactTest s bad (fun w => (view w,fun q : {q // q ∈ qs} => extra w q.val))
    | .error xy => xy ∈ rows ∧
      ¬Observe39.exactTest s bad (fun w => (view w,fun q : {q // q ∈ menu} => extra w q.val)) := by
  let test := fun (xy : W × W) q => decide (extra xy.1 q ≠ extra xy.2 q)
  have proof := solved test menu rows
  cases h : solve test menu rows with
  | ok qs =>
    rw [h] at proof
    refine ⟨proof.1,proof.2.1,(Observe39.external s bad view extra (· ∈ qs)).mpr ?_⟩
    intro x y a b eq yes no
    obtain ⟨q,m,r⟩ := proof.2.2 _ ((indexed x y).mpr ⟨a,b,eq,yes,no⟩)
    exact ⟨q,m,of_decide_eq_true r⟩
  | error xy =>
    rw [h] at proof
    obtain ⟨a,b,eq,yes,no⟩ := (indexed xy.1 xy.2).mp proof.1
    refine ⟨proof.1,fun perfect => ?_⟩
    obtain ⟨q,m,r⟩ := (Observe39.external s bad view extra (· ∈ menu)).mp perfect _ _ a b eq yes no
    exact proof.2 q m (decide_eq_true r)
def collisions [DecidableEq V] (worlds : List W) (bad : W → Bool) (view : W → V) :=
  worlds.flatMap fun x => (worlds.filter fun y =>
    decide (view x = view y ∧ bad x = true ∧ ¬bad y = true)).map fun y => (x,y)

theorem index [DecidableEq V] (worlds : List W) (bad : W → Bool) (view : W → V) (x y : W) :
    (x,y) ∈ collisions worlds bad view ↔
      x ∈ worlds ∧ y ∈ worlds ∧ view x = view y ∧ bad x = true ∧ ¬bad y = true := by
  simp only [collisions,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,m,j,⟨k,z⟩,rfl,rfl⟩
    exact ⟨m,k,z⟩
  · rintro ⟨i,j,z⟩
    exact ⟨x,i,y,⟨j,z⟩,rfl,rfl⟩

theorem finite [DecidableEq V] [DecidableEq B] (worlds : List W) (bad : W → Bool)
    (view : W → V) (extra : W → Q → B) (menu : List Q) :
    let rows := collisions worlds bad view
    match solve (fun xy q => decide (extra xy.1 q ≠ extra xy.2 q)) menu rows with
    | .ok qs => qs.length ≤ rows.length ∧ (∀ q ∈ qs, q ∈ menu) ∧
      Observe39.exactTest (· ∈ worlds) (fun w => bad w = true)
        (fun w => (view w,fun q : {q // q ∈ qs} => extra w q.val))
    | .error xy => xy ∈ rows ∧
      ¬Observe39.exactTest (· ∈ worlds) (fun w => bad w = true)
        (fun w => (view w,fun q : {q // q ∈ menu} => extra w q.val)) :=
  decisive _ _ view extra _ menu (index worlds bad view)
end Stop40

#print axioms Stop40.tracked
#print axioms Stop40.drops
#print axioms Stop40.endOrStall
#print axioms Stop40.solved
#print axioms Stop40.decisive
#print axioms Stop40.index
#print axioms Stop40.finite
