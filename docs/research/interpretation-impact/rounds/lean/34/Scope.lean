namespace Scope34
variable {W V K H : Type}
inductive F (K : Type) where
  | atom (k : K)
  | neg (p : F K)
  | both (p q : F K)
  | except (base defeat : F K)
  | box (p : F K)
deriving Repr
structure Model (W K : Type) where
  holds : W → K → Prop
  step : W → W → Prop
def sat (m : Model W K) (x : W) : F K → Prop
  | .atom a => m.holds x a
  | .neg p => ¬sat m x p
  | .both p q => sat m x p ∧ sat m x q
  | .except p q => sat m x p ∧ ¬sat m x q
  | .box p => ∀ y, m.step x y → sat m y p
def tr (rename : K → H) : F K → F H
  | .atom a => .atom (rename a)
  | .neg p => .neg (tr rename p)
  | .both p q => .both (tr rename p) (tr rename q)
  | .except p q => .except (tr rename p) (tr rename q)
  | .box p => .box (tr rename p)
structure Aligned (m : Model W K) (n : Model V H) (rename : K → H)
    (link : W → V → Prop) : Prop where
  atom : ∀ x y, link x y → ∀ k, m.holds x k ↔ n.holds y (rename k)
  forth : ∀ x y, link x y → ∀ u, m.step x u → ∃ v, n.step y v ∧ link u v
  back : ∀ x y, link x y → ∀ v, n.step y v → ∃ u, m.step x u ∧ link u v

theorem transfer {m : Model W K} {n : Model V H} {r : K → H} {L : W → V → Prop}
    (h : Aligned m n r L) (p : F K) (x : W) (y : V) (a : L x y) :
    sat m x p ↔ sat n y (tr r p) := by
  induction p generalizing x y with
  | atom k => exact h.atom x y a k
  | neg p ih => exact not_congr (ih x y a)
  | both p q ip iq => exact and_congr (ip x y a) (iq x y a)
  | except p q ip iq => exact and_congr (ip x y a) (not_congr (iq x y a))
  | box p ih =>
    constructor
    · intro k v sv
      obtain ⟨u,su,t⟩ := h.back x y a v sv
      exact (ih u v t).mp (k u su)
    · intro k u su
      obtain ⟨v,sv,t⟩ := h.forth x y a u su
      exact (ih u v t).mpr (k v sv)
theorem atomRequired (m : Model W K) (n : Model V H) (r : K → H) (x : W) (y : V)
    (h : ∀ p : F K, sat m x p ↔ sat n y (tr r p)) (k : K) :
    m.holds x k ↔ n.holds y (r k) := h (.atom k)
theorem witness (R P : W → Prop) : (¬∀ y, R y → P y) ↔ ∃ y, R y ∧ ¬P y := by
  constructor
  · intro no
    obtain ⟨y,h⟩ := Classical.not_forall.mp no
    exact ⟨y,Classical.byContradiction fun n => h fun a => (n a).elim,fun b => h fun _ => b⟩
  · rintro ⟨_,r,n⟩ h
    exact n (h _ r)
theorem moveNeg (R P : W → Prop) :
    ((¬∀ y, R y → P y) ↔ (∀ y, R y → ¬P y)) ↔
      (∃ x, R x) ∧ (∀ x y, R x → R y → P x → P y) := by
  constructor
  · intro t
    constructor
    · apply Classical.byContradiction
      intro none
      exact t.mpr (fun x r => (none ⟨x,r⟩).elim) fun x r => (none ⟨x,r⟩).elim
    · intro x y rx ry a
      exact Classical.byContradiction fun b => t.mp (fun h => b (h y ry)) x rx a
  · rintro ⟨⟨x,r⟩,same⟩
    exact ⟨fun no y sy p => no fun z sz => same y z sy sz p,fun h k => h x r (k x r)⟩
theorem nonemptyMatters : ¬((¬∀ _ : Bool, False → True) ↔ ∀ _ : Bool, False → ¬True) :=
  fun h => h.mpr (fun _ f => f.elim) fun _ _ => trivial
theorem mixed : (¬∀ b : Bool, b = true) ∧ ¬(∀ b : Bool, ¬b = true) :=
  ⟨fun h => Bool.noConfusion (h false),fun h => h true rfl⟩
theorem negateExcept (P Q : Prop) : (¬(P ∧ ¬Q)) ↔ (¬P ∨ Q) := by
  constructor
  · intro h
    by_cases p : P
    · exact .inr (Classical.byContradiction fun n => h ⟨p,n⟩)
    · exact .inl p
  · rintro (a|a) ⟨p,n⟩
    · exact a p
    · exact n a
theorem scopesDiffer (P Q : Prop) :
    (¬(P ∧ Q) ↔ (¬P ∧ Q)) ↔ Q := by
  constructor
  · intro h
    exact Classical.byContradiction fun n => n (h.mp (fun a => n a.2)).2
  · intro q
    exact ⟨fun h => ⟨fun p => h ⟨p,q⟩,q⟩,fun h a => h.1 a.1⟩
def one : Model Bool Unit := ⟨fun b _ => b = true,fun _ y => y = true⟩
def two : Model Bool Unit := ⟨fun b _ => b = true,fun _ _ => True⟩
theorem forwardOnly :
    (∀ x y, one.step x y → two.step x y) ∧
    (∀ x k, one.holds x k ↔ two.holds x k) ∧
    sat one true (.box (.atom ())) ∧ ¬ sat two true (.box (.atom ())) :=
  ⟨fun _ _ _ => trivial,fun _ _ => Iff.rfl,fun _ h => h,fun h => Bool.noConfusion (h false trivial)⟩
end Scope34

#print axioms Scope34.transfer
#print axioms Scope34.atomRequired
#print axioms Scope34.witness
#print axioms Scope34.moveNeg
#print axioms Scope34.nonemptyMatters
#print axioms Scope34.mixed
#print axioms Scope34.negateExcept
#print axioms Scope34.scopesDiffer
#print axioms Scope34.forwardOnly
