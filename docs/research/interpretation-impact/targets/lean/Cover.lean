import Discover

/- A is a full external answer; it may itself be a set of joint tuples.
   W is the subtype of admissible states, not the ambient product. -/
namespace Cover
variable {W Q K A : Type}

def Has (k : W → K) (eval : W → Q → A) (q : Q) : Prop :=
  ∀ x y, k x = k y → eval x q = eval y q

def Covers (k : W → K) (eval : W → Q → A) (s : Q → Prop) : Prop :=
  ∀ q, s q → Has k eval q

def answers (eval : W → Q → A) (s : Q → Prop) (x : W) (q : Subtype s) :=
  eval x q.val

theorem factors (k : W → K) (eval : W → Q → A) (s : Q → Prop) :
    Covers k eval s ↔ ∀ x y, k x = k y → answers eval s x = answers eval s y := by
  constructor
  · intro h x y he
    funext q
    exact h q.val q.property x y he
  · intro h q hq x y he
    exact congrFun (h x y he) ⟨q,hq⟩

/-- Exact requirement for the audited questions to stand in for every outside question,
    uniformly over possible implementations of an observation interface. -/
theorem external_iff (eval : W → Q → A) (checked external : Q → Prop) :
    (∀ (B : Type) (k : W → B), Covers k eval checked → Covers k eval external) ↔
    Covers (answers eval checked) eval external := by
  constructor
  · intro h
    apply h
    exact (factors _ _ _).mpr (fun _ _ e => e)
  · intro h B k ok q hq x y e
    exact h q hq x y ((factors k eval checked).mp ok x y e)

theorem lost (k : W → K) (eval : W → Q → A) (scope : Q → Prop) :
    ¬ Covers k eval scope ↔
    ∃ q, scope q ∧ ∃ x y, k x = k y ∧ eval x q ≠ eval y q := by
  constructor
  · intro hn
    apply Classical.byContradiction
    intro no
    apply hn
    intro q hq x y he
    exact Classical.byContradiction (fun bad => no ⟨q,hq,x,y,he,bad⟩)
  · rintro ⟨q,hq,x,y,e,ne⟩ ok
    exact ne (ok q hq x y e)

theorem omitted (k : W → K) (eval : W → Q → A) (checked external : Q → Prop)
    (ok : Covers k eval checked) (gap : ¬ Covers k eval external) :
    ∃ q, external q ∧ ¬ checked q ∧
      ∃ x y, k x = k y ∧ answers eval checked x = answers eval checked y ∧
        eval x q ≠ eval y q := by
  obtain ⟨q,hq,x,y,e,ne⟩ := (lost _ _ _).mp gap
  exact ⟨q,hq,fun c => ne (ok q c x y e),x,y,e,(factors _ _ _).mp ok x y e,ne⟩

def Between (lo hi s : Q → Prop) := (∀ q, lo q → s q) ∧ (∀ q, s q → hi q)

theorem interval (k : W → K) (eval : W → Q → A) (lo hi : Q → Prop)
    (b : ∀ q, lo q → hi q) :
    ((∀ s, Between lo hi s → Covers k eval s) ↔ Covers k eval hi) ∧
    ((∀ s, Between lo hi s → ¬ Covers k eval s) ↔ ¬ Covers k eval lo) := by
  exact ⟨⟨fun h => h hi ⟨b,fun _ e => e⟩,fun h _ hs q hq => h q (hs.2 q hq)⟩,
    ⟨fun h => h lo ⟨fun _ e => e,b⟩,fun h _ hs pass => h (fun q hq => pass q (hs.1 q hq))⟩⟩

theorem no_verdict (k : W → K) (eval : W → Q → A) (lo hi : Q → Prop)
    (b : ∀ q, lo q → hi q) (safe : Covers k eval lo) (risk : ¬ Covers k eval hi) :
    ¬ ∃ verdict : Prop, ∀ s, Between lo hi s → (verdict ↔ Covers k eval s) := by
  rintro ⟨v,h⟩
  exact risk ((h hi ⟨b,fun _ e => e⟩).mp ((h lo ⟨fun _ e => e,b⟩).mpr safe))

/-- If the supplied outer directory is not certified, an unobserved Boolean question
    can always split a merged pair. No appeal to finiteness is needed. -/
theorem open_limit (k : W → K) (eval : W → Q → A) (x y : W)
    (diff : x ≠ y) (eq : k x = k y) :
    ∃ p r : W → Option Q → Option A × Bool,
      (∀ w q, p w (some q) = (some (eval w q), false) ∧
        r w (some q) = p w (some q)) ∧ Has k p none ∧ ¬ Has k r none := by
  classical
  let p : W → Option Q → Option A × Bool :=
    fun w q => (q.map (eval w),false)
  let r : W → Option Q → Option A × Bool :=
    fun w q => (q.map (eval w),match q with | none => decide (w = x) | some _ => false)
  refine ⟨p,r,fun _ _ => ⟨rfl,rfl⟩,fun _ _ _ => rfl,?_⟩
  intro h
  have he := congrArg Prod.snd (h x y eq)
  simp [r,Ne.symm diff] at he

/-- Reuse the earlier executable counterexample finder. Negative results are
    scoped to the supplied rows and the supplied list of questions. -/
theorem run_iff [DecidableEq K] [DecidableEq A] (ws : List W)
    (full : ∀ x, x ∈ ws) (k : W → K) (eval : W → Q → A) (qs : List Q)
    (price : W × W → Nat) :
    (∀ q ∈ qs, Discover.search ws k (fun w => eval w q) price = none) ↔
    Covers k eval (· ∈ qs) := by
  constructor
  · intro h q hq x y e
    exact (Discover.search_none _ _ _ _).mp (h q hq) x (full _) y (full _) e
  · intro h q hq
    exact (Discover.search_none _ _ _ _).mpr (fun x _ y _ => h q hq x y)

end Cover

#print axioms Cover.factors
#print axioms Cover.external_iff
#print axioms Cover.lost
#print axioms Cover.omitted
#print axioms Cover.interval
#print axioms Cover.no_verdict
#print axioms Cover.open_limit
#print axioms Cover.run_iff
