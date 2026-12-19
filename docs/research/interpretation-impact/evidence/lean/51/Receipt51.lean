import Verify51
namespace Receipt51
open Text31 Source48 Books51 Verify51 Separate47 Grid49 Compact30 Evidence45 ByKey46 Source42
variable {K J W V Q B U L : Type} (D : W → Prop) (law : W → Claim K → Prop)
  (b : W → Book K J) (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
abbrev State := {x : W × (Q → B) // valid D R x}
abbrev Query (names : List Head) := {a : Head // a ∈ names}
def target (names : List Head) (z : State D R) (a : Query names) := answer law z.val.1 a.val
def read (z : State D R) := z.val.2
def prior (z : State D R) := v z.val.1

theorem onStates (names : List Head) (contains : ∀ x, D x → ∀ a, answer law x a → a ∈ names) :
    reliable D (answer law) v R S ↔
      exactAt (fun _ => True) (target D law R names) (prior D v R) (read D R) S := by
  constructor
  · intro h x y _ _ k
    exact funext fun a => congrFun (h x.val y.val x.property y.property k) a.val
  · intro h x y dx dy e
    have f := h ⟨x,dx⟩ ⟨y,dy⟩ trivial trivial e
    change answer law x.1 = answer law y.1
    exact funext fun a => propext
      ⟨fun u => (Iff.of_eq (congrFun f ⟨a,contains _ dx.1 _ u⟩)).mp u,
       fun u => (Iff.of_eq (congrFun f ⟨a,contains _ dy.1 _ u⟩)).mpr u⟩

variable (p : Nat → Stream → Bool) (z : Stream → W × (Q → B))
    (o : Nat → Stream → U) (names : List Head) [DecidableEq U] (r : Nat → Nat)
    [DecidableEq L] (d : File (State D R × Query names) L) (seed : L) (rules : List (F L))

/-- The gate certifies information sufficiency. A proposed positive and
negative ledger needs faithful rows, consistent keys and coverage as well. -/
theorem report (fit : ∀ x, D x → Fit (law x) (b x))
    (cat : ∀ x, D x → namesAll names (b x)) (c : Coding D v R S p z o)
    (wid : ∀ n, width p (vector b z names) o n (r n)) (nest : nested (domain p))
    (pass : ∃ n, check p (vector b z names) o n (r n) = true)
    (keys : Master47.coherent (read D R) S (prior D v R) d)
    (labels : Master47.faithful (target D law R names) d)
    (proposed : State D R × Query names → Prop) :
    certificate d seed rules proposed proposed ↔
      proposed = Master47.goal (target D law R names) ∧
        ∀ x, seen d true x = true ∨ seen d false x = true := by
  have h := (finiteGate D law b v R S p z o names r fit cat c wid nest).mp pass
  have e := (whole _ _ _ _ _ _ fit).mpr h
  have keep : ∀ x, D x → ∀ a, answer law x a → a ∈ names := by
    intro x dx a h
    apply memberTitle names (b x) (cat x dx) a
    change emits (b x) a
    rw [bookExact _ _ (fit _ dx)]
    exact h
  exact Master47.checkReport _ _ _ _ _ seed rules keys labels
    ((onStates D law v R S names keep).mp e) proposed

omit [DecidableEq U] [DecidableEq L] in
/-- Completeness of the positive/negative ledger is required on the chosen
question type. We restrict it to the catalog using a subtype. -/
theorem insufficient (contains : ∀ x, D x → ∀ a, answer law x a → a ∈ names)
    (bad : ¬reliable D (answer law) v R S)
    (keys : Master47.coherent (read D R) S (prior D v R) d)
    (labels : Master47.faithful (target D law R names) d) :
    ¬matchesFile d (Master47.goal (target D law R names)) := by
  intro e
  exact bad ((onStates _ _ _ _ _ names contains).mpr
    ((Master47.fileIff _ _ _ _ _ keys labels).mp e))
end Receipt51

#print axioms Receipt51.onStates
#print axioms Receipt51.report
#print axioms Receipt51.insufficient
