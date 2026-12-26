import Tree58
namespace Closure59
open Tree58
variable {N : Type}

-- Provenance marks do not affect truth. Negative premises must be explicit atoms.
structure Book (N : Type) where
  rules : Grammar N Nat
  ban : List (List N)

def Extends (s : List N) (v : N → Prop) : Prop := ∀ n ∈ s, v n
def Keeps (b : Book N) (v : N → Prop) : Prop :=
  ∀ r ∈ b.rules, Extends r.needs v → v r.head
def Avoids (b : Book N) (v : N → Prop) : Prop :=
  ∀ c ∈ b.ban, ¬Extends c v
def Model (b : Book N) (v : N → Prop) : Prop := Keeps b v ∧ Avoids b v
def add (s : List N) (b : Book N) : Grammar N Nat :=
  b.rules ++ s.map (fun x => ⟨x,[],[]⟩)

theorem consequence {b : Book N} {s : List N} {v : N → Prop}
    (rules : Keeps b v) (seed : Extends s v) {x : N} (h : Derives (add s b) x) : v x := by
  induction h with
  | node r mr _ ih =>
    rcases List.mem_append.mp mr with old|fact
    · exact rules r old ih
    · obtain ⟨a,m,e⟩ := List.mem_map.mp fact
      subst r
      exact seed a m

variable [DecidableEq N] (b : Book N) (s : List N)
def close : List N := productive (add s b)
abbrev In (x : N) : Prop := x ∈ close b s

theorem seedKept : Extends s (In b s) := by
  intro x mx
  refine (exactProductive _ _).mpr (.node ⟨x,[],[]⟩ ?_ ?_)
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,mx,rfl⟩))
  · simp

theorem kept : Keeps b (In b s) := by
  intro r mr all
  exact (exactProductive _ _).mpr (.node r (List.mem_append.mpr (.inl mr))
    fun a ma => (exactProductive _ _).mp (all a ma))

theorem below {v : N → Prop} (h : Keeps b v) (p : Extends s v) {x : N}
    (hx : In b s x) : v x := consequence h p ((exactProductive _ _).mp hx)

def allowed : Bool := b.ban.all fun c => !(c.all fun x => decide (x ∈ close b s))

theorem allowedIff : allowed b s = true ↔ Model b (In b s) := by
  have check : allowed b s = true ↔ Avoids b (In b s) := by
    simp [allowed,Avoids,Extends,In,List.all_eq_true]
  rw [check]
  exact ⟨fun h => ⟨kept b s,h⟩,And.right⟩

theorem existsModel : allowed b s = true ↔ ∃ v, Model b v ∧ Extends s v := by
  constructor
  · intro h
    exact ⟨_,(allowedIff b s).mp h,seedKept b s⟩
  · rintro ⟨v,h,p⟩
    refine (allowedIff b s).mpr ⟨kept b s,?_⟩
    exact fun c m bad => h.2 c m (fun x hx => below b s h.1 p (bad x hx))

theorem refute (y : N) :
    (allowed b s = true ∧ y ∉ close b s) ↔
      ∃ v, Model b v ∧ Extends s v ∧ ¬ v y := by
  constructor
  · rintro ⟨h,no⟩
    exact ⟨_,(allowedIff b s).mp h, seedKept b s,no⟩
  · rintro ⟨v,h,p,no⟩
    exact ⟨(existsModel b s).mpr ⟨v,h,p⟩, fun m => no (below b s h.1 p m)⟩

def entails (y : N) : Bool := !allowed b s || decide (y ∈ close b s)

theorem entailsIff (y : N) :
    entails b s y = true ↔ ∀ v, Model b v → Extends s v → v y := by
  constructor
  · intro h v m p
    have eq := (existsModel b s).mpr ⟨v,m,p⟩
    exact below b s m.1 p (by simpa [entails,eq] using h)
  · intro h
    cases t : allowed b s with
    | false => simp [entails,t]
    | true =>
      have q : y ∈ close b s := h _ ((allowedIff b s).mp t) (seedKept b s)
      simp [entails,q]
end Closure59
#print axioms Closure59.consequence
#print axioms Closure59.seedKept
#print axioms Closure59.kept
#print axioms Closure59.below
#print axioms Closure59.allowedIff
#print axioms Closure59.existsModel
#print axioms Closure59.refute
#print axioms Closure59.entailsIff
