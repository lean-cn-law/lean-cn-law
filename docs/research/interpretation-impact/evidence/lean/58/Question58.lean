import Decide58
import Basis58
namespace Question58
open Local58
variable {W A F K : Type}

-- An ambiguous condition refers to a particular semantic question, not just its word.
inductive Cell (A : Type) where
  | known (v : Bool)
  | ask (addr : A)
  deriving DecidableEq, Repr

def val (e : Env A) : Cell A → Bool
  | .known v => v
  | .ask a => e a

def need : Cell A → List A
  | .known _ => []
  | .ask a => [a]

theorem use (c : Cell A) : Depends (need c) (fun u => val u c) := by
  intro u v eq
  cases c with
  | known _ => rfl
  | ask a => exact eq a (by simp [need])

-- With arbitrary independent answers every difference in address or known bit can matter.
theorem discern (a b : Cell A) : (∀ e, val e a = val e b) ↔ a = b := by
  classical
  constructor
  · intro h
    cases a with
    | known x =>
      cases b with
      | known y => exact congrArg Cell.known (h (fun _ => false))
      | ask y =>
        have e : x = !x := h (fun _ => !x)
        cases x <;> contradiction
    | ask x =>
      cases b with
      | known y =>
        have e : (!y) = y := h (fun _ => !y)
        cases y <;> contradiction
      | ask y =>
        have eq := h (fun a => decide (a = x))
        have yx : y = x := by simpa [val] using eq.symm
        exact congrArg Cell.ask yx.symm
  · rintro rfl _
    rfl

inductive Q (F : Type) where
  | basic (a : F)
  | no (p : Q F)
  | join (p q : Q F)
  | any (p q : Q F)
  | unlessQ (p exceptionQ : Q F)
  deriving Repr

def support : Q F → List F
  | .basic a => [a]
  | .no p => support p
  | .join p q | .any p q | .unlessQ p q => support p ++ support q

def answer (r : F → Bool) : Q F → Bool
  | .basic a => r a
  | .no p => !(answer r p)
  | .join p q => answer r p && answer r q
  | .any p q => answer r p || answer r q
  | .unlessQ p q => answer r p && !(answer r q)

theorem congr (r s : F → Bool) (p : Q F)
    (same : ∀ a ∈ support p, r a = s a) : answer r p = answer s p := by
  induction p with
  | basic a => exact same a (by simp [support])
  | no q ih => exact congrArg Bool.not (ih same)
  | join p q hp hq | any p q hp hq | unlessQ p q hp hq =>
    have l := hp (fun a m => same a (List.mem_append.mpr (.inl m)))
    have r := hq (fun a m => same a (List.mem_append.mpr (.inr m)))
    simp only [answer,l,r]

def ask (field : W → F → Cell A) (p : Q F) (w : W) (u : Env A) :=
  answer (fun t => val u (field w t)) p
def foot (field : W → F → Cell A) (p : Q F) (w : W) :=
  (support p).flatMap fun t => need (field w t)

theorem exactFrame (field : W → F → Cell A) (p : Q F) (w : W) :
    Depends (foot field p w) (ask field p w) := by
  intro f g h
  apply congr
  intro t m
  exact use (field w t) f g (fun a ma => h a (List.mem_flatMap.mpr ⟨t,m,ma⟩))

-- For a fixed list of licensed leaves all Boolean combinations preserve the key
-- exactly when each licensed leaf does. The right side includes the atomic probes.
theorem allPrograms (field : W → F → Cell A) (licensed : F → Prop) (key : W → K) :
    (∀ a, licensed a → Class57.Stable key (fun w => field w a)) ↔
      ∀ p : Q F, (∀ a ∈ support p, licensed a) → ∀ u : Env A,
        Class57.Stable key (fun w => ask field p w u) := by
  constructor
  · intro h p hp u x y eq
    exact congr _ _ p (fun a m => congrArg (val u) (h a (hp a m) x y eq))
  · intro h a ha x y eq
    apply (discern _ _).mp
    exact fun u => h (.basic a) (by simpa [support] using ha) u x y eq

-- The cost of comparing two worlds depends on the union of their actual addresses.
theorem checkProgram [DecidableEq A] (field : W → F → Cell A) (p : Q F)
    (allow : A → Bool → Bool) {base : Env A} (valid : Decide58.global allow base)
    {key : W → K} {adj : W → W → Prop} (con : Fiber58.Connected adj key) :
    (∀ x y, adj x y → key x = key y →
      Decide58.merge allow (foot field p) (ask field p) x y = true) ↔
      ∀ e, Decide58.global allow e → Class57.Stable key (fun w => ask field p w e) :=
  Decide58.edgeIff allow valid (exactFrame field p) con

-- Boolean synthesis is relative to the chosen features, not a proof of their sufficiency.
theorem compileIff [DecidableEq A] {B : Type} (fields : W → B → Bool)
    (atoms : List B) (full : ∀ b, b ∈ atoms) (field : W → F → Cell A) (p : Q F)
    (allow : A → Bool → Bool) {base : Env A} (valid : Decide58.global allow base)
    {adj : W → W → Prop} (con : Fiber58.Connected adj fields) :
    (∀ x y, adj x y → fields x = fields y →
      Decide58.merge allow (foot field p) (ask field p) x y = true) ↔
      ∀ e, Decide58.global allow e →
        Basis58.Expressible true fields (fun w => ask field p w e) := by
  rw [checkProgram field p allow valid con]
  exact forall_congr' fun e => forall_congr' fun _ =>
    (Basis58.expressibleIff fields (.falsum rfl) atoms full _).symm
end Question58
#print axioms Question58.use
#print axioms Question58.discern
#print axioms Question58.congr
#print axioms Question58.exactFrame
#print axioms Question58.allPrograms
#print axioms Question58.checkProgram
#print axioms Question58.compileIff
