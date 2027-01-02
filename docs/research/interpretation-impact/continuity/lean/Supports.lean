import Chronicle
namespace Supports
open Chronicle
variable {N R : Type}
-- Root atoms include version, scope and polarity. A rule is a complete
-- bundle of premises. Different rules for n are disjunctive alternatives.
structure Net (R N : Type) where
  direct : N → R → Prop
  rule : N → (N → Prop) → Prop

inductive Valid (g : Net R N) (live : R → Prop) : N → Prop where
  | leaf {n r} : g.direct n r → live r → Valid g live n
  | step {n ps} : g.rule n ps → (∀ p, ps p → Valid g live p) → Valid g live n

variable (g : Net R N)
theorem enlarge {a b : R → Prop} (inc : ∀ r, a r → b r) {n} (ok : Valid g a n) :
    Valid g b n := by
  induction ok with
  | leaf atR h => exact .leaf atR (inc _ h)
  | step s _ ih => exact .step s ih

-- A cut must intersect every working support, not just one old proof.
def Cut (init dead : R → Prop) (n : N) :=
  ∀ s : R → Prop, (∀ r, s r → init r) → Valid g s n → ∃ r, s r ∧ dead r

theorem cut_iff (init dead : R → Prop) (n : N) :
    Cut g init dead n ↔ ¬ Valid g (fun r => init r ∧ ¬ dead r) n := by
  constructor
  · intro h ok
    obtain ⟨_,u,v⟩ := h _ (fun _ x => x.1) ok
    exact u.2 v
  · intro fail s sub ok
    apply Classical.byContradiction
    intro no
    apply fail
    exact enlarge g (fun r t => ⟨sub r t,fun d => no ⟨r,t,d⟩⟩) ok

def dropped (es : List (Event R)) (r : R) := ∃ e ∈ es, ¬e.1 r
theorem retained_iff (init : R → Prop) (es : List (Event R)) :
    retained init es = fun r => init r ∧ ¬dropped es r := by
  funext r
  exact propext (and_congr_right fun _ =>
    ⟨fun a ⟨e,m,k⟩ => k (a e m),fun no e m => Classical.byContradiction fun k => no ⟨e,m,k⟩⟩)

theorem propagate (init : R → Prop) (es : List (Event R)) (n : N) :
    ¬Valid g (retained init es) n ↔ Cut g init (dropped es) n := by
  rw [cut_iff,retained_iff]

-- For partial logs, intersection of the root sets is only a lower bound.
def required (init : R → Prop) (possible : List (Event R) → Prop) (n : N) :=
  ∃ es, possible es ∧ Cut g init (dropped es) n

theorem minimal (init : R → Prop) (possible : List (Event R) → Prop)
    (ask : N → Prop) :
    (∀ n, ¬ ask n → ∀ es, possible es → Valid g (retained init es) n) ↔
      ∀ n, required g init possible n → ask n := by
  constructor
  · rintro ok n ⟨es,h,c⟩
    exact Classical.byContradiction fun no => (propagate g init es n).2 c (ok n no es h)
  · intro h n skip es a
    exact Classical.byContradiction fun fail =>
      skip (h n ⟨es,a,(propagate g init es n).1 fail⟩)

theorem carry (init : R → Prop) (es : List (Event R)) {n}
    (ok : Valid g (retained init es) n) : Valid g (now init es) n :=
  enlarge g (fun r t => (replay init es r).2 (.inl t)) ok

-- Old clearance needs its OWN signature. New alternative proofs are not that signature.
theorem scope (src : Nat → Event R) (a len : Nat) (xs : List (Nat × Event R))
    (chain : linked src a (a+len) xs) (init : R → Prop) (n : N) :
    (¬Valid g (retained init (xs.map Prod.snd)) n) ↔
      Cut g init (dropped ((fetch src a len).map Prod.snd)) n := by
  rw [propagate,supplied src a len xs chain dropped]

def alt : Net Bool Unit := ⟨fun _ _ => True, fun _ _ => False⟩
theorem witnesses :
    (∀ b : Bool, Valid alt (fun r => r = b) ()) ∧
    ¬Valid alt (fun r => ∀ b : Bool, r = b) () := by
  refine ⟨fun b => .leaf (r := b) trivial rfl,?_⟩
  intro h
  cases h with
  | leaf _ p => exact Bool.noConfusion ((p false).symm.trans (p true))
  | step p _ => exact p.elim

def loopNet : Net Unit Unit :=
  ⟨fun _ _ => False,fun _ ps => ps ()⟩
theorem unfounded (n : Unit) : ¬ Valid loopNet (fun _ => True) n := by
  intro h
  induction h with
  | leaf d _ => exact d
  | step d _ ih => exact ih () d
end Supports
