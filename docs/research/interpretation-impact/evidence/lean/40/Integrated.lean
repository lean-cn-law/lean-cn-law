import Intake
namespace Integrated40
open Cert40 Source40 Intake40 Text31
variable {W X T K J Q R I V : Type}

/-- A sufficient remote evidence path. It can replace the local test when
    stronger all-pairs separation evidence is available. -/
theorem release [DecidableEq V] (law : W → Prop) (code : W → X)
    (target : W → Head → Prop) (d : X → Front T K J)
    (facts : W → J → Prop) (bits : X → J → Bool)
    (t : Trace Q R I) (dep : Q → R → Prop) (xs seed : List X)
    (qs : List Q) (bad : List (List R)) (f : X → Q → V) (obs : Q → V)
    (domain : ∀ w, law w → code w ∈ xs)
    (anchor : ∀ x ∈ seed, ∃ w, law w ∧ code w = x)
    (base : ∃ x, x ∈ seed)
    (complete : ∀ q i, i ∈ t.probes →
      Pools39.hit (fun i r => t.pool i r = true) (dep q) i → t.hit q i = true)
    (actual : ∀ w, law w → ∃ rs ∈ bad, ∀ q ∈ qs,
      ¬ Fault38.hit dep (· ∈ rs) q → fits f obs q (code w) = true)
    (atom : ∀ w, law w → ∀ j, bits (code w) j = true ↔ facts w j)
    (represented : ∀ w a, law w → target w a → reading (d (code w)) (facts w) a)
    (licensed : ∀ w a, law w → code w ∈ seed →
      reading (d (code w)) (facts w) a → target w a)
    (sep : ∀ x ∈ xs, ∀ z ∈ xs,
      answers (fun i => result (d i) (bits i)) x ≠ answers (fun i => result (d i) (bits i)) z →
        ∀ c ∈ masks t qs bad, ∀ b ∈ masks t qs bad, ∃ q ∈ c, q ∈ b ∧ f x q ≠ f z q) :
    ∀ a, (∃ w, law w ∧ target w a) ↔ a ∈ emit (fun x => result (d x) (bits x)) seed := by
  have e := backed t dep complete xs seed qs bad (fits f obs) law code domain anchor actual
  obtain ⟨x,m⟩ := base
  exact Source40.endToEnd _ law code target d facts bits e atom represented licensed
    (automatic _ _ f obs rfl ⟨x,m,nested e x m⟩ sep)

/-- Joining only after projection over worlds loses the shared witness. -/
def both {A B : Type} (f : X → List A) (g : X → List B) (x : X) :=
  (f x).flatMap fun a => (g x).map fun b => (a,b)
theorem joint {A B : Type} (f : X → List A) (g : X → List B) (xs : List X)
    (a : A) (b : B) :
    (a,b) ∈ emit (both f g) xs ↔ ∃ x ∈ xs, a ∈ f x ∧ b ∈ g x := by
  simp [emit,both]

theorem notSpliced :
    true ∈ emit (fun x => [x]) [true,false] ∧
    false ∈ emit (fun x => [x]) [true,false] ∧
    (true,false) ∉ emit (both (fun x => [x]) (fun x => [x])) [true,false] := by decide
end Integrated40

#print axioms Integrated40.release
#print axioms Integrated40.joint
#print axioms Integrated40.notSpliced
