import Align62
import Master62
/-!
Weaker, locally exact bridge. The law and the derivation do not need to agree
pointwise for the scoped observable questions. They need matching witnesses
in each direction, in each admissible pool. Missing coverage has a counter-test.
-/
namespace Warrant62
open Align62 Core62 Durable62 Isolation62 Release62
variable {W G K I A : Type} {B : (W → Prop) → Prop} {e : K → W → Prop}
    {q t : G → W → Prop} {o : G → Prop} {p : W → Prop}

theorem shift (h : Same B e p q t) (inc : Up e p) :
    (Prior B p q o ↔ Prior B p t o) ∧ (Seen B p q o ↔ Seen B p t o) ∧
    (Uniform B e q o p ↔ Uniform B e t o p) := by
  have cmp (X) (x : B X) : Exact X p q o ↔ Exact X p t o :=
    Align62.enough h inc (fun _ z => z) x
  refine ⟨?_,?_,?_⟩
  · exact ⟨fun a X x => ⟨(a X x).1,(cmp X x).mp (a X x).2⟩,
      fun a X x => ⟨(a X x).1,(cmp X x).mpr (a X x).2⟩⟩
  · exact ⟨fun a => ⟨a.1,fun X x v => (cmp X x).mp (a.2 X x v)⟩,
      fun a => ⟨a.1,fun X x v => (cmp X x).mpr (a.2 X x v)⟩⟩
  · exact ⟨fun a r m z X x v => (Align62.enough h m z x).mp (a r m z X x v),
      fun a r m z X x v => (Align62.enough h m z x).mpr (a r m z X x v)⟩

/-- Exact semantic license for *all* further positive filters on the given
scope. It need not be necessary just for one preselected output. -/
theorem weakest (S : Prop) :
    (S → Same B e p q t) ↔
    (S → ∀ r, Up e r → ∀ X, B X → ∀ g,
      (Out X (fun w => p w ∧ r w) q g ↔ Out X (fun w => p w ∧ r w) t g)) :=
  ⟨fun a k => precise.mp (a k),fun a k => precise.mpr (a k)⟩

open Derive61 Compile61
variable [DecidableEq G]
theorem release (ps : List (List W)) (gs : List G) (r : W → Bool) (out : G → Bool)
    (ws : List W) (ts : List K) (obs : K → W → Bool)
    (src : W → List (Block I)) (lex : W → Lex I A G) (fact : W → A → Bool)
    (law : G → W → Prop) (fam : (W → Prop) → Prop)
    (pools : ∀ X, fam X ↔ Machine62.Family ps X)
    (allG : ∀ g, g ∈ gs) (allK : ∀ k, k ∈ ts) (allW : ∀ w, w ∈ ws)
    (inc : Up (Scan62.allowed obs) (Scan62.says r))
    (licensed : Same fam (Scan62.allowed obs) (Scan62.says r)
      (fun g w => Derives (legal (src w) (lex w)) (fact w) g) law) :
    let ans := fun g w => engine (src w) (lex w) (fact w) g
    let report := Scan62.says out
    let scope := Scan62.says r
    (Gate62.before ps gs ans out r = true ↔ (∃ X, fam X) ∧ Prior fam scope law report) ∧
    (Gate62.now ps gs ans out r = true ↔ Seen fam scope law report) ∧
    (Gate62.later ps gs ans out r ws ts obs = true ↔
      Live fam scope ∧ Uniform fam (Scan62.allowed obs) law report scope) := by
  have m := Master62.certified ps gs r out ws ts obs src lex fact
    (fun g w => Derives (legal (src w) (lex w)) (fact w) g)
    fam pools allG allK allW inc (fun _ _ _ _ _ _ => Iff.rfl)
  obtain ⟨a,b,c⟩ := shift (o := Scan62.says out) licensed inc
  exact ⟨m.1.trans (and_congr_right (fun _ => a)),m.2.1.trans b,
    m.2.2.trans (and_congr_right (fun _ => c))⟩
end Warrant62
