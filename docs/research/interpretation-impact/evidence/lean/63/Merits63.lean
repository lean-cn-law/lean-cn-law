import Cards63
import Events63
import Business61
import Warrant62

/-!
Independent mathematical specification of the chosen questions, on resolved
facts only.  The licensing of the interpretation by an authority is outside
this equivalence.  Query facets in a pair refer to the SAME reading and facts.
-/
namespace Merits63
open Cards63 Source63 Compile63 Tokens63

def risk (x : Facts) : Bool :=
  x .safety || x .health || x .quality || x .activated || x .tried
def common (x : Facts) := risk x || (x .near && x .shownNear)
def kind (x : Facts) (u : Bool) := common x || (x .defect && (x .shownDefect || u))
def proc (x : Facts) : Bool := x .requiredStep && x .prominent && x .once
def consent (x : Facts) : Reading → Bool
  | .substance => x .active
  | .parallel => x .active && proc x
  | .channel => x .through && proc x
def output (x : Facts) (r : Scheme) : Goal → Bool
  | .configure => kind x r.narrow
  | .block => kind x r.narrow && !consent x r.way
abbrev Pair := Bool × Bool
def joint (x : Facts) (r : Scheme) : Pair := (output x r .configure,output x r .block)
def allowed (x : Facts) := x .through = true → x .active = true
def trace (base : Facts) (es : List Events63.Event) : Facts
  | .active => Events63.A es
  | .through => Events63.H es
  | k => base k
theorem actual (x es) : allowed (trace x es) := Events63.linked es

theorem legalShape (x r) : (joint x r).2 = true → (joint x r).1 = true :=
  fun h => (Bool.and_eq_true _ _ |>.mp h).1

theorem effective (x v) : eval x (confirmed v) = consent x v := by
  cases v <;> simp [confirmed,compliance,eval,consent,proc,Bool.and_assoc]
theorem applies (x u) : eval x (products u) = kind x u := by
  cases u <;> simp [products,eval,kind,common,risk,Bool.or_assoc]
theorem correct (x r g) : eval x (formula r g) = output x r g := by
  cases g with
  | configure => exact applies x _
  | block => simp only [formula,eval,applies,effective,output]

def result (f : Form Fact) (x : Facts) := Kernel61.answer (exportRules (clauses f true)) x ()
theorem preserved (x r g) : result (formula r g) x = output x r g :=
  Bool.eq_iff_iff.mpr ((compiled (formula r g) x true).trans (iff_of_eq
    (congrArg (· = true) (correct x r g))))

theorem from_marks (x r g) :
    (extract sheet r g).map (fun f => result f x) = some (output x r g) := by
  rw [pinned]
  exact congrArg some (preserved x r g)

theorem backwards (x r) :
    result (formula r .block) x =
    Kernel61.answer Business61.noConfirm (Business61.sale (kind x r.narrow) (consent x r.way)) 3 := by
  rw [preserved,Business61.confirm_exact]
  rfl

abbrev World := Facts × Scheme
def printed (z : Pair) (w : World) : Prop :=
  (result (formula w.2 .configure) w.1, result (formula w.2 .block) w.1) = z
def wanted (z : Pair) (w : World) : Prop := joint w.1 w.2 = z
theorem twin (z w) : printed z w ↔ wanted z w := by
  simp only [printed,wanted,joint,preserved]

open Align62 Core62 Durable62 Isolation62 Release62
variable {K : Type} (B : (World → Prop) → Prop) (e : K → World → Prop)
  (p : World → Prop) (o : Pair → Prop)
theorem same_pair : Same B e p printed wanted :=
  ⟨fun _ _ g w h k a => ⟨w,h,k,fun _ l => l,(twin g w).mp a⟩,
   fun _ _ g w h k a => ⟨w,h,k,fun _ l => l,(twin g w).mpr a⟩⟩

/-- All three R62 gates are invariant under this particular compilation.
This equivalence itself does NOT say the gates pass. -/
theorem reuse (hp : Up e p) :
    (Prior B p printed o ↔ Prior B p wanted o) ∧
    (Seen B p printed o ↔ Seen B p wanted o) ∧
    (Uniform B e printed o p ↔ Uniform B e wanted o p) :=
  Warrant62.shift (same_pair B e p) hp
end Merits63
