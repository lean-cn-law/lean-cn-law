import Syntax50
import Basis50
namespace Anchor50
open Text31 Lex31 Syntax50 Basis50 Source40
variable {K J : Type}
abbrev Tok (K : Type) := Token (Mark K)
abbrev Reading (K : Type) := List (Tok K) × Cue K

structure Rule (K J : Type) where
  title : Head
  span : List Char
  field : K → Text16.Phrase J
  scope : Cue K → Bool
  dicts : List (List (Tok K))

def grammar (h : Head) (scope : Cue K → Bool) (ts : List (Mark K)) :=
  ((parse ts.length ts).filter scope).map fun c => (h,c)
def front (r : Rule K J) (d : List (Tok K)) : Front (Mark K) K J :=
  ⟨d,r.span,grammar r.title r.scope,r.field⟩
def form (r : Rule K J) (p : Reading K) :=
  render p.1 = r.span ∧ spell p.2 = p.1.map Token.sense ∧ r.scope p.2 = true
def uses (p : Reading K) (f : Tok K) := f ∈ p.1
def generated (r : Rule K J) (p : Reading K) :=
  ∃ d ∈ r.dicts, generate (form r) uses (fun t => t ∈ d) p
def run (r : Rule K J) (bits : J → Bool) :=
  r.dicts.flatMap fun d => result (front r d) bits
def truth (r : Rule K J) (facts : J → Prop) (k : K) := Text16.means facts (r.field k)
def meansAt (title : Head) (E : Reading K → Prop) (v : K → Prop) (a : Head) :=
  a = title ∧ ∃ p, E p ∧ raw v p.2

theorem grammarExact (h : Head) (s : Cue K → Bool) (ts : List (Mark K))
    (a : Head) (c : Cue K) :
    (a,c) ∈ grammar h s ts ↔ a = h ∧ spell c = ts ∧ s c = true := by
  constructor
  · intro e
    obtain ⟨z,m,eq⟩ := List.mem_map.mp e
    cases eq
    exact ⟨rfl,(forest _ _).mp (List.mem_filter.mp m).1,(List.mem_filter.mp m).2⟩
  · rintro ⟨rfl,t,g⟩
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨(forest _ _).mpr t,g⟩,rfl⟩

theorem surface (r : Rule K J) (bits : J → Bool) (facts : J → Prop)
    (atom : ∀ j, bits j = true ↔ facts j) (a : Head) :
    a ∈ run r bits ↔ meansAt r.title (generated r) (truth r facts) a := by
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨d,m,t⟩
    obtain ⟨w,e,s,c,g,hit⟩ := (compileCorrect (front r d) facts bits atom a).mp t
    obtain ⟨head,line,ok⟩ := (grammarExact _ _ _ a c).mp g
    exact ⟨head,(w,c),⟨d,m,⟨e,line,ok⟩,s⟩,hit⟩
  · rintro ⟨head,⟨w,c⟩,⟨d,m,⟨e,line,ok⟩,s⟩,hit⟩
    exact ⟨d,m,(compileCorrect (front r d) facts bits atom a).mpr
      ⟨w,e,s,c,(grammarExact _ _ _ a c).mpr ⟨head,line,ok⟩,hit⟩⟩

/-- Conditions asked of the externally justified relation E, separately
from parse soundness and the compiled answers. -/
structure Ground (r : Rule K J) (E : Reading K → Prop) (v : K → Prop)
    (bits : J → Bool) : Prop where
  structureOk : ∀ p, E p → form r p
  canRead : ∀ p, E p → ∃ d ∈ r.dicts, ∀ t, uses p t → t ∈ d
  noCross : ∀ d ∈ r.dicts, ∀ p, form r p → (∀ t, uses p t → t ∈ d) → E p
  atoms : ∀ k, Text16.means (fun j => bits j = true) (r.field k) ↔ v k

theorem relation (r : Rule K J) (E : Reading K → Prop) (v : K → Prop) (bits : J → Bool)
    (g : Ground r E v bits) : generated r = E := by
  apply funext
  intro p
  apply propext
  constructor
  · rintro ⟨d,m,sp,t⟩
    exact g.noCross d m p sp t
  · intro h
    obtain ⟨d,m,t⟩ := g.canRead p h
    exact ⟨d,m,g.structureOk p h,t⟩

theorem faithful (r : Rule K J) (E : Reading K → Prop) (v : K → Prop) (bits : J → Bool)
    (g : Ground r E v bits) (a : Head) : a ∈ run r bits ↔ meansAt r.title E v a := by
  rw [surface r bits (fun j => bits j = true) (fun _ => Iff.rfl),relation _ _ _ _ g]
  have e : truth r (fun j => bits j = true) = v := funext fun k => propext (g.atoms k)
  rw [e]

/-- A false parse assembled solely from individually needed tokens rules out
every single-dictionary realization with the fixed surface and scope policy. -/
theorem oneInsufficient (r : Rule K J) (E : Reading K → Prop)
    (mix : ∃ p, contamination (form r) uses E p)
    (d : List (Tok K)) (one : r.dicts = [d]) : generated r ≠ E := by
  intro e
  apply ((representable (form r) uses E).mp ?_).2 mix
  refine ⟨fun t => t ∈ d,?_⟩
  rw [← e]
  funext p
  simp [generated,one]
end Anchor50

#print axioms Anchor50.grammarExact
#print axioms Anchor50.surface
#print axioms Anchor50.relation
#print axioms Anchor50.faithful
#print axioms Anchor50.oneInsufficient
