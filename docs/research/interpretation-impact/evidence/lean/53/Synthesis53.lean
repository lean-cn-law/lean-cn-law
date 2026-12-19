import Targets53
import External51
import Groups48
import Gap52
import FiniteBasis50
import Packet53
namespace Synthesis53
open Text31 Source48 Books51 Verify51 Receipt51 Ledger51 Evidence45 Frontier53 Submit53
open Compact30 Limit49 Grid49 Source42 Batches53
variable {K J W V Q B L U I : Type} (D : W → Prop) (law : W → Claim K → Prop)
  (b : W → Book K J) (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
  (names : List Head) (xs : List (State D R)) (g : List (List (State D R)))
  [DecidableEq L] (d : File (Entry D R names) L)
  (seed : L) (rules : List (F L))
  [DecidableEq U] (p : Nat → Stream → Bool) (z : Stream → W × (Q → B))
  (o : Nat → Stream → U) (r : Nat → Nat)

include seed rules in
/-- The finite representative check on a given ledger coincides with
eventual uniform separation, accurate signed coverage and a live observation.
The catalog and observation identity are parameters of both routes. -/
theorem gate (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (cover : represents D b v R S names xs)
    (plan : Grouped xs (stamp D v R S) g) (k : keys D v R S names d.key)
    (a : Query names) (u : V) (t : Q → B)
    (locate : State D R → Bool)
    (hit : ∀ x ∈ xs, locate x = true ↔ v x.val.1 = u ∧ ∀ q, S q → x.val.2 q = t q)
    (c : Coding D v R S p z o)
    (wid : ∀ n, width p (vector b z names) o n (r n)) (nest : nested (domain p)) :
    Frontier53.run D b R names xs g d locate = true ↔
      (∃ n, check p (vector b z names) o n (r n) = true) ∧
      labelled D law R names d ∧ complete D R names d ∧ ∃ x, admits D v R S x u t := by
  rw [Frontier53.audit D law b v R S names xs g d seed rules fit cat cover plan k a u t locate hit,
      submitted _ _ _ _ _ _ _ _ _ _ fit cat k,
      finiteGate D law b v R S p z o names r fit cat c wid nest,← whole D law b v R S fit]

omit [DecidableEq L] in
/-- Exact multi-answer certification has a different criterion. It is
valid even if one of the observation fibers supports distinct complete sets. -/
theorem alternatives (inner : Nat → List (List Bool))
    (fit : ∀ x, D x → Fit (law x) (b x)) (c : Coding D v R S p z o)
    (cat : ∀ x, D x → namesAll names (b x))
    (wid : ∀ n, width p (vector b z names) o n (r n)) (nest : nested (domain p))
    (x : Stream) (real : actual (domain p) x)
    (sound : ∀ n, ∀ a ∈ inner n, Joint51.external D law v R S names (z x) a)
    (grow : ∀ i j, i ≤ j → ∀ a ∈ inner i, a ∈ inner j) :
    (∃ n, Lookup51.stop p (vector b z names) o (Joint51.transcript o x) r inner n = true ∧
      ∀ a, Joint51.listed names (inner n) a ↔
        ∃ w, valid D R w ∧ packet v S w = packet v S (z x) ∧ answer law w.1 = a) ↔
    ∀ a, Joint51.external D law v R S names (z x) a → ∃ j, a ∈ inner j := by
  rw [← Joint51.eventual D law b v R S p z o names r inner fit c wid nest x real grow]
  constructor
  · rintro ⟨n,h,_⟩
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨n,h,Joint51.fullSets D law b v R S p z o names r inner fit c cat wid x real sound n h⟩

omit [DecidableEq L] [DecidableEq U] in
/-- Adversarial failures of k sources, a paid adaptive interface, and
controlled-law answers. The valid joint list must include every admissible
transcript, also when a query is not asked. The prior observation is fixed. -/
theorem paid (f : W → Q → Bool) (dep : I → Q → Prop) (budget : Nat)
    (qs : List Q) (price : Q → Nat) (ws : List (W × (Q → Bool)))
    (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (listOK : ∀ w, w ∈ ws ↔ valid D
      (Fault38.possible f (fun q => q ∈ qs) (Groups48.masks dep budget)) w) :
    Groups48.threshold D (answer law) f (fun q => q ∈ qs) dep (2 * budget) ↔
      ∃ k t, Bridge52.optimize b names qs price ws = some (k,t) ∧
      Tree52.good Prod.snd (Bridge52.answerBits b names) price qs ws k t ∧
      ∀ j, Tree52.doable Prod.snd (Bridge52.answerBits b names) price qs ws j → k ≤ j := by
  rw [← Groups48.correction]
  unfold Groups48.robust
  rw [Groups48.reportBridge]
  constructor
  · exact Bridge52.cheapest D law b _ names qs price ws fit cat listOK
  · rintro ⟨k,t,h,w,_⟩
    exact (Bridge52.allPool D law b _ names qs ws fit cat listOK).mp
      (Tree52.noBypass _ _ _ _ _ _ ⟨t,w⟩)
end Synthesis53

#print axioms Synthesis53.gate
#print axioms Synthesis53.alternatives
#print axioms Synthesis53.paid
