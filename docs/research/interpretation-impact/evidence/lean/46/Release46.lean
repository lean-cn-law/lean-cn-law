import Cut45
import Stress45
namespace Release46
open Source42 Back42 Forward43 Bridge42 Hull44 Env41 Link41 Source40 Cert40 Text31
open Evidence45 Synthesis44 Cut45
variable {W X Q T K J Z : Type}
theorem release [DecidableEq Z] [DecidableEq (W × Head)] (p : Panel X Q) (law : W → Prop) (code : W → X)
    (target : W → Head → Prop) (d : X → Front T K J)
    (facts : W → J → Prop) (bits : X → J → Bool)
    (e : Evidence p law code)
    (atom : ∀ w, law w → ∀ j, bits (code w) j = true ↔ facts w j)
    (anchor : W × Head)
    (file : File (W × Head) Z) (trust : matchesFile file (scope law target))
    (xs : List (W × Head)) (pool : List (F (W × Head)))
    (test : splitTest file xs anchor pool (report code d facts))
    (auth : ∀ w a, law w → code w ∈ p.seed →
      report code d facts (w,a) → seen file true (w,a) = true)
    (done : pending (emit (fun x => result (d x) (bits x)) p.seed)
      (emit (fun x => result (d x) (bits x)) (Cert40.hi p)) = []) :
    feasible (book (build anchor (marks file xs))) ∧
    ∀ a, (∃ w, law w ∧ target w a) ↔ a ∈ emit (fun x => result (d x) (bits x)) p.seed :=
  jointRelease p law code target d facts bits e atom anchor (marks file xs)
    (low file) (high file) (posProof file trust) (negProof file trust) (possible file xs)
    pool test.1 test.2 auth done

theorem certificate [DecidableEq Z] [DecidableEq X] (file : File X Z)
    {t : X → Prop} (trust : matchesFile file t) (xs : List X) (anchor : X)
    (pool : List (F X)) (r permit : X → Prop) :
    (splitTest file xs anchor pool r ∧ (∀ x, permit x → seen file true x = true)) ↔
      (∀ x, ¬r x → x ∈ xs) ∧ (∀ u, matchesFile file u →
        (∀ x, u x → r x) ∧ (∀ x, permit x → u x)) := by
  rw [robust file xs anchor pool r trust,← exactO6 file trust permit]
  exact ⟨fun h => ⟨h.1.1,fun u m => ⟨h.1.2 u m,h.2 u m⟩⟩,
    fun h => ⟨⟨h.1,fun u m => (h.2 u m).1⟩,fun u m => (h.2 u m).2⟩⟩
end Release46

#print axioms Release46.release
#print axioms Release46.certificate
