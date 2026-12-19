import Business62
import Gate62
/-!
The fourth R61 projection. Completed dispatch and timely dispatch are not the
same input. Closing a missing record is a trusted exclusion of completions,
not the mere absence of a log entry. The two-world example is a calibration
fixture, not an outcome asserted for any dispute.
-/
namespace Return62
open Business61 Business62 Kernel61
def status (g t k d : Bool) :=
  let v := ret g t k d
  (answer returnPair v 0,answer returnPair v 1,answer returnPair v 2)
def closedPair (a b sa sb : Bool) :=
  (a = true ∧ b = true) ∨ (a = false ∧ sa = true) ∨ (b = false ∧ sb = true)
def guarantee (g t k d sg st sk sd : Bool) :=
  ∀ a b c z, keeps g sg a → keeps t st b → keeps k sk c → keeps d sd z →
     status a b c z = status g t k d

theorem article11 : ∀ g t k d sg st sk sd : Bool, guarantee g t k d sg st sk sd ↔
    (g = false ∧ sg = true) ∨
    (g = true ∧ closedPair d t sd st ∧ closedPair d k sd sk) := by
  have eq : ∀ g t k d, status g t k d = (g,g && d && t,g && d && k) := pair_exact
  intro g t k d sg st sk sd
  cases g <;> cases t <;> cases k <;> cases d <;>
    simp [guarantee,eq,keeps,closedPair,Bool.forall_bool] <;>
    revert sg st sk sd <;> decide

theorem all_components :
    (∀ st sk, guarantee true false false true false st sk false ↔ st = true ∧ sk = true) ∧
    status true true false true ≠ status true true true true := by
  refine ⟨fun st sk => ?_,?_⟩
  · simp [article11,closedPair]
  · have eq : ∀ g t k d, status g t k d = (g,g && d && t,g && d && k) := pair_exact
    simp [eq]

def both := [false,true]
def pools := [both]
def obs (j k : Bool) := j == k
def report (_ : Bool) := true
def kept (v k : Bool) := v == (status true true k true).2.2
def trigger (v k : Bool) := v == (status true true k true).1

/-- All feasible receipt statuses are asked for. At the two-world stage both
are present. A positive refinement identifying one status loses its opposite. -/
theorem ambiguity :
    Gate62.before pools both kept report report = true ∧
    Gate62.now pools both kept report report = true ∧
    Gate62.later pools both kept report report both both obs = false ∧
    Gate62.now pools both kept report (obs true) = false ∧
    Gate62.now pools both kept (obs true) (obs true) = true := by
  have eq : ∀ g t k d, status g t k d = (g,g && d && t,g && d && k) := pair_exact
  have hk : kept = fun v k => v == k := by funext v k; simp [kept,eq]
  rw [hk]
  decide

theorem fixed_trigger :
    Gate62.before pools both trigger (obs true) report = true ∧
    Gate62.now pools both trigger (obs true) report = true ∧
    Gate62.later pools both trigger (obs true) report both both obs = true := by
  have eq : ∀ g t k d, status g t k d = (g,g && d && t,g && d && k) := pair_exact
  have hk : trigger = fun v _ => v == true := by funext v k; simp [trigger,eq]
  rw [hk]
  decide

/-- A fixed positive vocabulary, the same pool, and the same two answers.
No distinction is allowed in the first language. Adding one tests the old claim. -/
theorem change_language :
    Gate62.later pools both kept report report both [()] (fun _ _ => true) = true ∧
    Gate62.later pools both kept report report both both obs = false := by
  refine ⟨?_,ambiguity.2.2.1⟩
  have eq : ∀ g t k d, status g t k d = (g,g && d && t,g && d && k) := pair_exact
  have hk : kept = fun v k => v == k := by funext v k; simp [kept,eq]
  rw [hk]
  decide

end Return62
