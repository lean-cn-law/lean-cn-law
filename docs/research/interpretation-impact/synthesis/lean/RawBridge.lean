import Worst

/- A closed universe, NOT a factual claim that all registered suppliers
   passed qualification. Delete from that ceiling, or recompute from
   observed raw qualification bits. Equality of list membership suffices
   for counted length only after distinctness is established. -/
namespace S3Raw
open RuleGauge.Contest S3Ask S3Delta S3Port S3Tree S2Route

def fresh (a : Alternatives) (v : Status) : Alternatives :=
  {a with qualified := a.qualified.filter v}

theorem mem_count (a : Alternatives) (v : Status) (i : Nat) :
    i ∈ (fresh a v).counted ↔ i ∈ (project a v).counted := by
  rw [counted_live]
  simp only [fresh,Alternatives.counted,alive,fromAlt,List.mem_filter,List.mem_eraseDups,decide_eq_true_eq]
  simp [and_comm,and_assoc]
  intro _ _
  exact ⟨of_decide_eq_true,decide_eq_true⟩

theorem same_length (a : Alternatives) (v : Status) :
    (fresh a v).counted.length = (project a v).counted.length := by
  exact Nat.le_antisymm
    (length_bound (roster_unique (fresh a v)) (fun i hi => (mem_count a v i).mp hi))
    (length_bound (roster_unique (project a v)) (fun i hi => (mem_count a v i).mpr hi))

theorem same_pool (a : Alternatives) (v : Status) :
    (fresh a v).pool = (project a v).pool := by
  rw [project,pool]
  simp only [fresh, Alternatives.pool,List.filter_filter]
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  by_cases q : i ∈ a.qualified
  · by_cases off : i ∈ a.unavailable
    · simp [off]
    · simp [q,missing,Alternatives.counted,off,and_comm]
  · simp [q]

theorem same_replace (a : Alternatives) (v : Status) :
    (fresh a v).replace = (project a v).replace := by
  unfold Alternatives.replace Alternatives.meets
  rw [same_pool,same_length]
  rfl

def recalc (x : Input) (v : Status) :=
  dispose x.file x.matter x.stage x.impact (fresh x.roster v) x.loss

theorem full_equals_local (x : Input) : recalc x = run x := by
  funext v
  apply Classical.byContradiction
  intro h
  exact ((dispose_changes ..).mp h).2.2.2.2 (same_replace _ _)

-- Exact transfer of both minima to the raw-qualification interface.
theorem both (x : Input) (v : Status) (c : List Nat) (pos : 0 < x.roster.threshold) :
    (let certRaw := fun q => ∀ u, agree v u (c ++ q) → recalc x u = recalc x v
     (∃ q, certRaw q ∧ q.length = budget x v c) ∧
       ∀ q, certRaw q → budget x v c ≤ q.length) ∧
    (solves (fun u => agree v u c) (recalc x) (advance x v c).length ∧
       ∀ n, solves (fun u => agree v u c) (recalc x) n → (advance x v c).length ≤ n) := by
  rw [full_equals_local]
  exact ⟨minimum x v c pos,adaptive_minimum x v c pos⟩

-- An omitted entrant breaks the ceiling, even with no change to the
-- remaining statuses. Rebuild the relevant universe before using a bound.
def small : Input := {bench with roster := ⟨[1,2],3,1,[2],[]⟩}
def larger : Input := {small with roster := ⟨[1,2,3],3,1,[2],[]⟩}

theorem omitted :
    let a : Status := fun _ => true
    let b : Status := fun i => !(i == 3)
    advance small a [] = [] ∧ recalc small a = recalc small b ∧
      recalc larger a ≠ recalc larger b ∧ advance larger a [1,2] = [3] := by
  decide

end S3Raw
