import Delta

/- A question is whether one previously counted ID remains available.
   The roster and its recommendation predicate are frozen. No question
   may report the result itself. No completeness assumption on real files. -/
namespace S3Ask
open RuleGauge.Contest S3Delta S2Route
abbrev Status := Nat → Bool

structure Port where
  ids : List Nat
  k : Nat
  nominated : Status

def alive (p : Port) (v : Status) := p.ids.filter v
def candidates (p : Port) := p.ids.filter p.nominated
def can (p : Port) (v : Status) :=
  p.k ≤ (alive p v).length ∧ ∃ x ∈ candidates p, v x = true

def agree (v u : Status) (q : List Nat) := ∀ n ∈ q, u n = v n
def fixes (p : Port) (v : Status) (q : List Nat) :=
  ∀ u, agree v u q → (can p u ↔ can p v)

def low (v : Status) (q : List Nat) : Status :=
  fun i => if i ∈ q then v i else false
def high (v : Status) (q : List Nat) : Status :=
  fun i => if i ∈ q then v i else true

theorem smaller {u v : Status} (p : Port) (h : ∀ i, u i = true → v i = true) :
    can p u → can p v := by
  rintro ⟨len,x,hx,hv⟩
  have sub : (alive p u).length ≤ (alive p v).length := by
    unfold alive
    rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
    exact List.countP_mono_left (fun i _ => h i)
  exact ⟨Nat.le_trans len sub,x,hx,h x hv⟩

theorem answers_low (v : Status) (q : List Nat) : agree v (low v q) q :=
  fun i h => by simp [low,h]

theorem answers_high (v : Status) (q : List Nat) : agree v (high v q) q :=
  fun i h => by simp [high,h]

theorem sandwich {v u : Status} {q : List Nat} (h : agree v u q) (p : Port) :
    (can p (low v q) → can p u) ∧ (can p u → can p (high v q)) := by
  constructor
  · apply smaller
    intro x
    by_cases b : x ∈ q
    · simp [low,b,h x b]
    · simp [low,b]
  · apply smaller
    intro x
    by_cases b : x ∈ q
    · simp [high,b,h x b]
    · simp [high,b]

theorem endpoints (p : Port) (v : Status) (q : List Nat) :
    fixes p v q ↔ (can p (high v q) → can p (low v q)) := by
  constructor
  · intro test yes
    exact (test _ (answers_low v q)).mpr ((test _ (answers_high v q)).mp yes)
  · intro cover u hu
    have a := sandwich hu p
    have b := sandwich (v := v) (u := v) (q := q) (fun _ _ => rfl) p
    exact ⟨fun ok => b.1 (cover (a.2 ok)),fun ok => a.1 (cover (b.2 ok))⟩

theorem positive (p : Port) (v : Status) (q : List Nat) (ok : can p v) :
    fixes p v q ↔ can p (low v q) :=
  ⟨fun t => (t _ (answers_low v q)).mpr ok,fun t => (endpoints ..).mpr (fun _ => t)⟩

theorem negative (p : Port) (v : Status) (q : List Nat) (no : ¬can p v) :
    fixes p v q ↔ ¬can p (high v q) :=
  ⟨fun t h => no ((t _ (answers_high v q)).mp h),
   fun t => (endpoints ..).mpr (fun h => False.elim (t h))⟩

-- The two extreme inputs need not themselves be feasible under constraints.
-- When that happens the interval implication is sufficient, not necessary.
theorem sound_restricted (p : Port) (v : Status) (q : List Nat) (d : Status → Prop)
    (test : can p (high v q) → can p (low v q)) :
    ∀ u, d u → agree v u q → (can p u ↔ can p v) :=
  fun _ _ h => (endpoints ..).mpr test _ h

def duo : Port := ⟨[1,2],1,fun _ => true⟩
def oneOfTwo (v : Status) := v 1 ≠ v 2

theorem constrained :
    (∃ v, oneOfTwo v) ∧ (∀ v, oneOfTwo v → can duo v) ∧
    ¬ fixes duo (fun i => i == 1) [] := by
  refine ⟨⟨fun i => i == 1,by unfold oneOfTwo; decide⟩,?_,?_⟩
  · intro v h
    unfold oneOfTwo at h
    cases a : v 1 <;> cases b : v 2 <;>
      simp_all [can,duo,alive,candidates]
  · intro h
    have w := (endpoints ..).mp h
    simp [can,duo,alive,candidates,low,high] at w

-- Link to the actual upstream computation. The roster has ALREADY
-- undergone grouping, deduplication and prior exclusions.
def fromAlt (a : Alternatives) : Port :=
  ⟨a.counted,a.threshold,fun i => decide (i ∈ a.recommended ∧ i ≠ a.original)⟩
def missing (a : Alternatives) (v : Status) := a.counted.filter (fun x => !(v x))
def project (a : Alternatives) (v : Status) := exclude a (missing a v)

theorem counted_live (a : Alternatives) (v : Status) :
    (project a v).counted = alive (fromAlt a) v := by
  unfold project
  rw [counted]
  apply List.filter_congr
  intro i hi
  cases h : v i <;> simp [missing,hi,h]

theorem candidates_live (a : Alternatives) (v : Status) :
    poolOK (project a v) ↔ ∃ x ∈ candidates (fromAlt a), v x = true := by
  rw [project,survives]
  have eq : ∀ n, n ∈ a.pool ↔ n ∈ candidates (fromAlt a) := by
    intro n
    simp [pool_iff,candidates,fromAlt,Alternatives.counted,and_comm,and_left_comm,and_assoc]
  apply exists_congr
  intro n
  rw [eq]
  by_cases hn : n ∈ candidates (fromAlt a)
  · have hm : n ∈ a.counted := (List.mem_filter.mp hn).1
    simp [missing,hm]
  · simp [hn]

theorem connected (a : Alternatives) (v : Status) (pos : 0 < a.threshold) :
    (project a v).replace = true ↔ can (fromAlt a) v := by
  rw [eligible,candidates_live]
  have n : 0 < (project a v).threshold := pos
  simp only [countOK,n,true_and,counted_live]
  rfl

theorem complaint (e : Evidence) (s : Subject) (t : Phase) (i : Impact)
    (a : Alternatives) (loss : Bool) (pos : 0 < a.threshold)
    (g : clearFor e) (sp : s = .procedure ∨ s = .result)
    (tp : t = .named ∨ t = .signed) (ip : i ≠ .none) (v u : Status) :
    dispose e s t i (project a v) loss = dispose e s t i (project a u) loss ↔
      (can (fromAlt a) v ↔ can (fromAlt a) u) := by
  rw [← connected a v pos,← connected a u pos,← Bool.eq_iff_iff]
  have h := dispose_changes e s t i (project a v) (project a u) loss
  constructor
  · intro eq
    exact Classical.byContradiction fun ne => (h.mpr ⟨g,sp,tp,ip,ne⟩) eq
  · intro eq
    exact Classical.byContradiction fun ne => (h.mp ne).2.2.2.2 eq

end S3Ask
