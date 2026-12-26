import Merits63
import Essential63
/-!
Generate the least raw coordinate catalogue, for each of two admissibility
relations. Extra coherence assumptions are not licensed by the text here.
-/
namespace Plan63
open Cards63 Merits63 Essential63

def D (strict : Bool) (x : Facts) :=
  allowed x ∧ (strict = true →
    (x .shownNear = true → x .near = true) ∧ (x .shownDefect = true → x .defect = true))
def keep (strict u : Bool) : Fact → Bool
  | .near => !strict
  | .defect => !strict || u
  | _ => true
def plan (strict : Bool) (r : Scheme) (g : Goal) :=
  (keys (formula r g)).filter (keep strict r.narrow)
def padded (strict u : Bool) (x : Facts) (k : Fact) :=
  if keep strict u k then x k else true

theorem neutral {x : Facts} {strict} (h : D strict x) {u} :
    kind (padded strict u x) u = kind x u := by
  cases strict with
  | false => cases u <;> rfl
  | true =>
    obtain ⟨nm,fj⟩ := h.2 rfl
    have m : (x .near && x .shownNear) = x .shownNear := by
      cases z : x .shownNear with
      | false => simp
      | true => simp [nm z]
    have j : (x .defect && x .shownDefect) = x .shownDefect := by
      cases z : x .shownDefect with
      | false => simp
      | true => simp [fj z]
    cases u <;> simp [kind,common,risk,padded,keep,m,j]

theorem safe {x : Facts} {strict} (h : D strict x) (r : Scheme) (g) :
    output (padded strict r.narrow x) r g = output x r g := by
  cases g with
  | configure => exact neutral h
  | block =>
    simp only [output,neutral h]
    cases r.way <;> rfl

theorem upper (strict r g) : FitsTarget (D strict) (fun x => output x r g) (plan strict r g) := by
  intro x y a b m
  change output x r g = output y r g
  rw [← safe a,← safe b,← correct,← correct]
  apply Essential63.enough
  intro k n
  unfold padded
  split
  · exact m k (List.mem_filter.mpr ⟨n,by assumption⟩)
  · rfl

/- A pivot pair for every retained input, constructed without searching the
set of outputs. Positive negative-pole tests must preserve the trace relation. -/
def context (k : Fact) : Facts :=
  match k with
  | .near => fun j => decide (j = .shownNear)
  | .shownNear => fun j => decide (j = .near)
  | .defect => fun _ => false
  | .shownDefect => fun j => decide (j = .defect)
  | .active => fun j => decide (j ∈ [.safety,.requiredStep,.prominent,.once])
  | .through | .requiredStep | .prominent | .once =>
    fun j => decide (j ∈ [.safety,.requiredStep,.prominent,.once,.active,.through])
  | _ => fun _ => false
def witness (u : Bool) (k : Fact) (v : Bool) (j : Fact) : Bool :=
  if j = k then v else if k = .defect ∧ !u then decide (j = .shownDefect)
                      else context k j
theorem alone (u k v w) : ∀ j, j ≠ k → witness u k v j = witness u k w j := by
  intro j n
  simp [witness,n]

instance decD (b : Bool) (x : Facts) : Decidable (D b x) := by
  unfold D allowed
  infer_instance

theorem valid (strict u : Bool) (k : Fact) (b : Bool) (h : keep strict u k = true) :
    D strict (witness u k b) := by
  revert h
  cases strict <;> cases u <;> cases k <;> cases b <;> decide +kernel

theorem changes (r : Scheme) (g k) (h : k ∈ keys (formula r g)) :
    output (witness r.narrow k false) r g ≠ output (witness r.narrow k true) r g := by
  revert h
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;> cases g <;> cases k <;> decide +kernel

theorem essential (strict r g) : ∀ k ∈ plan strict r g,
    Pivot (D strict) (fun x => output x r g) k := by
  intro k m
  obtain ⟨h,i⟩ := List.mem_filter.mp m
  exact ⟨_,_,valid _ _ _ false i,valid _ _ _ true i,alone _ _ _ _,changes r g k h⟩

theorem least (strict r g s) :
    FitsTarget (D strict) (fun x => output x r g) s ↔ plan strict r g ⊆ s :=
  min_iff (upper strict r g) (essential strict r g) s
def count (strict : Bool) (r : Scheme) (g : Goal) : Nat :=
  (if strict then 7 else if r.narrow then 8 else 9) +
    match g with
    | .configure => 0
    | .block => if r.way = .substance then 1 else 4

theorem quote_plan (s : Bool) (r : Scheme) (g : Goal) :
    (plan s r g).Nodup ∧ (plan s r g).length = count s r g := by
  rcases r with ⟨u,v⟩
  cases s <;> cases u <;> cases v <;> cases g <;> decide +kernel

theorem exact_cost (s r g) :
    (∃ t, FitsTarget (D s) (fun x => output x r g) t ∧ t.length = count s r g) ∧
    (∀ t, FitsTarget (D s) (fun x => output x r g) t → count s r g ≤ t.length) := by
  obtain ⟨n,l⟩ := quote_plan s r g
  exact ⟨⟨_,upper s r g,l⟩,fun _ h => l ▸ Essential63.cost n (essential s r g) h⟩
end Plan63
