import Ranked

/- Equality codes preserve exact full-field equality. One action means
   refreshing a field for this occurrence, no joint bundles or write cost
   sharing. This counts changed outputs, not the work of discovering them. -/
namespace S3Write
structure Delta where
  prior : Nat
  fresh : Nat
  marked : Bool

abbrev Step := List Delta
def hit (d : Delta) := d.prior != d.fresh
def valid (ds : Step) := ds.all (fun d => d.marked == hit d)
def redo (ds : Step) := ds.map Delta.marked
def pay (bs : List Bool) := (bs.filter id).length

def restore : Step → List Bool → Bool
  | [], [] => true
  | d :: ds, b :: bs => (b || !hit d) && restore ds bs
  | _, _ => false

theorem upper (ds : Step) (ok : valid ds = true) :
    restore ds (redo ds) = true := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨eqv,rest⟩ := Bool.and_eq_true_iff.mp ok
    have eq : d.marked = hit d := beq_iff_eq.mp eqv
    change ((d.marked || !hit d) && restore ds (redo ds)) = true
    rw [ih rest,eq]
    cases hit d <;> rfl

theorem lower (ds : Step) (ok : valid ds = true) (bs : List Bool)
    (h : restore ds bs = true) :
    pay (redo ds) ≤ pay bs := by
  induction ds generalizing bs with
  | nil => simp [pay,redo]
  | cons d ds ih =>
    cases bs with
    | nil => simp [restore] at h
    | cons b bs =>
      obtain ⟨eqv,rest⟩ := Bool.and_eq_true_iff.mp ok
      have eq : d.marked = hit d := beq_iff_eq.mp eqv
      obtain ⟨pivot,keep⟩ := Bool.and_eq_true_iff.mp h
      have t := ih rest bs keep
      change pay (d.marked :: redo ds) ≤ _
      rw [eq]
      cases b <;> cases a : hit d <;> simp [pay,a] at pivot t ⊢ <;> omega

def cost (rounds : List Step) := (rounds.map (fun d => pay (redo d))).sum
def feasible : List Step → List (List Bool) → Bool
  | [], [] => true
  | d :: ds, b :: bs => restore d b && feasible ds bs
  | _, _ => false

theorem minimum (rounds : List Step) (ok : rounds.all valid = true) :
    feasible rounds (rounds.map redo) = true ∧
    ∀ q, feasible rounds q = true → cost rounds ≤ (q.map pay).sum := by
  induction rounds with
  | nil => exact ⟨rfl,fun _ _ => Nat.zero_le _⟩
  | cons d ds ih =>
    obtain ⟨good,rest⟩ := Bool.and_eq_true_iff.mp ok
    have t := ih rest
    refine ⟨?_,?_⟩
    · simp [feasible,upper d good,t.1]
    · rintro (_|⟨b,bs⟩) h
      · simp [feasible] at h
      obtain ⟨one,many⟩ := Bool.and_eq_true_iff.mp h
      simpa only [cost,List.map_cons,List.sum_cons] using
        Nat.add_le_add (lower d good b one) (t.2 bs many)
end S3Write
