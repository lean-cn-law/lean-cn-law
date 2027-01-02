import Dynamic
namespace Policy
variable {W Q V : Type} [DecidableEq V] (m : Model W Q V)

def start (d : List W) (b : Nat) (q : Q) :=
  splitAtQ m d q && decide (m.price q ≤ b) &&
    can m (branch m d q true) (b-m.price q) &&
    can m (branch m d q false) (b-m.price q)

theorem start_iff [Inhabited V] (d : List W) (b : Nat) (q : Q) (hq : q ∈ m.menu) :
    start m d b q = true ↔ splitAtQ m d q = true ∧
      ∃ l r, fits m d (.ask q l r) b := by
  simp only [start,Bool.and_eq_true,decide_eq_true_eq,and_assoc,certified]
  constructor
  · rintro ⟨cut,c,⟨l,a⟩,⟨r,z⟩⟩
    obtain ⟨w,hw,_⟩ := ((split_iff m _ _).mp cut).1
    exact ⟨cut,l,r,(ask_iff m d w hw _ _ _ _).2 ⟨hq,c,a,z⟩⟩
  · rintro ⟨cut,l,r,h⟩
    obtain ⟨w,hw,_⟩ := ((split_iff m _ _).mp cut).1
    obtain ⟨_,c,a,z⟩ := (ask_iff m d w hw _ _ _ _).1 h
    exact ⟨cut,c,⟨l,a⟩,⟨r,z⟩⟩

def first (d : List W) (b : Nat) :=
  if flat m d then [] else m.menu.filter (start m d b)

theorem first_iff [Inhabited V] (d : List W) (b : Nat) (q : Q) :
    q ∈ first m d b ↔
      flat m d = false ∧ q ∈ m.menu ∧ splitAtQ m d q = true ∧
      ∃ l r, fits m d (.ask q l r) b := by
  cases h : flat m d with
  | true => simp [first,h]
  | false =>
    simp only [first,h,Bool.false_eq_true,ite_false,List.mem_filter,true_and]
    exact and_congr_right (fun hq => start_iff m d b q hq)

-- Rejecting the predecessor budget is a lower-bound certificate shared
-- by every permissible first question, not just by one proposed tree.
theorem first_optimal [Inhabited V] (d : List W) (b : Nat) (q : Q)
    (best : optimum m d b) (h : q ∈ first m d b) :
    ∃ l r, optimalPlan m d (.ask q l r) b := by
  obtain ⟨_,_,_,l,r,fit⟩ := (first_iff m _ _ _).1 h
  exact ⟨l,r,fit,best.2⟩

end Policy
