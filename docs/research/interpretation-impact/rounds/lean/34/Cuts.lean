namespace Cuts34
open Delta34
abbrev Cut := List Gate × List Gate
def place (c : Cut) (x : Bool) := run c.2 (!(run c.1 x))
def passes (c : Cut) := ∀ g ∈ c.2, live g = true
def splits : List Gate → List Cut
  | [] => [([],[])]
  | a::xs => ([],a::xs) :: (splits xs).map (fun c => (a::c.1,c.2))
theorem full (xs l r : List Gate) : (l,r) ∈ splits xs ↔ l ++ r = xs := by
  induction xs generalizing l with
  | nil => simp [splits]
  | cons a xs ih =>
    cases l with
    | nil => simp [splits]
    | cons b l =>
      simp [splits,ih]
      exact ⟨fun h => ⟨h.2.symm,h.1⟩,fun h => ⟨h.2,h.1.symm⟩⟩
theorem runAppend (l r : List Gate) (x : Bool) :
    run (l ++ r) x = run r (run l x) := by simp [run]
theorem effective (cs : List Gate) (c : Cut) (m : c ∈ splits cs) (x : Bool) :
    place c x ≠ run cs x ↔ passes c := by
  rcases c with ⟨l,r⟩
  have eq := (full cs l r).mp m
  rw [←eq,runAppend]
  change run r (!(run l x)) ≠ run r (run l x) ↔ _
  rw [visible]
  exact ⟨And.left,fun p => ⟨p,by cases run l x <;> decide⟩⟩
theorem boolCompare (a b v : Bool) :
    (a = b) ↔ (a ≠ v ↔ b ≠ v) := by
  cases a <;> cases b <;> cases v <;> decide
theorem same (cs : List Gate) (c d : Cut) (m : c ∈ splits cs) (n : d ∈ splits cs) (x : Bool) :
    place c x = place d x ↔ (passes c ↔ passes d) := by
  rw [boolCompare _ _ (run cs x),effective cs c m,effective cs d n]
theorem choices (cs : List Gate) (allow : Cut → Prop) (x : Bool) :
    (∀ c ∈ splits cs, allow c → ∀ d ∈ splits cs, allow d → place c x = place d x) ↔
    (∀ c ∈ splits cs, allow c → ∀ d ∈ splits cs, allow d → (passes c ↔ passes d)) := by
  constructor
  · intro h c m a d n b
    exact (same cs c d m n x).mp (h c m a d n b)
  · intro h c m a d n b
    exact (same cs c d m n x).mpr (h c m a d n b)
theorem allSame (cs : List Gate) (x : Bool) :
    (∀ c ∈ splits cs, place c x = !(run cs x)) ↔ ∀ g ∈ cs, live g = true := by
  constructor
  · intro h
    have m := (full cs [] cs).mpr rfl
    have t := (effective cs ([],cs) m x).mp (by
      rw [h _ m]
      cases run cs x <;> decide)
    exact t
  · intro h c m
    rcases c with ⟨l,r⟩
    have eq := (full cs l r).mp m
    have ok : ∀ g ∈ r, live g = true := by
      intro g a
      apply h
      rw [←eq]
      exact List.mem_append_right _ a
    rw [←eq,runAppend]
    exact (relocation r).mpr ok (run l x)
theorem contested (cs : List Gate) (x : Bool) :
    (∃ c ∈ splits cs, ∃ d ∈ splits cs, place c x ≠ place d x) ↔
       ∃ g ∈ cs, live g = false := by
  constructor
  · rintro ⟨c,m,d,n,h⟩
    apply Classical.byContradiction
    intro no
    have ok : ∀ g ∈ cs, live g = true := by
      intro g t
      cases a : live g with
      | true => rfl
      | false => exact (no ⟨g,t,a⟩).elim
    exact h (((allSame cs x).mpr ok c m).trans ((allSame cs x).mpr ok d n).symm)
  · rintro ⟨g,m,v⟩
    have l := (full cs [] cs).mpr rfl
    have r := (full cs cs []).mpr (List.append_nil _)
    refine ⟨(_, _),l,(_,_),r,?_⟩
    intro eq
    have p := ((same cs _ _ l r x).mp eq).mpr (by simp [passes])
    exact Bool.noConfusion (v.symm.trans (p g m))
theorem everyCutRecorded (cs : List Gate) : (splits cs).length = cs.length + 1 := by
  induction cs with
  | nil => rfl
  | cons _ xs h => simp [splits,h]
end Cuts34

#print axioms Cuts34.full
#print axioms Cuts34.runAppend
#print axioms Cuts34.effective
#print axioms Cuts34.boolCompare
#print axioms Cuts34.same
#print axioms Cuts34.choices
#print axioms Cuts34.allSame
#print axioms Cuts34.contested
#print axioms Cuts34.everyCutRecorded
