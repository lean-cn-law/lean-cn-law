import Search59
namespace Fixed59
def cuts (n : Nat) := (List.range (n-1)).map Nat.succ
def Agree (qs : List Nat) (i j : Nat) := ∀ c ∈ qs, (i < c ↔ j < c)
def Separates (qs : List Nat) (n : Nat) :=
  ∀ i j, i < n → j < n → Agree qs i j → i = j

theorem member (c n : Nat) : c ∈ cuts n ↔ 0 < c ∧ c < n := by
  cases c with
  | zero => simp [cuts]
  | succ k =>
    simp [cuts]
    omega
theorem decisive (qs : List Nat) (n : Nat) :
    Separates qs n ↔ cuts n ⊆ qs := by
  constructor
  · intro h c mc
    obtain ⟨p,l⟩ := (member c n).mp mc
    apply Classical.byContradiction
    intro no
    have e : Agree qs (c-1) c := by
      intro a ma
      have ne : a ≠ c := fun eq => no (eq ▸ ma)
      omega
    have := h (c-1) c (by omega) l e
    omega
  · intro sub i j hi hj e
    by_cases h : i < j
    · have := e j (sub ((member j n).mpr ⟨by omega,hj⟩))
      omega
    by_cases l : j < i
    · have := e i (sub ((member i n).mpr ⟨by omega,hi⟩))
      omega
    omega

theorem length (n : Nat) : (cuts n).length = n-1 := by simp [cuts]
theorem unique (n : Nat) : (cuts n).Nodup := by
  exact Mask59.nodup_map_on Nat.succ (List.range (n-1)) List.nodup_range (fun _ _ _ _ h => Nat.succ.inj h)

theorem bound (qs : List Nat) (n : Nat) (h : Separates qs n) : n-1 ≤ qs.length := by
  rw [← length]
  exact List.Nodup.length_le_of_subset (unique n) ((decisive qs n).mp h)
def Selects (qs rs : List Nat) (n m : Nat) :=
  ∀ i j a b, i < n → j < m → a < n → b < m →
     Agree qs i a → Agree rs j b → (i,j) = (a,b)
theorem pair (qs rs : List Nat) (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    Selects qs rs n m ↔ Separates qs n ∧ Separates rs m := by
  constructor
  · intro h
    exact ⟨fun i j a b eq => congrArg Prod.fst (h i 0 j 0 a hm b hm eq (fun _ _ => Iff.rfl)),
      fun i j a b eq => congrArg Prod.snd (h 0 i 0 j hn a hn b (fun _ _ => Iff.rfl) eq)⟩
  · exact fun ⟨l,r⟩ i j a b hi hj ha hb x y =>
      Prod.ext (l i a hi ha x) (r j b hj hb y)

theorem minimum (n m : Nat) (hn : 0 < n) (hm : 0 < m) :
    Selects (cuts n) (cuts m) n m ∧
    (cuts n).length + (cuts m).length = (n-1) + (m-1) ∧
    ∀ q r, Selects q r n m → (n-1)+(m-1) ≤ q.length+r.length := by
  refine ⟨(pair _ _ _ _ hn hm).mpr
    ⟨(decisive _ _).mpr (List.Subset.refl _),(decisive _ _).mpr (List.Subset.refl _)⟩,
    by rw [length,length],?_⟩
  intro q r h
  have a := (pair q r n m hn hm).mp h
  exact Nat.add_le_add (bound _ _ a.1) (bound _ _ a.2)
end Fixed59
#print axioms Fixed59.member
#print axioms Fixed59.decisive
#print axioms Fixed59.length
#print axioms Fixed59.unique
#print axioms Fixed59.bound
#print axioms Fixed59.pair
#print axioms Fixed59.minimum
