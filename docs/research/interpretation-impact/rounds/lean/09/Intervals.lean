namespace Cuts
-- A finite certificate on every integer interval, with no case-specific
-- constants. Both individual readings are monotone, their difference need not be.
def interval (l h x : Nat) := l ≤ x ∧ x ≤ h
def difference (a b x : Nat) := decide (a ≤ x) != decide (b ≤ x)
def points (l h a x : Nat) := x = l ∨ x = h ∨ x = min h (max l a)
theorem flip (a b x : Nat) (ab : a ≤ b) :
    difference a b x = true ↔ a ≤ x ∧ x < b := by
  by_cases left : a ≤ x <;> by_cases right : b ≤ x <;>
    simp [difference,left,right] <;> omega
theorem hit (l h a b : Nat) (ab : a ≤ b) (lh : l ≤ h) :
    Bracket.seen (difference a b) (interval l h) true ↔
      a < b ∧ l < b ∧ a ≤ h := by
  constructor
  · rintro ⟨x,⟨p,q⟩,e⟩
    have w := (flip a b x ab).mp e
    omega
  · intro w
    exact ⟨max l a,⟨by omega,by omega⟩,(flip _ _ _ ab).mpr (by omega)⟩
theorem miss (l h a b : Nat) (ab : a ≤ b) (lh : l ≤ h) :
    Bracket.seen (difference a b) (interval l h) false ↔
      l < a ∨ b ≤ h := by
  have neg (x) : difference a b x = false ↔ x < a ∨ b ≤ x := by
    rw [← Bool.not_eq_true,flip _ _ _ ab]
    omega
  constructor
  · rintro ⟨x,⟨p,q⟩,e⟩
    have w := (neg x).mp e
    omega
  · rintro (p|q)
    · exact ⟨l,⟨Nat.le_refl _,lh⟩,(neg _).mpr (.inl p)⟩
    · exact ⟨h,⟨lh,Nat.le_refl _⟩,(neg _).mpr (.inr q)⟩

theorem threePoints (l h a b : Nat) (ab : a ≤ b) (lh : l ≤ h) :
    Bracket.sub (points l h a) (interval l h) ∧
    Bracket.exact (difference a b) (points l h a) (interval l h) := by
  constructor
  · intro x hx
    unfold points at hx
    unfold interval
    omega
  · intro bit proof
    cases bit with
    | true =>
      have q := (hit l h a b ab lh).mp proof
      exact ⟨_,.inr (.inr rfl),(flip a b _ ab).mpr (by omega)⟩
    | false =>
      rcases (miss l h a b ab lh).mp proof with left|right
      · refine ⟨l,.inl rfl,?_⟩
        rw [← Bool.not_eq_true, flip a b l ab]
        omega
      · refine ⟨h,.inr (.inl rfl),?_⟩
        rw [← Bool.not_eq_true, flip a b h ab]
        omega

theorem interior (l a b h : Nat) (p : l < a) (q : a < b) (r : b ≤ h) :
    difference a b l = false ∧ difference a b h = false ∧ difference a b a = true := by
  rw [← Bool.not_eq_true,← Bool.not_eq_true,flip a b l (by omega),flip a b h (by omega),
    flip a b a (by omega)]
  omega

-- These thresholds come from two reported death markers and a sliding
-- 48-hour start. This is an arithmetic projection, not a medical premise.
theorem timing (early late t : Nat) :
    (Window.eval t early != Window.eval t late) = difference (early-2880) (late-2880) t := by
  have one (u : Nat) : Window.eval t u = decide (u-2880 ≤ t) := by
    simp [Window.eval,CnLaw.Semantics.WorkInjuryFortyEightHours.deemedSuddenIllness,
      CnLaw.Semantics.WorkInjuryFortyEightHours.withinFortyEightHours,
      CnLaw.Semantics.WorkInjuryFortyEightHours.fortyEightHoursMinutes,
      show u-t ≤ 2880 ↔ u-2880 ≤ t by omega]
  rw [one,one]
  rfl

theorem windowReduction (early late l h : Nat) (e : early ≤ late) (s : l ≤ h) (t : h ≤ early) :
    Bracket.sub (points l h (early-2880)) (fun x => interval l h x ∧ x ≤ early) ∧
    Bracket.exact (fun x => Window.eval x early != Window.eval x late)
      (points l h (early-2880)) (interval l h) := by
  obtain ⟨ok,done⟩ := threePoints l h (early-2880) (late-2880) (by omega) s
  exact ⟨fun x hx => ⟨ok x hx,Nat.le_trans (ok x hx).2 t⟩,by
    simp only [timing early late]; exact done⟩

-- A scope can have holes. The interior probe must then be independently
-- realizable. Choose the first feasible point at or above the smaller cut.
theorem sparse (r : Nat → Prop) (l h a b : Nat) (ab : a ≤ b)
    (lo : r l) (hi : r h) (bounds : ∀ x, r x → interval l h x) :
    let test := fun x => x = l ∨ x = h ∨
      (r x ∧ a ≤ x ∧ ∀ z, r z → a ≤ z → x ≤ z)
    Bracket.sub test r ∧ Bracket.exact (difference a b) test r := by
  dsimp only
  constructor
  · rintro x (rfl|rfl|z)
    · exact lo
    · exact hi
    · exact z.1
  · rintro v ⟨x,rx,hx⟩
    have ll := (bounds x rx).1
    have hh := (bounds x rx).2
    cases v with
    | false =>
      rw [← Bool.not_eq_true,flip _ _ _ ab] at hx
      by_cases k : x < a
      · refine ⟨l,.inl rfl,?_⟩
        rw [← Bool.not_eq_true,flip _ _ _ ab]
        omega
      · refine ⟨h,.inr (.inl rfl),?_⟩
        rw [← Bool.not_eq_true,flip _ _ _ ab]
        omega
    | true =>
      have w := (flip _ _ _ ab).mp hx
      have least (n : Nat) (rn : r n) (an : a ≤ n) :
          ∃ y, r y ∧ a ≤ y ∧ ∀ z, r z → a ≤ z → y ≤ z := by
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases q : ∃ z, r z ∧ a ≤ z ∧ z < n
          · obtain ⟨z,rz,az,nz⟩ := q
            exact ih z nz rz az
          · exact ⟨n,rn,an,fun z rz az => Nat.le_of_not_gt (fun k => q ⟨z,rz,az,k⟩)⟩
      obtain ⟨y,ry,ay,first⟩ := least x rx w.1
      exact ⟨y,.inr (.inr ⟨ry,ay,first⟩),(flip _ _ _ ab).mpr
          ⟨ay,Nat.lt_of_le_of_lt (first x rx w.1) w.2⟩⟩

theorem hole :
    Bracket.seen (difference 1 2) (interval 0 2) true ∧
    ¬Bracket.seen (difference 1 2) (fun x => x = 0 ∨ x = 2) true := by
  refine ⟨⟨1,by unfold interval; decide,rfl⟩,?_⟩
  rintro ⟨x,h,w⟩
  rcases h with rfl|rfl <;> contradiction
end Cuts

#print axioms Cuts.flip
#print axioms Cuts.hit
#print axioms Cuts.miss
#print axioms Cuts.threePoints
#print axioms Cuts.interior
#print axioms Cuts.timing
#print axioms Cuts.windowReduction
#print axioms Cuts.sparse
#print axioms Cuts.hole
