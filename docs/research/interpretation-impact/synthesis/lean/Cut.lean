import Frontier

namespace S4Cut
open S4Menu S4Tree S4Switch Pool52 RuleGauge.Contest S4Four.Doc S4Front

-- Whichever admissible test is asked first, we only need one live
-- reply cell with two different indispensable follow-ups at one row.
theorem branchBound {X Q R A : Type} (get : X → Q → R) (out : X → A)
    (dom : List X) (menu : List Q) (fee : Q → Nat) (budget : Nat) (a b : Q)
    (diff : b ≠ a) (x : X) (m : x ∈ dom)
    (f : foil get out dom x (fun q => q = a))
    (g : foil get out dom x (fun q => q = b))
    (tree : wins get out fee menu dom budget) :
    fee a + fee b ≤ budget := by
  obtain ⟨t,ok⟩ := tree
  obtain ⟨_,cert,p⟩ := lower _ _ _ _ _ _ _ ok x m
  obtain ⟨i,u,v⟩ := force _ _ _ _ _ cert _ f
  obtain ⟨j,l,w⟩ := force _ _ _ _ _ cert _ g
  subst i
  subst j
  exact Nat.le_trans (twoPrice a fee _ b u l diff) p

theorem violates (w : W) : ¬rule w ↔ w = bd ∨ w = abd := by
  rcases w with ⟨a,c,d⟩
  cases a <;> cases c <;> cases d <;> decide

theorem bound (D : List W) (k : Core D) (bad : bd ∈ D ∨ abd ∈ D)
    (f : Q → Nat) (n : Nat) (t : wins read actual f menu D n) :
    f one + f three + f four ≤ n := by
  have two : ¬Tree52.same actual D := by
    intro all
    exact (by decide : actual bc ≠ actual bcd) (all _ k.p _ k.q)
  obtain ⟨q,_,_,pay,next⟩ := splitFirst _ _ _ _ _ _ two t
  cases q with
  | one =>
    rcases bad with yes|yes
    · have h := branchBound read actual (cell read D one false) menu f _ three four
        (by decide) bcd ((S4Tree.mem ..).mpr ⟨k.q,rfl⟩)
        (pin _ bcd bd three ((S4Tree.mem ..).mpr ⟨yes,rfl⟩) (by decide) (by intro i; cases i <;> decide))
        (pin _ bcd bc four ((S4Tree.mem ..).mpr ⟨k.p,rfl⟩) (by decide) (by intro i; cases i <;> decide))
        (next false)
      omega
    · have h := branchBound read actual (cell read D one true) menu f _ three four
        (by decide) ab ((S4Tree.mem ..).mpr ⟨k.r,rfl⟩)
        (pin _ ab abc three ((S4Tree.mem ..).mpr ⟨k.s,rfl⟩) (by decide) (by intro i; cases i <;> decide))
        (pin _ ab abd four ((S4Tree.mem ..).mpr ⟨yes,rfl⟩) (by decide) (by intro i; cases i <;> decide))
        (next true)
      omega
  | three =>
    have h := branchBound read actual (cell read D three true) menu f _ one four
      (by decide) bc ((S4Tree.mem ..).mpr ⟨k.p,rfl⟩)
      (pin _ bc abc one ((S4Tree.mem ..).mpr ⟨k.s,rfl⟩) (by decide) (by intro i; cases i <;> decide))
      (pin _ bc bcd four ((S4Tree.mem ..).mpr ⟨k.q,rfl⟩) (by decide) (by intro i; cases i <;> decide))
      (next true)
    omega
  | four =>
    have h := branchBound read actual (cell read D four false) menu f _ one three
      (by decide) abc ((S4Tree.mem ..).mpr ⟨k.s,rfl⟩)
      (pin _ abc bc one ((S4Tree.mem ..).mpr ⟨k.p,rfl⟩) (by decide) (by intro i; cases i <;> decide))
      (pin _ abc ab three ((S4Tree.mem ..).mpr ⟨k.r,rfl⟩) (by decide) (by intro i; cases i <;> decide))
      (next false)
    omega

theorem frontier (D : List W) (k : Core D) (f : Q → Nat) (n : Nat) :
    wins read actual f menu D n ↔
      f one + f three + f four ≤ n ∨
      ((∀ w ∈ D, rule w) ∧ f one + max (f three) (f four) ≤ n) := by
  constructor
  · intro t
    by_cases h : ∀ w ∈ D, rule w
    · exact .inr ⟨h,(short _ k h f n).mp t⟩
    · apply Or.inl
      apply bound _ k _ f n t
      apply Classical.byContradiction
      intro nh
      apply h
      intro w m
      exact Classical.byContradiction fun nw => nh ((violates w).mp nw |>.elim
        (fun e => Or.inl (e ▸ m)) (fun e => Or.inr (e ▸ m)))
  · rintro (p|⟨d,a⟩)
    · apply upperCost _ _ _ _ _ (a := total f menu)
      · simp only [total,menu,S4Four.allDocs]
        omega
      exact upper _ _ _ _ (actual bc) _ _ (List.Subset.refl _) (allOK D)
    · exact (short _ k d f n).mpr a

theorem twoIff (D : List W) (k : Core D) :
    wins read actual (fun _ => 1) menu D 2 ↔ ∀ w ∈ D, shortcut w = actual w := by
  rw [frontier _ k]
  simp [safe]

-- The equal-answer observation is not used as a premise for admission.
theorem veto (D : List W) (k : Core D) :
    wins read actual (fun _ => 1) menu D 2 ↔ bd ∉ D ∧ abd ∉ D := by
  rw [twoIff _ k]
  simp only [safe]
  constructor
  · intro h
    exact ⟨fun m => (violates _).mpr (.inl rfl) (h bd m),
           fun m => (violates _).mpr (.inr rfl) (h abd m)⟩
  · rintro ⟨l,r⟩ w m
    apply Classical.byContradiction
    intro nw
    rcases (violates _).mp nw with rfl|rfl
    · exact l m
    · exact r m

end S4Cut
