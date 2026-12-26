import Cases

/- Exact size statements under the update model. 'Ten' counts equivalence
   classes of this observation only. The runtime can store more, or reread
   source material instead of a self-contained key. -/
namespace S2Tight
open S2Future S2Route RuleGauge RuleGauge.Contest

def actualAfter (p : Stage) (s : Docket) (a : Alternatives) (e : Change) :=
  dispose JMOutcome.clear (asSubject s) (asPhase p) .possible
    (realize (S1Future.patch e (bits a))) false

theorem mapped (p : Stage) (s : Docket) (a : Alternatives) (e : Change) :
    actualAfter p s a e = .upheld (future p s (bits a) e) :=
  lifted _ _ _ _ _ _ _ ⟨rfl,rfl,rfl⟩ (by decide)

theorem exact_replay (p q : Stage) (s t : Docket) (a b : Alternatives) :
    code p s (bits a) = code q t (bits b) ↔
    ∀ e, actualAfter p s a e = actualAfter q t b e := by
  rw [code_iff]
  simp only [mapped,Disposal.upheld.injEq]

def allTen : List Key :=
  [(.awarded,none),(.awarded,some (false,false)),(.awarded,some (false,true)),
   (.awarded,some (true,false)),(.awarded,some (true,true)),
   (.contracted,none),(.contracted,some (false,false)),(.contracted,some (false,true)),
   (.contracted,some (true,false)),(.contracted,some (true,true))]

theorem ten : allTen.length = 10 ∧ allTen.Nodup ∧ ∀ k : Key, k ∈ allTen := by
  refine ⟨rfl,by decide,?_⟩
  rintro ⟨p,_|⟨b,c⟩⟩
  · cases p <;> decide
  · cases p <;> cases b <;> cases c <;> decide

-- Constructively defined encoder of the ten distinct states.
def representative : Key → Stage × Docket × Alternatives
  | (p, none) => (p,.file,neither)
  | (p, some (b,c)) => (p,.result,realize (fun i => if i then c else b))

def idOf (w : Stage × Docket × Alternatives) := code w.1 w.2.1 (bits w.2.2)
theorem section_law (k : Key) : idOf (representative k) = k := by
  rcases k with ⟨p,_|⟨a,b⟩⟩
  · rfl
  · simp only [idOf,representative,represented]; rfl

theorem minimum {K : Type} (key : Stage → Docket → Alternatives → K)
    (sufficient : ∀ p q s t a b, key p s a = key q t b →
      ∀ e, actualAfter p s a e = actualAfter q t b e) :
    let read := fun k : Key =>
      key (representative k).1 (representative k).2.1 (representative k).2.2
    (allTen.map read).length = 10 ∧ (allTen.map read).Nodup := by
  intro read
  have inj : Function.Injective read := by
    intro k j eq
    have h : idOf (representative k) = idOf (representative j) :=
      (exact_replay ..).mpr (sufficient _ _ _ _ _ _ eq)
    exact (section_law k).symm.trans (h.trans (section_law j))
  exact ⟨by rw [List.length_map]; exact ten.1, ten.2.1.map read (by intro a b h eq; exact h (inj eq))⟩

-- A fixed-stage conclusion need not wait for a unique follow-up.
theorem nonunique_next (p : Stage) :
    (∀ a b, (S2Version.at94 .result p a).1 = (S2Version.at94 .result p b).1) ∧
    (S2Version.at94 .result p can).2 ≠ (S2Version.at94 .result p few).2 := by
  exact ⟨fun _ _ => rfl, by intro h; cases h⟩

-- The two current outcomes per stage are reachable through real lists.
theorem four_now :
    ∀ p : Stage, ∀ b : Bool, ∃ a : Alternatives, dispose JMOutcome.clear .result
        (asPhase p) .possible a false = .upheld (effect p b) := by
  intro p b
  cases b
  · exact ⟨few,actual _ .result p .possible few false ⟨rfl,rfl,rfl⟩ (by decide)⟩
  · exact ⟨can,actual _ .result p .possible can false ⟨rfl,rfl,rfl⟩ (by decide)⟩
end S2Tight
