import Portfolio
import Cut

/- Compose the trust layer with a previous QUERY lower bound. Keeping the
   shortcut safe is weaker than keeping the entire set of feasible rows.
   Two probes are an exact criterion for a range of domains only under Core. -/
namespace S5Procure
open S5 S4Front S4Tree Pool52
variable {E H : Type} (b : Book W E H) (s : List E) (p : E → Nat)

def bad (w : W) := w.d && !w.c

theorem point (w : W) : bad w ≠ true ↔ shortcut w = actual w := by
  rw [safe]
  simp [bad,rule]

theorem upstream (w : W) :
    bad w ≠ true ↔ shortcut w = S3Port.run S4Four.port (valid w) := by
  rw [point,(model w).1]

theorem release :
    b.which s bad = .holds ↔
      b.live s ≠ [] ∧ ∀ w ∈ b.live s, shortcut w = actual w := by
  rw [Book.holds_iff, S5Trust.Model.Release,← Book.nonempty]
  simp only [← point,Book.mem,S5Trust.Model.Entails]

theorem core_live (k : Core (b.live s)) : b.live s ≠ [] :=
  List.ne_nil_of_mem k.p

theorem bridge (k : Core (b.live s)) :
    wins read actual (fun _ => 1) menu (b.live s) 2 ↔
      ∃ cert, b.prepare s p bad = some cert := by
  rw [S4Cut.twoIff _ k,Book.prepare_iff,release]
  exact ⟨fun h => ⟨core_live _ _ k,h⟩,fun h => h.2⟩

theorem tariff (k : Core (b.live s)) (f : Q → Nat) (n : Nat) :
    wins read actual f menu (b.live s) n ↔
      f .one + f .three + f .four ≤ n ∨
      (b.which s bad = .holds ∧ f .one + max (f .three) (f .four) ≤ n) := by
  rw [S4Cut.frontier _ k,release,and_iff_right (core_live _ _ k)]
  simp only [safe]

-- A minimum support remains admissible for this particular shortcut.
-- In reverse, justify the reduction in the SAME observation menu.
theorem support_to_model {t : List E} (a : b.prepare s p bad = some t) :
    ∀ x ∈ b.live t, shortcut x = S3Port.run S4Four.port (valid x) := by
  intro x i
  exact (upstream x).mp ((b.release _ _ _ _ a).2.2.2 x ((b.mem _ _).mp i))

theorem support_to_tree (k : Core (b.live s)) {t : List E}
    (a : b.prepare s p bad = some t) :
    wins read actual (fun _ => 1) menu (b.live t) 2 := by
  have sub := (b.release _ _ _ _ a).2.1.1
  have d : b.live s ⊆ b.live t := fun z i => (b.mem t _).mpr
    (b.model.restrict _ (fun _ m => sub m) ((b.mem s _).mp i))
  have g : Core (b.live t) := ⟨d k.p,d k.q,d k.r,d k.s⟩
  apply (S4Cut.twoIff _ g).mpr
  intro x i
  rw [(model x).1]
  exact support_to_model b s p a x i

-- A singleton can always be answered without asking. A bad row still
-- refutes the old shortcut. The lower-bound core cannot be suppressed.
theorem withoutCore :
    wins read actual (fun _ => 1) menu [bd] 0 ∧
    ¬Core [bd] ∧ shortcut bd ≠ actual bd := by
  refine ⟨⟨_,constant read actual (fun _ => 1) menu [bd] 0 (actual bd) (by simp)⟩,fun h => ?_,by decide⟩
  exact (by decide : bc ∉ [bd]) h.p

end S5Procure
