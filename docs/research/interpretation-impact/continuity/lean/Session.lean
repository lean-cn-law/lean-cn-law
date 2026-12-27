import Choices
namespace Policy

-- Interpret each event as a check of the complete binding, including a
-- non-reused incarnation. A new session starts with a new list.
def live (checks : List Bool) := checks.all id

theorem invalid_stays (before after : List Bool) :
    live (before ++ false :: after) = false := by
  simp [live]

theorem live_iff (checks : List Bool) :
    live checks = true ↔ ∀ b ∈ checks, b = true := by
  simp [live,List.all_eq_true]

theorem endpoint_blind :
    ¬ ∃ decode : Bool → Bool → Bool, ∀ b : Bool, decode true true = live [true,b,true] := by
  rintro ⟨f,h⟩
  have t := (h true).symm.trans (h false)
  exact Bool.noConfusion t

variable {W Q V : Type} (m : Model W Q V)
def release (checks : List Bool) (domain : List W) (p : Plan Q V) (budget : Nat) :=
  live checks = true ∧ (∃ w, w ∈ domain) ∧ fits m domain p budget

theorem no_resurrection (pre post : List Bool) (d : List W) (p : Plan Q V) (b : Nat) :
    ¬ release m (pre ++ false :: post) d p b := by
  intro h
  have e := h.1
  rw [invalid_stays] at e
  exact Bool.noConfusion e

theorem bridge_release [DecidableEq V] [Inhabited V]
    (history : List Bool) (d : List W) (b : Nat) :
    (∃ p, release m history d p b) ↔
      (∀ a ∈ history, a = true) ∧ (∃ w, w ∈ d) ∧ can m d b = true := by
  rw [← live_iff,certified]
  constructor
  · rintro ⟨p,h,s,c⟩
    exact ⟨h,s,p,c⟩
  · rintro ⟨h,s,p,c⟩
    exact ⟨p,h,s,c⟩
end Policy
