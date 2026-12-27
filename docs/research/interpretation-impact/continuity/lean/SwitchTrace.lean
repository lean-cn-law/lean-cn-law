import Supports
namespace SwitchTrace
open Chronicle Supports
variable {R N : Type} (g : Net R N) (n : N)
def meet (a b : R → Prop) : R → Prop := fun r => a r ∧ b r
def closed := ∀ a b, Valid g a n → Valid g b n → Valid g (meet a b) n
def stable (seq : List (R → Prop)) (r : R) := ∀ s ∈ seq, s r

-- Exactly when arbitrary nonempty finite collections of valid identity sets
-- share a single surviving support. Continuous means uninterrupted identities,
-- NOT the same Boolean value assigned to replacement evidence.
theorem iff_frames :
    closed g n ↔ ∀ a seq, Valid g a n → (∀ b ∈ seq, Valid g b n) →
      Valid g (stable (a :: seq)) n := by
  constructor
  · intro step a seq ha
    induction seq generalizing a with
    | nil =>
      intro _
      refine enlarge g ?_ ha
      intro r h s m
      have e : s = a := by simpa using m
      rwa [e]
    | cons b tail ih =>
      intro h
      have j := ih (meet a b) (step a b ha (h b (by simp)))
        (fun s m => h s (List.mem_cons_of_mem _ m))
      refine enlarge g ?_ j
      intro r u s m
      have v : meet a b r := u _ List.mem_cons_self
      rcases List.mem_cons.mp m with rfl|m
      · exact v.1
      rcases List.mem_cons.mp m with rfl|m
      · exact v.2
      · exact u s (List.mem_cons_of_mem _ m)
  · intro h a b x y
    have j := h a [b] x (by simpa using y)
    exact enlarge g (fun r p => ⟨p a (by simp),p b (by simp)⟩) j

-- On a finite root alphabet, exactly when there is a least support
-- (assuming some support). A chosen proof need not use that support.
theorem least (rs : List R) (all : ∀ r, r ∈ rs) (existsValid : ∃ a, Valid g a n) :
    closed g n ↔ ∃ base, Valid g base n ∧ ∀ s, Valid g s n → ∀ r, base r → s r := by
  classical
  constructor
  · intro c
    have build (l : List R) :
        ∃ base, Valid g base n ∧ ∀ r ∈ l, base r → ∀ s, Valid g s n → s r := by
      induction l with
      | nil =>
        obtain ⟨a,h⟩ := existsValid
        exact ⟨a,h,fun _ e => nomatch e⟩
      | cons a t ih =>
        obtain ⟨b,v,k⟩ := ih
        by_cases alt : ∃ s, Valid g s n ∧ ¬ s a
        · obtain ⟨s,w,miss⟩ := alt
          refine ⟨meet b s,c b s v w,?_⟩
          intro r m z
          rcases List.mem_cons.mp m with rfl|m
          · exact (miss z.2).elim
          · exact k r m z.1
        · refine ⟨b,v,?_⟩
          intro r m z t h
          rcases List.mem_cons.mp m with rfl|m
          · exact Classical.byContradiction fun no => alt ⟨t,h,no⟩
          · exact k r m z t h
    obtain ⟨b,v,k⟩ := build rs
    exact ⟨b,v,fun s p r q => k r (all r) q s p⟩
  · rintro ⟨b,v,k⟩ s t a u
    exact enlarge g (fun r h => ⟨k s a r h,k t u r h⟩) v

def off : Bool → Prop := fun _ => False
def on : Bool → Prop := fun _ => True
def flip : List (Event Bool) :=
  [(fun b => b = true,off),(on,fun b => b = false),
   (fun b => b = false,off),(on,fun b => b = true)]

theorem alternating :
    (∀ i : Nat, Valid alt (now on (flip.take i)) ()) ∧
    (∀ b, now on flip b) ∧ ¬Valid alt (retained on flip) () := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|(_|k))
    · exact .leaf (r := true) trivial trivial
    · exact .leaf (r := true) trivial (.inr ⟨rfl,trivial⟩)
    · cases k with
      | zero => exact .leaf (r := false) trivial (.inl rfl)
      | succ k =>
        cases k with
        | zero => exact .leaf (r := false) trivial (.inr ⟨rfl,.inl rfl⟩)
        | succ k =>
          have t : flip.take (k+1+1+1+1) = flip := List.take_of_length_le (by simp [flip])
          rw [t]
          exact .leaf (r := true) trivial (.inl rfl)
  · intro b
    cases b
    · exact .inr ⟨trivial,.inr ⟨rfl,.inl rfl⟩⟩
    · exact .inl rfl
  · intro h
    cases h with
    | leaf _ h =>
      have u := h.2 (fun b => b = true,off) (by simp [flip])
      have v := h.2 (fun b => b = false,off) (by simp [flip])
      exact Bool.noConfusion (v.symm.trans u)
    | step bad _ => exact bad.elim
end SwitchTrace
