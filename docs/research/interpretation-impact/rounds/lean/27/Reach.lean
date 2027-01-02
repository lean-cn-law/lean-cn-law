namespace Reach27
variable {N : Type} {S : N → Prop} {E : N → N → Prop}

inductive Seen (S : N → Prop) (E : N → N → Prop) : N → Prop where
  | root {a} : S a → Seen S E a
  | hop {a b} : Seen S E a → E a b → Seen S E b

def Closed (S : N → Prop) (E : N → N → Prop) (V : N → Prop) : Prop :=
  (∀ a, S a → V a) ∧ (∀ a b, V a → E a b → V b)

theorem least {V : N → Prop} (h : Closed S E V) {b} (p : Seen S E b) : V b := by
  induction p with
  | root r => exact h.1 _ r
  | hop _ e ih => exact h.2 _ _ ih e

theorem certificate (V : N → Prop) :
    (∀ a, V a ↔ Seen S E a) ↔ (∀ a, V a → Seen S E a) ∧ Closed S E V := by
  constructor
  · intro h
    exact ⟨fun a => (h a).mp, fun a r => (h a).mpr (.root r),
           fun a b v e => (h b).mpr (.hop ((h a).mp v) e)⟩
  · rintro ⟨l,c⟩ a
    exact ⟨l a,least c⟩

theorem frontier {V : N → Prop} (r : ∀ a, S a → V a) {z}
    (p : Seen S E z) (m : ¬ V z) : ∃ a b, V a ∧ E a b ∧ ¬ V b := by
  induction p with
  | root q => exact (m (r _ q)).elim
  | @hop a b _ e ih =>
    by_cases h : V a
    · exact ⟨_,_,h,e,m⟩
    · exact ih h

theorem bounds {R L U : N → N → Prop} (l : ∀ a b, L a b → R a b)
    (u : ∀ a b, R a b → U a b) (z : N) :
    (Seen S L z → Seen S R z) ∧ (Seen S R z → Seen S U z) := by
  exact ⟨least ⟨fun _ h => .root h,fun _ _ h e => .hop h (l _ _ e)⟩,
         least ⟨fun _ h => .root h,fun _ _ h e => .hop h (u _ _ e)⟩⟩

def expand (kids : N → List N) (s : List N) : Nat → List N
  | 0 => s
  | n+1 => let t := expand kids s n
           t ++ t.flatMap kids

theorem authentic (kids : N → List N) (s : List N) (n : Nat) (a : N)
    (p : a ∈ expand kids s n) :
    Seen (· ∈ s) (fun u v => v ∈ kids u) a := by
  induction n generalizing a with
  | zero => exact .root p
  | succ n ih =>
    rcases List.mem_append.mp p with h|h
    · exact ih a h
    · obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp h
      exact .hop (ih x hx) e

theorem stable (kids : N → List N) (s : List N) (n : Nat)
    (h : ∀ a, a ∈ expand kids s (n+1) → a ∈ expand kids s n) (a : N) :
    a ∈ expand kids s n ↔ Seen (· ∈ s) (fun u v => v ∈ kids u) a := by
  have roots : ∀ b, b ∈ s → b ∈ expand kids s n := by
    intro b hb
    clear h
    induction n with
    | zero => exact hb
    | succ n ih => exact List.mem_append.mpr (.inl ih)
  apply (certificate (fun b => b ∈ expand kids s n)).mpr _ a
  exact ⟨authentic kids s n, roots,fun u v hu e =>
    h v (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨u,hu,e⟩)))⟩
end Reach27

#print axioms Reach27.least
#print axioms Reach27.certificate
#print axioms Reach27.frontier
#print axioms Reach27.bounds
#print axioms Reach27.authentic
#print axioms Reach27.stable
