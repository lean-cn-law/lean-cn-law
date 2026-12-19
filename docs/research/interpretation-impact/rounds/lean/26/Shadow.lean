namespace Shadow26
open Cover26
variable {X J : Type}
def remain (old block : X → Prop) (x : X) := old x ∧ ¬ block x
def gone (old block : X → Prop) := (∃ x, old x) ∧ ¬ ∃ x, remain old block x

theorem noResidual (old block : X → Prop) :
    gone old block ↔ (∃ x, old x) ∧ sub old block := by
  constructor
  · exact fun ⟨e,g⟩ => ⟨e,fun x u => Classical.byContradiction (fun n => g ⟨x,u,n⟩)⟩
  · exact fun ⟨e,g⟩ => ⟨e,fun ⟨x,u,n⟩ => n (g x u)⟩

theorem antitone (old lo hi : X → Prop) (h : sub lo hi) :
    sub (remain old hi) (remain old lo) :=
  fun x r => ⟨r.1,fun v => r.2 (h x v)⟩

def interval (lo hi b : X → Prop) := sub lo b ∧ sub b hi
theorem allBlocked (old lo hi : X → Prop) (well : sub lo hi) :
    (∀ b, interval lo hi b → gone old b) ↔ gone old lo := by
  refine ⟨fun h => h lo ⟨fun _ i => i,well⟩,?_⟩
  exact fun g b p => ⟨g.1,fun ⟨x,z⟩ => g.2 ⟨x,antitone _ _ _ p.1 x z⟩⟩

theorem survives (old lo hi : X → Prop) (well : sub lo hi) :
    (∀ b, interval lo hi b → ∃ x, remain old b x) ↔ ∃ x, remain old hi x := by
  refine ⟨fun h => h hi ⟨well,fun _ i => i⟩,?_⟩
  exact fun ⟨x,z⟩ b p => ⟨x,antitone _ _ _ p.2 x z⟩

theorem ambiguous (old lo hi : X → Prop) (well : sub lo hi)
    (yes : sub old hi) (no : ¬ sub old lo) :
    (∃ b, interval lo hi b ∧ gone old b) ∧ (∃ b, interval lo hi b ∧ ∃ x, remain old b x) := by
  obtain ⟨x,h⟩ := Classical.not_forall.mp no
  have v := Classical.byContradiction (p := old x) (fun n => h (fun i => (n i).elim))
  exact ⟨⟨hi,⟨well,fun _ i => i⟩,(noResidual _ _).mpr ⟨⟨x,v⟩,yes⟩⟩,
    ⟨lo,⟨fun _ i => i,well⟩,x,v,fun t => h (fun _ => t)⟩⟩

-- Sound source coverage can target a strict subdomain. No equality outside the old scope.
theorem restrict (old : X → Prop) (beats : J → X → Prop) (chosen : J → Prop) :
    gone old (unionOf beats chosen) ↔ (∃ x, old x) ∧
      exactOn old (fun i x => old x ∧ beats i x) chosen := by
  rw [noResidual]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,fun x => ⟨?_,fun ⟨_,_,u,_⟩ => u⟩⟩
    intro u
    obtain ⟨i,p,b⟩ := h x u
    exact ⟨i,p,u,b⟩
  · rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    intro x u
    obtain ⟨i,p,_,b⟩ := (h x).mp u
    exact ⟨i,p,b⟩

theorem scopedLoss (old : X → Prop) (beats : J → X → Prop)
    (ok : (J → Prop) → Prop) (s : J → Prop)
    (h : link old (fun i x => old x ∧ beats i x) ok s) :
    gone old (unionOf beats s) ∧ ∀ t, sub t s → gone old (unionOf beats t) → sub s t :=
  ⟨(restrict _ _ _).mpr ⟨h.1,h.2.2.1⟩,fun t l g => h.2.2.2 t l ((restrict _ _ _).mp g).2⟩

-- Coverage of alternatives is not a joint priority witness.
theorem switching :
    (∀ x : Bool, ∃ w : Bool, x = w) ∧
    (∀ w : Bool, ¬ gone (fun _ : Bool => True) (fun x => x = w)) := by
  refine ⟨fun x => ⟨x,rfl⟩,fun w h => ?_⟩
  exact h.2 ⟨!w,trivial,by cases w <;> decide⟩

theorem emptyOld (block : X → Prop) : ¬ gone (fun _ => False) block :=
  fun ⟨⟨_,h⟩,_⟩ => h
end Shadow26

#print axioms Shadow26.noResidual
#print axioms Shadow26.antitone
#print axioms Shadow26.allBlocked
#print axioms Shadow26.survives
#print axioms Shadow26.ambiguous
#print axioms Shadow26.restrict
#print axioms Shadow26.scopedLoss
#print axioms Shadow26.switching
#print axioms Shadow26.emptyOld
