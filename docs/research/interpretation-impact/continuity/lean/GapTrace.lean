import Hidden
namespace GapTrace
open Trace46 Audit46
variable {X A W E V J : Type} (f : Packet X A W E V) (m : Family E) (r : E → Bool)
def possible (x : OpenExt.State X) := f.domain x ∧ mayRead f m x r
def retainedRow (w : W) := w ∈ f.rows ∧ compatible f m w r
def window (p : V → Prop) := ∃ x, possible f m r x ∧ p (f.truth x)

theorem may (c : Evidence f) (p : V → Prop) :
    window f m r p ↔ ∃ w, retainedRow f m r w ∧ p (f.model.target w) := by
  constructor
  · rintro ⟨x,⟨d,a⟩,h⟩
    obtain ⟨w,u,z⟩ := (represent f c).1 x d
    exact ⟨w,⟨u,(agree f z m r).1 a⟩,z.1 ▸ h⟩
  · rintro ⟨w,⟨u,a⟩,h⟩
    obtain ⟨x,d,z⟩ := (represent f c).2 w u
    exact ⟨x,⟨d,(agree f z m r).2 a⟩,z.1.symm ▸ h⟩

def forced (p : V → Prop) :=
  (∃ x, possible f m r x) ∧ ∀ x, possible f m r x → p (f.truth x)

theorem must (c : Evidence f) (p : V → Prop) :
    forced f m r p ↔ (∃ w, retainedRow f m r w) ∧
        ∀ w, retainedRow f m r w → p (f.model.target w) := by
  have someRow : (∃ x, possible f m r x) ↔ ∃ w, retainedRow f m r w := by
    simpa only [window,and_true] using may f m r c (fun _ => True)
  have miss := may f m r c (fun v => ¬p v)
  rw [forced,someRow]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h w d
    apply Classical.byContradiction
    intro no
    obtain ⟨x,l,b⟩ := miss.mpr ⟨w,d,no⟩
    exact b (h x l)
  · intro h x d
    apply Classical.byContradiction
    intro no
    obtain ⟨w,l,b⟩ := miss.mp ⟨x,d,no⟩
    exact b (h w l)

-- Each channel reports the conditions it covers. Their agreement is not a
-- completeness premise. A missing joint pattern can itself be one tagged atom.
def gap (wanted : V → J → Prop) {C : Type} (covered : C → J → Prop) (v : V) :=
  ∃ j, wanted v j ∧ ∀ channel, ¬ covered channel j

theorem common {C : Type} (c : Evidence f) (wanted : V → J → Prop)
    (covered : C → J → Prop) :
    forced f m r (gap wanted covered) ↔
      (∃ w, retainedRow f m r w) ∧ ∀ w, retainedRow f m r w →
        ∃ j, wanted (f.model.target w) j ∧ ∀ channel, ¬covered channel j :=
  must f m r c _

theorem locate {C : Type} (c : Evidence f) (u : unique f m)
    (wanted : V → J → Prop) (covered : C → J → Prop) :
    forced f m r (gap wanted covered) ↔
      ∃ j, (∀ channel, ¬covered channel j) ∧
        (∃ w, retainedRow f m r w) ∧
          ∀ w, retainedRow f m r w → wanted (f.model.target w) j := by
  rw [common f m r c]
  constructor
  · rintro ⟨⟨w,hw⟩,h⟩
    obtain ⟨j,o,b⟩ := h w hw
    refine ⟨j,b,⟨w,hw⟩,?_⟩
    intro v hv
    have eq := (project f c m).mp u w v r hw.1 hv.1 hw.2 hv.2
    exact eq ▸ o
  · rintro ⟨j,b,h,k⟩
    exact ⟨h,fun w u => ⟨j,k w u,b⟩⟩

-- Under a fixed report the two admissible targets are disjoint singletons.
-- A diagnosis of some common gap need not name one common missing atom.
theorem unnamed :
    (∀ v : Bool, gap (fun x y => x = y) (fun (_ : Fin 4) _ => False) v) ∧
      ¬∃ j : Bool, ∀ v : Bool, v = j := by
  exact ⟨fun v => ⟨v,rfl,fun _ => id⟩,fun ⟨_,h⟩ =>
    Bool.noConfusion ((h false).trans (h true).symm)⟩

theorem outside (p : V → Prop) (no : ¬∃ x, possible f m r x) :
    ¬forced f m r p ∧ ¬forced f m r (fun v => ¬p v) :=
  ⟨fun h => no h.1,fun h => no h.1⟩
end GapTrace
