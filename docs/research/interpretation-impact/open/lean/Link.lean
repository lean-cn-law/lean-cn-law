import Check
import Cover

namespace OpenExt
variable {X A : Type} {D : State X → Prop}
def outputs (D : State X → Prop) (R : Rules X A) (w : Subtype D) (a : A) :=
  Gives R a w.val

/-- Two directed certificates suffice to transfer the earlier target theorem
    from an implemented family M to an external family S. The target set
    remains an explicit, independently specified input. -/
theorem compose {S M : Rules X A} {d e b c : Nat} {P Q : State X → Prop}
    (ds : Width S d) (bm : BlockBound M b) (p : Basis D (d+b) P)
    (em : Width M e) (cs : BlockBound S c) (q : Basis D (e+c) Q)
    (sm : Test D S M P) (ms : Test D M S Q) (checked external : A → Prop) :
    (∀ (B : Type) (k : Subtype D → B),
      Cover.Covers k (outputs D M) checked → Cover.Covers k (outputs D S) external) ↔
    Cover.Covers (Cover.answers (outputs D M) checked) (outputs D M) external := by
  have eq : outputs D S = outputs D M := by
    funext w a
    exact propext ⟨(catalogue ds bm p).mpr sm w.val w.property a,
                     (catalogue em cs q).mpr ms w.val w.property a⟩
  rw [eq]
  exact Cover.external_iff _ _ _

def Completions (lo hi v : State X) := inside lo v ∧ inside v hi

/-- A monotone question on an incomplete file. Only attained endpoints
    make these two tests exact, and the feasible set is then inhabited. -/
theorem ends (lo hi : State X) (F : State X → Prop)
    (mono : ∀ u v, inside u v → F u → F v) (sub : inside lo hi)
    (dl : D lo) (dh : D hi) :
    ((∀ w, D w → Completions lo hi w → F w) ↔ F lo) ∧
    ((∃ w, D w ∧ Completions lo hi w ∧ F w) ↔ F hi) := by
  exact ⟨⟨fun h => h lo dl ⟨fun _ h => h, sub⟩,
          fun h w _ t => mono lo w t.1 h⟩,
         ⟨fun ⟨w,_,t,h⟩ => mono w hi t.2 h,
          fun h => ⟨hi,dh,⟨sub,fun _ h => h⟩,h⟩⟩⟩

theorem conjunction (lo hi : State X) (required : State X) (sub : inside lo hi) :
    ((∀ w, Completions lo hi w → inside required w) ↔ inside required lo) ∧
    ((∃ w, Completions lo hi w ∧ inside required w) ↔ inside required hi) := by
  simpa only [true_implies, true_and] using
    (ends (D := fun _ => True) lo hi (inside required)
      (fun _ _ h hu x hx => h x (hu x hx)) sub trivial trivial)

end OpenExt
