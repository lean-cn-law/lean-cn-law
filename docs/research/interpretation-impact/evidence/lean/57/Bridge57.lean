import Receipt56
import Limit57
namespace Bridge57
open External57
variable {X Q : Type} (m : Q → X → Prop) (h : Q → Prop)
abbrev World := {s : X → Prop // Fits m h s}
def obs (_ : World m h) := ()
def target (w : World m h) := w.val

theorem support : Receipt56.supported (obs m h) () ↔ Live m h := by
  constructor
  · rintro ⟨w,_⟩
    exact ⟨_,w.property⟩
  · rintro ⟨s,f⟩
    exact ⟨⟨s,f⟩,rfl⟩

theorem may (v : Live m h) (x : X) :
    Open56.may (obs m h) (target m h) () x ↔ Up m h x := by
  constructor
  · rintro ⟨w,_,wx⟩
    exact included m h w.property wx
  · exact fun u => ⟨⟨_,maximal m h v⟩,rfl,u⟩

theorem must (x : X) : Open56.must (obs m h) (target m h) () x ↔ Low m h x := by
  rw [← certain]
  exact ⟨fun a s f => a ⟨s,f⟩ rfl,fun a w _ => a w.val w.property⟩

theorem issue : (∃ c, Receipt56.issued (target m h) (obs m h) () c) ↔
    Live m h ∧ ∀ x, Up m h x → Low m h x := by
  rw [Receipt56.exact,support]
  apply and_congr_right
  intro v
  constructor
  · intro no x ux
    exact Classical.byContradiction fun n => no x
      ⟨(may m h v x).mpr ux,fun mustx => n ((must m h x).mp mustx)⟩
  · rintro f x ⟨poss,na⟩
    exact na ((must m h x).mpr (f x ((may m h v x).mp poss)))

theorem generation {F : Type} (v : Live m h) (ok : X → Prop) (uses : X → F → Prop) (n : Nat) :
    Frontier56.identify ok uses (target m h) (obs m h) n 0 ↔
    Frontier56.bound ok uses (target m h) n ∧ ∀ x, Up m h x → Low m h x := by
  rw [Receipt56.admission]
  apply and_congr_right
  intro _
  exact ⟨fun a => ((issue m h).mp (a () ((support m h).mpr v))).2,
    fun a _ _ => (issue m h).mpr ⟨v,a⟩⟩

variable {E : Type} (visible : E → X) (legal : E → Prop)
def reports (q : Q) := ∃ e, legal e ∧ m q (visible e)
def image (x : X) := ∃ e, legal e ∧ visible e = x
theorem externalFits : Fits m (reports m visible legal) (image visible legal) := by
  intro q
  constructor
  · rintro ⟨e,le,t⟩
    exact ⟨_,⟨e,le,rfl⟩,t⟩
  · rintro ⟨x,⟨e,le,rfl⟩,t⟩
    exact ⟨e,le,t⟩

-- The raw target needs a separate bridge for provenance within each behavioural fibre.
theorem transfer (listed : E → Prop) (coherent : ∀ a b, visible a = visible b →
    listed a → listed b)
    (cover : ∀ x, Up m (reports m visible legal) x → image visible listed x) :
    ∀ e, legal e → listed e := by
  intro e le
  have v := included _ _ (externalFits m visible legal) (x := visible e) ⟨e,le,rfl⟩
  obtain ⟨a,t,eq⟩ := cover _ v
  exact coherent a e eq t

theorem hiddenReason (a b : E) (same : visible a = visible b) (ne : a ≠ b) :
    reports m visible (fun e => e = a) = reports m visible (fun e => e = b) ∧
    (fun e => e = a) ≠ (fun e => e = b) := by
  constructor
  · funext q
    apply propext
    constructor
    · rintro ⟨_,rfl,u⟩
      exact ⟨_,rfl,same ▸ u⟩
    · rintro ⟨_,rfl,u⟩
      exact ⟨_,rfl,same.symm ▸ u⟩
  · intro h'
    have v := congrFun h' a
    exact ne (Eq.mp v rfl)

theorem finalBridge {I B : Type} (s : (I → B) → Prop) :
    (∃ c, Receipt56.issued (target Limit57.probe (Limit57.ans s))
        (obs Limit57.probe (Limit57.ans s)) () c) ↔
      Limit57.Closed s ∧ Limit57.Private s := by
  rw [← Limit57.identification]
  constructor
  · rintro ⟨a,_,same⟩ t f
    exact (same ⟨t,f⟩ rfl).trans (same ⟨s,Limit57.truth s⟩ rfl).symm
  · intro g
    exact ⟨s,⟨⟨s,Limit57.truth s⟩,rfl⟩,fun w _ => g w.val w.property⟩
end Bridge57
#print axioms Bridge57.support
#print axioms Bridge57.may
#print axioms Bridge57.must
#print axioms Bridge57.issue
#print axioms Bridge57.generation
#print axioms Bridge57.externalFits
#print axioms Bridge57.transfer
#print axioms Bridge57.hiddenReason
#print axioms Bridge57.finalBridge
