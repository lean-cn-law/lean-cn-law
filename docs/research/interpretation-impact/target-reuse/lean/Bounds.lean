import Resolution
import Preimage

/- Descriptions L and U bound an unknown admissible fibre. The optional
   certificate for existence need not disclose a particular member of L. -/
namespace Bounds
open Safe46 Resolution
variable {W I V : Type} (t : Ticket W I V)
variable {L U : W → Prop} (nest : Sub L U) (i : I)
def Between (a b d : W → Prop) := Sub a d ∧ Sub d b
def Same (d : W → Prop) (j : I) := ∀ w, d w → t.old j = t.fresh w j

include nest in
theorem every :
    (∀ D, Between L U D → Clear t D i) ↔ Live L ∧ t.valid i ∧ Same t U i := by
  constructor
  · intro h
    have low := h L ⟨fun _ a => a,nest⟩
    exact ⟨low.1,low.2.1,(h U ⟨nest,fun _ a => a⟩).2.2⟩
  · rintro ⟨⟨w,a⟩,v,e⟩ D b
    exact ⟨⟨w,b.1 w a⟩,v,fun x d => e x (b.2 x d)⟩

include nest in
theorem least :
    let recheck := fun j => ¬ (Live L ∧ t.valid j ∧ Same t U j)
    (∀ D, Between L U D → Correct t D recheck) ∧
    ∀ q, (∀ D, Between L U D → Correct t D q) → ∀ j, recheck j → q j := by
  intro recheck
  constructor
  · intro D b
    by_cases h : Live L
    · apply (robust_iff t nest h recheck).mpr _ D b.1 b.2
      exact fun _ n x => n ⟨let ⟨w,l⟩ := h; ⟨w,nest w l⟩,x.2⟩
    · exact (correct_iff t D _).mpr fun _ _ x => h x.1
  · intro q good j h
    apply Classical.byContradiction
    intro no
    apply h
    apply (every t nest j).mp
    exact fun D b => Classical.byContradiction fun n =>
      no ((correct_iff t D q).mp (good D b) j n)

include nest in
theorem permittedDomain (hu : Live U) :
    (∀ D, Between L U D → Live D → Clear t D i) ↔ t.valid i ∧ Same t U i := by
  constructor
  · exact fun h => (h U ⟨nest,fun _ a => a⟩ hu).2
  · rintro ⟨v,e⟩ D b d
    exact ⟨d,v,fun x u => e x (b.2 x u)⟩

include nest in
theorem someDomain :
    (∃ D, Between L U D ∧ Clear t D i) ↔
      t.valid i ∧ Same t L i ∧ ∃ x, U x ∧ t.old i = t.fresh x i := by
  constructor
  · rintro ⟨D,b,⟨x,a⟩,v,e⟩
    exact ⟨v,fun y l => e y (b.1 y l),x,b.2 x a,e x a⟩
  · rintro ⟨v,e,x,u,k⟩
    refine ⟨fun y => L y ∨ y = x,⟨fun _ l => .inl l,?_⟩,⟨x,.inr rfl⟩,v,?_⟩
    · rintro y (l|rfl)
      · exact nest y l
      · exact u
    · rintro y (l|rfl)
      · exact e y l
      · exact k

-- A lower live mask and an upper bad mask need not share one generator.
-- Both are exact for the bound used here, not necessarily for the true fibre.
open TargetIndex
include nest in
theorem fronts {F : Type} (ban : W → Frontier.Mask F) (s : Frontier.Mask F) :
    Skip ⟨(full t L ban).live,(full t U ban).bad⟩ t.valid s i ↔
      ∀ D, Between (Fibre L ban s) (Fibre U ban s) D → Clear t D i := by
  have n : Safe46.Sub (Fibre L ban s) (Fibre U ban s) :=
    fun w a => ⟨nest w a.1,a.2⟩
  rw [every t n i]
  simp only [Skip, full, member]
  constructor
  · rintro ⟨⟨w,k,_⟩,p,b⟩
    exact ⟨⟨w,k⟩,p,fun x d => Classical.byContradiction fun e => b ⟨x,d,e⟩⟩
  · rintro ⟨⟨w,k⟩,p,f⟩
    exact ⟨⟨w,k,trivial⟩,p,fun ⟨x,d,e⟩ => e (f x d)⟩

-- A robust choice of one probe policy for all possible nonempty domains.
-- When the full upper domain is an admissible possibility this test is sharp.
include nest in
theorem more {Q X : Type} (obs : Q → W → X) (s : Q → Prop) :
    (∀ D, Between L U D → ∀ w, D w →
      Single (Image (fun u => D u ∧ View obs s u w) (fun u => t.fresh u i))) ↔
    ∀ x y, U x → U y → t.fresh x i ≠ t.fresh y i → ∃ q, s q ∧ obs q x ≠ obs q y := by
  constructor
  · exact fun h => (more_iff _ _ _ _).mp (h U ⟨nest,fun _ a => a⟩)
  · intro h D b
    exact (more_iff _ _ _ _).mpr fun x y a c => h x y (b.2 x a) (b.2 y c)

-- Losing one proof of liveness need not mean that all states disappeared.
def constant : Ticket Bool Unit Bool := ⟨fun _ => false,fun _ _ => false,fun _ => True⟩
theorem without_witness :
    (∀ D, Live D → Clear constant D ()) ∧
    ¬ (∀ D, Between (fun _ => False) (fun _ => True) D → Clear constant D ()) := by
  refine ⟨fun D l => ⟨l,trivial,fun _ _ => rfl⟩,?_⟩
  intro h
  obtain ⟨_,bad⟩ := (h (fun _ => False) ⟨fun _ x => x,fun _ _ => trivial⟩).1
  exact bad

-- Families of possible domains can encode correlations that exclude U
-- itself. Ignoring them may overestimate which probes are essential.
def oneOf (D : Bool → Prop) := ∃ b, ∀ x, D x ↔ x = b
theorem tightness_boundary :
    (∀ D, oneOf D → Single (Image D id)) ∧ ¬ Single (Image (fun _ : Bool => True) id) := by
  constructor
  · rintro D ⟨b,h⟩
    exact (image_single _ _).mpr ⟨⟨b,(h b).mpr rfl⟩,
      fun x y u v => ((h x).mp u).trans ((h y).mp v).symm⟩
  · intro h
    have e : false = true := (image_single _ _).mp h |>.2 false true trivial trivial
    contradiction
end Bounds
