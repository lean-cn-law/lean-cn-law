import Resolution
import Precheck
import ManyValues

/- A bound that depends on what the old packet actually binds. -/
namespace Anchors
open Resolution
variable {W V : Type}

-- Cover is a proof about simultaneous changes. Only the existence of the
-- old branch and ONE other candidate value is relevant.
theorem anchor_two (D : W → Prop) (v : W → V) (old alt : V)
    (bound : ∀ w, D w → v w = old ∨ v w = alt) (g : Gone (Image D v) old) :
    Single (Image D v) ∧ Image D v alt := by
  have eq : ∀ z, Image D v z → z = alt := by
    rintro z ⟨w,d,rfl⟩
    exact (bound w d).resolve_left fun e => g.2 ⟨w,d,e⟩
  obtain ⟨z,h⟩ := g.1
  have k : Image D v alt := eq z h ▸ h
  exact ⟨⟨alt,k,eq⟩,k⟩

-- For a fixed old configuration, keeping or flipping a single Boolean
-- choice bounds the image even if the codomain itself has many values.
theorem one_edit (D : W → Prop) (v : W → V) (client : Bool → V) (prior : Bool)
    (cover : ∀ w, D w → ∃ bit, v w = client bit)
    (g : Gone (Image D v) (client prior)) :
    Single (Image D v) ∧ Image D v (client (!prior)) := by
  apply anchor_two D v _ _ _ g
  intro w h
  obtain ⟨b,e⟩ := cover w h
  rw [e]
  cases prior <;> cases b <;> simp

open Precheck
def newBranch (k : Bool) := branches true false k false
def original : Bool × Bool := (true,false)

-- Old production is confirmed, new sale is confirmed. Knowledge was an
-- unobserved, stable field irrelevant to the old production branch.
theorem producer_miss : (∀ k, branches true true k false = original) ∧
    Gone (Image (fun _ => True) newBranch) original ∧
    Split (Image (fun _ => True) newBranch) := by
  refine ⟨fun k => ?_,⟨⟨_,false,trivial,rfl⟩,?_⟩,
    ⟨_,_,⟨false,trivial,rfl⟩,⟨true,trivial,rfl⟩,by decide⟩⟩
  · cases k <;> rfl
  · rintro ⟨w,_,e⟩
    cases w <;> contradiction

theorem one_question {X : Type} (obs : Bool → X) :
    (∀ a, Single (Image (fun b => obs b = obs a) newBranch)) ↔
      obs false ≠ obs true := by
  constructor
  · intro h same
    have e := (image_single _ _).mp (h true)
    exact (by decide : newBranch false ≠ newBranch true) (e.2 false true same rfl)
  · intro h a
    apply (image_single _ _).mpr
    refine ⟨⟨a,rfl⟩,?_⟩
    intro x y u v
    have eq := u.trans v.symm
    cases x <;> cases y <;> first | rfl | exact (h eq).elim | exact (h eq.symm).elim

-- In contrast, the unrestricted test 1??10 with old zero is infeasible
-- if eligibility, the label condition and knowledge are invariant.
theorem old_zero_excluded (p : Bool) : branches true p true false ≠ (false,false) := by
  cases p <;> decide

open CnLaw.Semantics.ThirdPartyWorkInjury

-- A change to the act being challenged preserves the rejection of a
-- particular reason, but cannot preserve the returned identity of that act.
theorem act_matters (k : Option Bool) :
    reviewRecognition true .nonAcceptance .compensationReceived ⟨k,some true⟩ =
      some .nonAcceptance ∧
    reviewRecognition true .negativeDetermination .compensationReceived ⟨k,some true⟩ =
      some .negativeDetermination ∧
    reviewRecognition true .nonAcceptance .compensationReceived ⟨k,some true⟩ ≠
      reviewRecognition true .negativeDetermination .compensationReceived ⟨k,some true⟩ := by
  have a := (recognition_compensation_ground true .nonAcceptance ⟨k,some true⟩).mpr ⟨rfl,rfl⟩
  have b := (recognition_compensation_ground true .negativeDetermination ⟨k,some true⟩).mpr ⟨rfl,rfl⟩
  exact ⟨a,b,by rw [a,b]; decide⟩

end Anchors
