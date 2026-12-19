import PeerB62
import Release62
import Compile61

/-!
Literally flatten any finite derivation tree of R61, retaining all signs.
The tree type can itself be infinite. No bounded search assumption here.
-/
namespace Trees62
open Derive61 Compile61 Release62 PeerC62
variable {A G I K W J : Type} {R : Norm A G} {g : G}
def literals (R : Norm A G) (g : G) (t : Tree R g) (l : A × Bool) :=
  ∃ path, Path l t path

theorem flatten (x : A → Bool) :
    Derives R x g ↔ PeerB62.Answer (literals R g) x := by
  rw [characterize]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t, fun l r => Exists.elim r (fun p u => h l p u)⟩
  · rintro ⟨t,h⟩
    exact ⟨t,fun l p u => h l ⟨p,u⟩⟩

/-- A common completion defeats every tree or none does. -/
theorem fall (x : A → Bool) (start : Derives R x g) (D : (A → Bool) → Prop) :
    (∃ y, D y ∧ ¬Derives R y g) ↔
      ∃ s : Tree R g → A × Bool, (∀ t, literals R g t (s t)) ∧
        ∃ y, D y ∧ PeerB62.Blocks s y := by
  rw [← PeerB62.loss_iff _ _ _ ((flatten x).mp start)]
  simp only [PeerB62.Lost,flatten]
  exact ⟨fun h => ⟨(flatten x).mp start,h⟩,And.right⟩

theorem rectangular (x : A → Bool) (start : Derives R x g) (P : A → Bool → Prop)
    (z : A → Bool) (hz : PeerB62.Box P z) :
    (∃ y, PeerB62.Box P y ∧ ¬Derives R y g) ↔
      ∃ s : Tree R g → A × Bool, (∀ t, literals R g t (s t)) ∧ PeerB62.Fits P s := by
  rw [fall x start]
  apply exists_congr
  intro s
  rw [PeerB62.joint_iff P z hz]

/-- Every new derivation has a feasible single tree, and conversely. -/
theorem rise (D : (A → Bool) → Prop) :
    (∃ y, D y ∧ Derives R y g) ↔ ∃ t : Tree R g, ∃ y, D y ∧ Derive61.Fits y t := by
  constructor
  · rintro ⟨y,d,h⟩
    obtain ⟨t,v⟩ := extract h
    exact ⟨t,y,d,v⟩
  · rintro ⟨t,y,d,h⟩
    exact ⟨y,d,build t h⟩

def same (R : Norm A G) (x : A → Bool) (D : (A → Bool) → Prop) (g : G) :=
  ∀ y, D y → (Derives R x g ↔ Derives R y g)

theorem signed_gate (x : A → Bool) (D : (A → Bool) → Prop) :
    same R x D g ↔
      (Derives R x g → ¬ ∃ s : Tree R g → A × Bool,
        (∀ t, literals R g t (s t)) ∧ ∃ y, D y ∧ PeerB62.Blocks s y) ∧
      (¬Derives R x g → ¬ ∃ t : Tree R g, ∃ y, D y ∧ Derive61.Fits y t) := by
  constructor
  · intro h
    constructor
    · intro old clash
      obtain ⟨y,d,u⟩ := (fall x old D).mpr clash
      exact u ((h y d).mp old)
    · intro old clash
      obtain ⟨y,d,u⟩ := (rise D).mpr clash
      exact old ((h y d).mpr u)
  · rintro ⟨hl,hr⟩ y d
    constructor
    · intro h
      exact Classical.byContradiction (fun n => hl h ((fall x h D).mp ⟨y,d,n⟩))
    · intro h
      exact Classical.byContradiction (fun n => hr n ((rise D).mp ⟨y,d,h⟩))

variable [DecidableEq G]
/-- A rule book, lexicon and facts may differ by world. Licensing is only
required at the question and at worlds that have not been independently ruled out. -/
theorem localized {L U : W → Prop} {F : J → W → Prop} (hu : PeerC62.Fits L U F U)
    (src : W → List (Block I)) (lex : W → Lex I A G) (x : W → A → Bool)
    (e : K → W → Prop) (o : G → Prop) (s : K → Prop)
    (law : G → W → Prop)
    (license : ∀ w, U w → Pass e s w → ∀ h,
        law h w ↔ Derives (legal (src w) (lex w)) (x w) h) :
    Ready L U F e law o s ↔
      let q := fun h w => engine (src w) (lex w) (x w) h = true
      NoExtra U e q o s ∧ Retain L U F e q o s := by
  let q := fun h w => engine (src w) (lex w) (x w) h = true
  have cmp (X) (hx : PeerC62.Fits L U F X) (h) :
      Answers X e law s h ↔ Answers X e q s h := by
    constructor
    · rintro ⟨w, hw, hp, yes⟩
      exact ⟨w,hw,hp,(source_to_output _ _ _ _).mpr
        ((license w (hx.2.1 w hw) hp h).mp yes)⟩
    · rintro ⟨w, hw, hp, yes⟩
      exact ⟨w,hw,hp,(license w (hx.2.1 w hw) hp h).mpr
        ((source_to_output _ _ _ _).mp yes)⟩
  change _ ↔ NoExtra U e q o s ∧ Retain L U F e q o s
  rw [← split hu]
  constructor
  · exact fun a X d => ⟨(a X d).1,fun h => ((a X d).2 h).trans (cmp X d h)⟩
  · exact fun a X d => ⟨(a X d).1,fun h => ((a X d).2 h).trans (cmp X d h).symm⟩

end Trees62
