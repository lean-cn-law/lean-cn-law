import Kin
import Family
/- Exact elimination of the latent partition, including unobserved
   but named roles. Fin k names possible failures, not all sources. -/
namespace S6
open S5Envelope S5Trust
namespace File
variable {I C E W : Type} (b : File I)

def ClassMask (r : I → I → Prop) (f : I → C → Prop) :=
  ConstantOn r f ∧ Simple f ∧ ∀ i j c, f i c → f j c → r i j

theorem shrink {r : I → I → Prop} (v : b.Valid r) {f : I → C → Prop}
    (m : ClassMask r f) : b.Paint f :=
  ⟨fun i j c h => m.1 i j c (b.included v h),m.2.1,
    fun i j c a x y => v.2.2 i j a (m.2.2 i j c x y)⟩

theorem realize {f : I → C → Prop} (a : b.OK) (m : b.Paint f) :
    b.Valid (b.Glue f) ∧ ClassMask (b.Glue f) f := by
  obtain ⟨v,p⟩ := b.pasted a m
  exact ⟨v,p,m.2.1,fun i j c x y => .inr ⟨c,x,y⟩⟩

theorem masks (f : I → C → Prop) :
    (∃ r, b.Valid r ∧ ClassMask r f) ↔ b.OK ∧ b.Paint f := by
  constructor
  · rintro ⟨r,v,m⟩
    exact ⟨b.feasible.mp ⟨r,v⟩,b.shrink v m⟩
  · rintro ⟨a,m⟩
    exact ⟨_,b.realize a m⟩

variable (k : Nat) (dep : E → I → Prop)
def Hit (f : I → C → Prop) (e : E) := ∃ i c, dep e i ∧ f i c
def graph (r : I → I → Prop) : Profile E (I → Fin k → Prop) :=
  ⟨ClassMask r, fun f e => ¬ Hit dep f e⟩
def allGraphs := S5Family.union b.Valid (graph k dep)
def reduced : Profile E (I → Fin k → Prop) :=
  ⟨fun f => b.OK ∧ b.Paint f,fun f e => ¬ Hit dep f e⟩

theorem legal : (∃ h, (b.reduced k dep).legal h) ↔ b.OK := by
  refine ⟨fun ⟨_,p,_⟩ => p,fun h => ⟨fun _ _ => False,h,?_,?_,?_⟩⟩
  · exact fun _ _ _ _ x => x
  · exact fun _ _ _ x => x.elim
  · exact fun _ _ _ _ x => x.elim

variable (scope : W → Prop) (test : E → W → Prop) (s : E → Prop)
theorem compile (w : W) :
    ((b.allGraphs k dep).observe scope test).May s w ↔
      ((b.reduced k dep).observe scope test).May s w := by
  rw [show ((b.allGraphs k dep).observe scope test) =
      S5Family.joint b.Valid (graph k dep) scope test from rfl, S5Family.may]
  constructor
  · rintro ⟨r,v,f,d,m,a⟩
    exact ⟨f,d,(b.masks f).mp ⟨r,v,m⟩,a⟩
  · rintro ⟨f,d,t,a⟩
    obtain ⟨r,v,m⟩ := (b.masks f).mpr t
    exact ⟨r,v,f,d,m,a⟩

def Possible (w : W) :=
  scope w ∧ b.OK ∧ ∃ f : I → Fin k → Prop, b.Paint f ∧
    ∀ e, s e → ¬test e w → Hit dep f e

theorem obstruction (w : W) :
    ((b.allGraphs k dep).observe scope test).May s w ↔ b.Possible k dep scope test s w := by
  rw [b.compile]
  constructor
  · rintro ⟨f,d,⟨a,m⟩,p⟩
    exact ⟨d,a,f,m,fun e u n => Classical.byContradiction fun z => n (p e u z)⟩
  · rintro ⟨d,a,f,m,h⟩
    exact ⟨f,d,⟨a,m⟩,fun e u z => Classical.byContradiction fun n => z (h e u n)⟩

theorem decideRelease (p : W → Prop) :
    ((b.allGraphs k dep).observe scope test).Release s p ↔
      (∃ w, b.Possible k dep scope test s w) ∧
        ∀ w, ¬p w → ¬ b.Possible k dep scope test s w := by
  rw [Model.certificate,Model.cut]
  unfold Model.Live
  simp only [b.obstruction k dep scope test s]

-- Refining the same/different registry only removes possible worlds.
-- This does not imply that a nonempty certificate remains nonempty.
theorem stronger (b' : File I) (sub : ∀ r, b'.Valid r → b.Valid r) (w : W)
    (h : b'.Possible k dep scope test s w) : b.Possible k dep scope test s w := by
  obtain ⟨⟨r,f⟩,a,⟨v,q⟩,e⟩ := (b'.obstruction k dep scope test s w).mpr h
  exact (b.obstruction k dep scope test s w).mp ⟨(r,f),a,⟨sub r v,q⟩,e⟩

-- A failure budget of one means one compatible cluster hitting all
-- objections, not a possibly different cluster for each objection.
def Cluster (sour : I → Prop) :=
  (∀ i j, b.Path i j → sour i → sour j) ∧
  ∀ i j, b.apart i j → sour i → ¬sour j

theorem one (w : W) :
    b.Possible 1 dep scope test s w ↔ scope w ∧ b.OK ∧
    ∃ src, b.Cluster src ∧ ∀ e, s e → ¬test e w → ∃ i, dep e i ∧ src i := by
  constructor
  · rintro ⟨d,q,f,m,a⟩
    refine ⟨d,q,fun i => f i 0,⟨fun i j => m.1 i j 0,fun i j => m.2.2 i j 0⟩,?_⟩
    intro e u n
    obtain ⟨i,c,h,p⟩ := a e u n
    rw [Subsingleton.elim c 0] at p
    exact ⟨i,h,p⟩
  · rintro ⟨d,q,z,⟨u,v⟩,a⟩
    refine ⟨d,q,fun i _ => z i,⟨fun i j _ => u i j,fun _ _ _ _ _ =>
      Subsingleton.elim _ _,fun i j _ => v i j⟩,?_⟩
    intro e t n
    obtain ⟨i,h,p⟩ := a e t n
    exact ⟨i,0,h,p⟩
end File
end S6
