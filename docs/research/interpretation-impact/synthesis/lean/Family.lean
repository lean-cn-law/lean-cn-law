import Envelope
import Portfolio

/- Uncertain lineage is a family of entire admissible graphs. A graph is
   selected once per possible world, before evaluating any of its edges. -/
namespace S5Family
open S5Envelope S5Trust
variable {E H G W : Type} (A : G → Prop) (ps : G → Profile E H)
    (s : E → Prop) (d : W → Prop) (a : E → W → Prop)
def union : Profile E (G × H) :=
  ⟨fun gh => A gh.1 ∧ (ps gh.1).legal gh.2,fun gh => (ps gh.1).intact gh.2⟩
def joint := (union A ps).observe d a
theorem may (x : W) :
    (joint A ps d a).May s x ↔ ∃ g, A g ∧ ((ps g).observe d a).May s x := by
  constructor
  · rintro ⟨⟨g,h⟩,m,⟨v,q⟩,f⟩
    exact ⟨g,v,h,m,q,f⟩
  · rintro ⟨g,v,h,m,q,f⟩
    exact ⟨(g,h),m,⟨v,q⟩,f⟩

theorem certificate (p : W → Prop) :
    (joint A ps d a).Release s p ↔
      (∃ g, A g ∧ ((ps g).observe d a).Live s) ∧
      (∀ g, A g → ((ps g).observe d a).Entails s p) := by
  constructor
  · rintro ⟨⟨x,i⟩,t⟩
    obtain ⟨g,v,y⟩ := (may ..).mp i
    exact ⟨⟨g,v,x,y⟩,fun g v w q => t w ((may ..).mpr ⟨g,v,q⟩)⟩
  · rintro ⟨⟨g,v,x,y⟩,t⟩
    refine ⟨⟨x,(may ..).mpr ⟨g,v,y⟩⟩,?_⟩
    intro w f
    obtain ⟨k,i,q⟩ := (may ..).mp f
    exact t k i w q

-- A simulation may be sound without a perfectly named copy of the
-- actual graph. One whole reported graph must witness each real mask.
theorem sufficient {L : Type} (real : Profile E L) (p : W → Prop)
    (ok : real.Shadow (union A ps) s)
    (proof : (joint A ps d a).Release s p) : (real.observe d a).Entails s p := by
  intro w f
  exact proof.2 w (real.sufficient _ _ ok d a w f)

theorem exactProfile {L : Type} (real : Profile E L)
    (nonempty : ∃ g, A g ∧ ∃ h, (ps g).legal h) :
    real.Predicts (union A ps) s ↔
      ∀ h, real.legal h → ∃ g, A g ∧ ∃ k, (ps g).legal k ∧
        ∀ e, s e → (ps g).intact k e → real.intact h e := by
  obtain ⟨g,v,k,j⟩ := nonempty
  rw [← Profile.tight real (union A ps) s ⟨(g,k),v,j⟩]
  constructor
  · intro l h f
    obtain ⟨⟨u,i⟩,⟨b,t⟩,r⟩ := l h f
    exact ⟨u,b,i,t,r⟩
  · intro l h f
    obtain ⟨u,b,i,t,r⟩ := l h f
    exact ⟨(u,i),⟨b,t⟩,r⟩

-- With the same failure catalogue across graphs, assuming the union
-- of each individual claim's possible causes is conservative, not exact.
def smear (legal : H → Prop) : Profile E H :=
  ⟨legal,fun h e => ∀ g, A g → (ps g).intact h e⟩
theorem projection (legal : H → Prop) (same : ∀ g, A g → ∀ h, (ps g).legal h → legal h) :
    (union A ps).Shadow (smear A ps legal) s := by
  rintro ⟨g,h⟩ ⟨v,m⟩
  exact ⟨h,same g v h m,fun e _ p => p g v⟩

-- A smallest strict example with two checks. A swap of which check is
-- disabled leaves one intact in every single graph. The projection
-- invents a simultaneous failure. No alternative requires both to fail.
def swap (g : Bool) : Profile Bool Unit := ⟨fun _ => True,fun _ e => e = g⟩
def dead := smear (fun _ => True) swap (fun _ => True)
def permit (_ x : Bool) := x = false
theorem strict :
    (joint (fun _ => True) swap (fun _ => True) permit).Release
      (fun _ => True) (fun x => x = false) ∧
    (dead.observe (fun _ => True) permit).May (fun _ => True) true := by
  constructor
  · refine ⟨⟨false,(true,()),trivial,⟨trivial,trivial⟩,fun _ _ _ => rfl⟩,?_⟩
    rintro x ⟨⟨g,_⟩,_,_,t⟩
    exact t g trivial rfl
  · refine ⟨(),trivial,trivial,?_⟩
    intro e _ m
    have q : e = !e := m (!e) trivial
    cases e <;> contradiction

end S5Family
