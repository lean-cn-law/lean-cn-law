import Release62
/-!
Planning before evidence and inference after truthful evidence have different
quantifiers. An observed bundle excludes every candidate pool having no survivor.
We require the resulting class of pools to be nonempty.
-/
namespace After62
open Release62 PeerC62
variable {W I K G : Type} {L U : W → Prop} {F : I → W → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop} {s t u : K → Prop}

def Post (L U : W → Prop) (F : I → W → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (s : K → Prop) :=
  Feasible U e s ∧ ∀ X, Fits L U F X → Feasible X e s → ∀ g, o g ↔ Answers X e q s g

def plus (F : I → W → Prop) (A : W → Prop) : Option I → W → Prop
  | none => A
  | some i => F i

theorem enrich (A X : W → Prop) :
    Fits L U (plus F A) X ↔ Fits L U F X ∧ Hit X A := by
  constructor
  · intro h
    exact ⟨⟨h.1,h.2.1,fun i => h.2.2 (some i)⟩,h.2.2 none⟩
  · rintro ⟨h,p⟩
    refine ⟨h.1,h.2.1,?_⟩
    rintro (_|i)
    · exact p
    · exact h.2.2 i

def Constant (U : W → Prop) (e : K → W → Prop) (s : K → Prop) (B : W → Prop) :=
  ∀ w, U w → Pass e s w → B w

theorem conditional (hu : Fits L U F U) (live : Feasible U e s) (B : W → Prop) :
    (∀ X, Fits L U F X → Feasible X e s → Hit X (fun w => Pass e s w ∧ B w)) ↔
      Forced L U F (fun w => Pass e s w ∧ B w) ∨ Constant U e s B := by
  constructor
  · intro h
    have hu' : Fits L U (plus F (Pass e s)) U := (enrich _ _).mpr ⟨hu,live⟩
    have hh := (forced_iff hu' (fun w => Pass e s w ∧ B w)).mp
      (fun X hx => h X ((enrich _ _).mp hx).1 ((enrich _ _).mp hx).2)
    rcases hh with a|⟨_|i,b⟩
    · exact .inl (.inl a)
    · exact .inr (fun w hw hp => (b w hw hp).2)
    · exact .inl (.inr ⟨i,b⟩)
  · rintro (forced|uniform) X hx p
    · exact (forced_iff hu _).mpr forced X hx
    · obtain ⟨w, hw, hp⟩ := p
      exact ⟨w,hw,hp,uniform w (hx.2.1 w hw) hp⟩

theorem post_iff (hu : Fits L U F U) :
    Post L U F e q o s ↔ Feasible U e s ∧ NoExtra U e q o s ∧
      ∀ g, o g → Forced L U F (fun w => Pass e s w ∧ q g w) ∨ Constant U e s (q g) := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a,fun w hw hp g hg => (h U hu a g).mpr ⟨w,hw,hp,hg⟩,
      fun g ho => (conditional hu a _).mp (fun X hx p => (h X hx p g).mp ho)⟩
  · rintro ⟨a,h,c⟩
    refine ⟨a, fun X hx p g => ⟨fun ho =>
      (conditional hu a _).mpr (c g ho) X hx p, ?_⟩⟩
    rintro ⟨w,hw,hp,hg⟩
    exact h w (hx.2.1 w hw) hp g hg

theorem prior_iff (hu : Fits L U F U) :
    Ready L U F e q o s ↔ Post L U F e q o s ∧ Forced L U F (Pass e s) := by
  constructor
  · intro h
    exact ⟨⟨(h U hu).1,fun X hx _ => (h X hx).2⟩,((split hu).mp h).2.1⟩
  · rintro ⟨⟨_,h⟩,f⟩ X hx
    have p := (forced_iff hu _).mpr f X hx
    exact ⟨p,h X hx p⟩

/-- Assign some reported answers to the homogeneous branch. For fixed assignment
the first half strengthens, the second weakens under additional declarations. -/
def Top (U : W → Prop) (e : K → W → Prop) (q : G → W → Prop)
    (o d : G → Prop) (s : K → Prop) :=
  NoExtra U e q o s ∧ ∀ g, o g → d g → Constant U e s (q g)

def Bottom (L U : W → Prop) (F : I → W → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o d : G → Prop) (s : K → Prop) :=
  Feasible U e s ∧ ∀ g, o g → ¬d g → Forced L U F (fun w => Pass e s w ∧ q g w)

theorem branches (hu : Fits L U F U) :
    Post L U F e q o s ↔ ∃ d, Top U e q o d s ∧ Bottom L U F e q o d s := by
  rw [post_iff hu]
  constructor
  · rintro ⟨a,h,c⟩
    exact ⟨fun g => Constant U e s (q g),⟨h,fun _ _ z => z⟩,
      ⟨a,fun g ho hn => (c g ho).resolve_right hn⟩⟩
  · rintro ⟨d,⟨h,b⟩,a,c⟩
    refine ⟨a,h,fun g ho => ?_⟩
    by_cases v : d g
    · exact .inr (b g ho v)
    · exact .inl (c g ho v)

theorem top_up {d : G → Prop} (h : Sub s t) (v : Top U e q o d s) : Top U e q o d t :=
  ⟨grow h v.1, fun g a b w hw hp => v.2 g a b w hw (fun k z => hp k (h k z))⟩

theorem bottom_down {d : G → Prop} (hu : Fits L U F U)
    (h : Sub s t) (v : Bottom L U F e q o d t) : Bottom L U F e q o d s := by
  obtain ⟨w,hw,hp⟩ := v.1
  exact ⟨⟨w,hw,fun k a => hp k (h k a)⟩, fun g a b =>
    transferHit (fun _ _ z => ⟨fun k x => z.1 k (h k x),z.2⟩) hu (v.2 g a b)⟩

theorem branch_between {d : G → Prop} (hu : Fits L U F U) (a : Sub s t) (b : Sub t u)
    (hs : Top U e q o d s) (hu' : Bottom L U F e q o d u) : Post L U F e q o t :=
  (branches hu).mpr ⟨d,top_up a hs,bottom_down hu b hu'⟩

/-- A minimal posterior certificate must be minimal in its own increasing half;
one must still compare the surviving candidates across assignments. -/
theorem prune (hu : Fits L U F U) (m : Min (Post L U F e q o) s) :
    ∃ d, Min (Top U e q o d) s ∧ Bottom L U F e q o d s := by
  obtain ⟨d,x,y⟩ := (branches hu).mp m.1
  exact ⟨d,⟨x,fun v h hv => m.2 v h ((branches hu).mpr
    ⟨d,hv,bottom_down hu h y⟩)⟩,y⟩
end After62
