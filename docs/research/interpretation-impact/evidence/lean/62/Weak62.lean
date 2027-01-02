import Release62
/-!
Semantic closure for alternative certificates and the positive-observation fragment.
A statement E k w means it is true at world w, not that it has in fact been verified.
-/
namespace Weak62
open Release62 PeerC62
variable {W I K G : Type} {L U : W → Prop} {F : I → W → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop}

def Common (L U : W → Prop) (F : I → W → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (k : K) :=
  ∀ s, Ready L U F e q o s → ∀ w, U w → Pass e s w → e k w

theorem weak_iff (hu : Fits L U F U) :
    (∃ s, WeakPlan L U F e q o (fun _ => True) s) ↔
    (∃ s, Ready L U F e q o s) ∧ NoExtra U e q o (Common L U F e q o) := by
  constructor
  · rintro ⟨s, ⟨_,r⟩,weak⟩
    refine ⟨⟨s,r⟩,fun w hw hp => ((split hu).mp r).1 w hw ?_⟩
    exact fun k hk => hp k (fun v rv y hy py => weak v trivial rv y hy py k hk)
  · rintro ⟨⟨s,r⟩,safe⟩
    have low (v : K → Prop) (rv : Ready L U F e q o v) :
        Weaker U e (Common L U F e q o) v :=
      fun w hw hp _ hk => hk v rv w hw hp
    exact ⟨Common L U F e q o,⟨trivial, (split hu).mpr
      ⟨safe,relax hu (low s r) ((split hu).mp r).2⟩⟩,fun v _ => low v⟩

theorem equivalent {adm : (K → Prop) → Prop} {s t : K → Prop}
    (a : WeakPlan L U F e q o adm s) (b : WeakPlan L U F e q o adm t) :
    ∀ w, U w → (Pass e s w ↔ Pass e t w) :=
  fun w h => ⟨b.2 s a.1.1 a.1.2 w h, a.2 t b.1.1 b.1.2 w h⟩

/-- Order available only to positive tests. -/
def Follows (e : K → W → Prop) (w v : W) := ∀ k, e k w → e k v
def Pos (U : W → Prop) (e : K → W → Prop) (g : W → Prop) (w : W) :=
  ∀ v, U v → Follows e w v → g v
def Increasing (U : W → Prop) (e : K → W → Prop) (h : W → Prop) :=
  ∀ w v, U w → U v → Follows e w v → h w → h v

theorem maximal (g : W → Prop) :
    Increasing U e (Pos U e g) ∧ (∀ w, U w → Pos U e g w → g w) ∧
    ∀ h, Increasing U e h → (∀ w, U w → h w → g w) → ∀ w, U w → h w → Pos U e g w := by
  exact ⟨fun _ _ _ _ le h v hv a => h v hv (fun k b => a k (le k b)),
    fun w hw h => h w hw (fun _ a => a),
    fun _ m ok w hw hp v hv le => ok v hv (m w v hw hv le hp)⟩

/-- Principal positive tests suffice. This need not be a finite formula. -/
theorem witness (g : W → Prop) (w : W) :
    Pos U e g w ↔ ∃ s, Pass e s w ∧ ∀ v, U v → Pass e s v → g v := by
  constructor
  · intro h
    exact ⟨fun k => e k w, fun k a => a, h⟩
  · rintro ⟨s, hw, ok⟩ v hv le
    exact ok v hv (fun k a => le k (hw k a))

/-- If explicit evidence of both polarities is allowed, the preorder reduces to equality.
Mere failure to obtain positive evidence does not justify the negative test. -/
def Signed (e : K → W → Prop) (kb : K × Bool) (w : W) :=
  if kb.2 then e kb.1 w else ¬e kb.1 w

theorem signed_iff (w v : W) :
    Follows (Signed e) w v ↔ ∀ k, e k w ↔ e k v := by
  constructor
  · intro h k
    exact ⟨h (k,true),fun hv => Classical.byContradiction
      (fun hw => (show ¬e k v from h (k,false) hw) hv)⟩
  · rintro h ⟨k,b⟩
    cases b <;> simp only [Signed,h k,imp_self]

theorem signed_weakest (g : W → Prop) (w : W) :
    Pos U (Signed e) g w ↔ ∀ v, U v → (∀ k, e k w ↔ e k v) → g v :=
  ⟨fun h v hv same => h v hv ((signed_iff w v).mpr same),
   fun h v hv step => h v hv ((signed_iff w v).mp step)⟩

def exclude (n : Nat) (w : Option Nat) : Prop := w ≠ some n

theorem infinite_boundary :
    Pos (fun _ => True) exclude (· = none) none ∧
    ∀ xs : List Nat, ∃ w, Pass exclude (· ∈ xs) w ∧ w ≠ none := by
  constructor
  · rintro (_|m) _ le
    · rfl
    · exact False.elim (le m (by simp [exclude]) rfl)
  · intro xs
    have high : ∃ n, ∀ k ∈ xs, k < n := by
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons a xs ih =>
        obtain ⟨n,h⟩ := ih
        refine ⟨a+n+1, fun k hk => ?_⟩
        rcases List.mem_cons.mp hk with rfl|m
        · omega
        · have := h k m
          omega
    obtain ⟨n,h⟩ := high
    refine ⟨some n,?_,by simp⟩
    intro k hk he
    exact (Nat.ne_of_lt (h k hk)) (Option.some.inj he).symm

end Weak62
