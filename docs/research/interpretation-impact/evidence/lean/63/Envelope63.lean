import PeerA63
import PeerB63
/-!
Both facts and admissible external explanations may be incomplete.
A point is a *joint* possibility. Its label is already a set of answers.
No appeal to a majority or to a distinguished "true" interpretation.
-/
namespace Envelope63
variable {X S G I : Type}

def Has (s : X → S) (i : S) := ∃ x, s x = i
def Lower (s : X → S) (t : X → G → Prop) (i : S) (g : G) :=
  ∀ x, s x = i → t x g
def Upper (s : X → S) (t : X → G → Prop) (i : S) (g : G) :=
  ∃ x, s x = i ∧ t x g
def Clash (s : X → S) (t : X → G → Prop) (i : S) (g : G) :=
  ∃ x y, s x = i ∧ s y = i ∧ t x g ∧ ¬ t y g
def Works (s : X → S) (t : X → G → Prop) (d : S → G → Prop) :=
  ∀ x g, d (s x) g ↔ t x g

variable {s : X → S} {t : X → G → Prop} {i : S} {g : G}

theorem consistent (live : Has s i) : Lower s t i g → Upper s t i g := by
  obtain ⟨x,e⟩ := live
  exact fun h => ⟨x,e,h x e⟩

theorem sharp : Clash s t i g ↔ Upper s t i g ∧ ¬ Lower s t i g := by
  constructor
  · rintro ⟨x,y,h,k,a,b⟩
    exact ⟨⟨x,h,a⟩,fun e => b (e y k)⟩
  · rintro ⟨⟨x,h,a⟩,b⟩
    exact Classical.byContradiction fun c =>
      b fun y k => Classical.byContradiction fun u => c ⟨x,y,h,k,a,u⟩

theorem local_exact (live : Has s i) :
    (∀ g, Lower s t i g ↔ Upper s t i g) ↔
      ∃ r : G → Prop, ∀ x, s x = i → ∀ g, r g ↔ t x g := by
  constructor
  · exact fun h => ⟨Upper s t i, fun x a g =>
      ⟨fun m => (h g).mpr m x a, fun m => ⟨x,a,m⟩⟩⟩
  · rintro ⟨r,k⟩ g
    refine ⟨consistent live,?_⟩
    rintro ⟨x,e,b⟩ y f
    exact (k y f g).mp ((k x e g).mpr b)

theorem decoder : (∃ d, Works s t d) ↔ PeerA63.Enough s t := by
  constructor
  · rintro ⟨d,h⟩ x y e g
    rw [← h x g,← h y g,e]
  · intro h
    refine ⟨Upper s t,fun x g => ⟨?_,fun a => ⟨x,rfl,a⟩⟩⟩
    rintro ⟨y,e,b⟩
    exact (h y x e g).mp b

theorem impossible : (¬ ∃ d, Works s t d) ↔ ∃ z a, Clash s t z a := by
  rw [decoder]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro x y e a
    exact ⟨fun b => Classical.byContradiction (fun u => no ⟨_,a,x,y,e,rfl,b,u⟩),
      fun b => Classical.byContradiction (fun u => no ⟨_,a,y,x,rfl,e,b,u⟩)⟩
  · rintro ⟨_,a,x,y,e,f,b,c⟩ h
    exact c ((h x y (e.trans f.symm) a).mp b)

/-- A finite class table can be exact without enumerating the original X.
The converse requires both signs to be realised, not just upper soundness. -/
def MapSign (s : X → S) (t : X → G → Prop) (u : I → S) (v : I → G → Prop) :=
  ∀ x g, ∃ j, u j = s x ∧ (v j g ↔ t x g)

theorem transfer {u : I → S} {v : I → G → Prop}
    (m : MapSign s t u v) {d} (ok : Works u v d) : Works s t d := by
  intro x g
  obtain ⟨j,e,b⟩ := m x g
  rw [← e,ok]
  exact b

theorem no_model {u : I → S} {v : I → G → Prop}
    (back : MapSign u v s t) (bad : ¬∃ d, Works u v d) : ¬∃ d, Works s t d := by
  rintro ⟨d,h⟩
  exact bad ⟨d,transfer back h⟩

theorem transport {u : I → S} {v : I → G → Prop}
    (m : MapSign s t u v) (back : MapSign u v s t) :
    (Upper s t i g ↔ Upper u v i g) ∧ (Lower s t i g ↔ Lower u v i g) := by
  constructor
  · constructor
    · rintro ⟨x,a,b⟩
      obtain ⟨j,e,h⟩ := m x g
      exact ⟨j,e.trans a,h.mpr b⟩
    · rintro ⟨j,a,b⟩
      obtain ⟨x,e,h⟩ := back j g
      exact ⟨x,e.trans a,h.mpr b⟩
  · constructor
    · intro l j a
      obtain ⟨x,e,h⟩ := back j g
      exact h.mp (l x (e.trans a))
    · intro l x a
      obtain ⟨j,e,h⟩ := m x g
      exact h.mp (l j (e.trans a))

theorem finer {u : X → I} (refineS : ∀ x y, u x = u y → s x = s y) (x : X) :
    (Lower s t (s x) g → Lower u t (u x) g) ∧
    (Upper u t (u x) g → Upper s t (s x) g) := by
  refine ⟨fun h y e => h y (refineS _ _ e),?_⟩
  rintro ⟨y,e,a⟩
  exact ⟨y,refineS _ _ e,a⟩

/- All solutions within a world family and a decoder for a common public
interface are distinct quantifier orders. -/
variable {H W : Type}
def Per (v : W → S) (f : H → W → G → Prop) := ∀ h, ∃ d, Works v (f h) d
def Shared (v : W → S) (f : H → W → G → Prop) :=
  ∃ d, ∀ h, Works v (f h) d
def SameFacts (f : H → W → G → Prop) :=
  ∀ h j w g, f h w g ↔ f j w g

theorem split (v : W → S) (f : H → W → G → Prop) :
    Shared v f ↔ Per v f ∧ SameFacts f := by
  constructor
  · rintro ⟨d,a⟩
    exact ⟨fun h => ⟨d,a h⟩, fun h j w g => (a h w g).symm.trans (a j w g)⟩
  · rintro ⟨p,c⟩
    refine ⟨fun z g => ∃ j w, v w = z ∧ f j w g, fun h w g => ⟨?_,fun a => ⟨h,w,rfl,a⟩⟩⟩
    rintro ⟨j,u,e,b⟩
    exact (c j h w g).mp (((decoder.mp (p j)) u w e g).mp b)

theorem separate (f : H → W → G → Prop) (c : ¬SameFacts f) (v : W → S) :
    ¬Shared v f := fun h => c ((split v f).mp h).2

theorem domain_counter :
    let X := Bool
    let s : X → Unit := fun _ => ()
    let h : X → Bool := id
    let w : X → Bool := id
    let t : X → Bool → Prop := fun x a => a = x
    PeerA63.Enough (fun x => (h x,s x)) t ∧ PeerA63.Enough w t ∧
    ¬PeerA63.Enough s t := by
  dsimp only
  constructor
  · intro x y e a
    have d : x = y := congrArg Prod.fst e
    rw [d]
  · constructor
    · intro x y e a
      change x = y at e
      rw [e]
    · intro b
      exact Bool.false_ne_true ((b false true rfl false).mp rfl)

theorem finite_boundary (o : X → Nat → Bool) (t : X → G → Prop) :
    (¬∃ n : Nat, ∃ d, Works (fun x => fun i : Fin n => o x i) t d) ↔
    ∃ z, PeerB63.Boundary o t z := by
  rw [← PeerB63.boundary_iff]
  apply not_congr
  constructor
  · rintro ⟨n,h⟩
    refine ⟨n, fun x y e => funext (fun g => propext ?_)⟩
    exact decoder.mp h x y (funext fun i => e i i.isLt) g
  · rintro ⟨n,h⟩
    refine ⟨n,decoder.mpr ?_⟩
    intro x y e g
    exact iff_of_eq (congrFun (h x y fun i hi => congrFun e ⟨i,hi⟩) g)
end Envelope63
