import Converge62
import Durable62
/-!
Correct quotienting retains a row per observable type per pool, containing
both its presence bit and the union of complete target objects it witnesses.
Signatures alone are not answer representatives. Tables can be deduplicated
as wholes. No type must be assigned a real legal witness on its own authority.
-/
namespace Profile62
open Core62 Converge62 Weak62 Release62 Isolation62 PeerC62
variable {W G K : Type} {A : (W → Prop) → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop}

structure Table (K G : Type) where
  live : (K → Prop) → Prop
  has : G → (K → Prop) → Prop

def key (e : K → W → Prop) (w : W) : K → Prop := fun k => e k w

def table (e : K → W → Prop) (q : G → W → Prop) (X : W → Prop) : Table K G :=
  ⟨fun s => ∃ v, X v ∧ key e v = s,fun g s => ∃ v, X v ∧ key e v = s ∧ q g v⟩
def tables (A : (W → Prop) → Prop) (e : K → W → Prop) (q : G → W → Prop)
    (b : Table K G) := ∃ X, A X ∧ table e q X = b

def TStep (B : Table K G → Prop) (o : G → Prop)
    (r : (K → Prop) → Prop) (s : K → Prop) :=
  ∀ t, Sub s t → ∀ b, B b → b.live t →
    (∀ g, b.has g t → o g) ∧ (∀ g, o g → ∃ z, b.has g z ∧ r z)

def TIter (B : Table K G → Prop) (o : G → Prop) : Nat → (K → Prop) → Prop
| 0 => fun _ => True
| n+1 => TStep B o (TIter B o n)

theorem lift {r : (K → Prop) → Prop} {p : W → Prop} (hyp : ∀ w, p w ↔ r (key e w)) (w : W) :
    Step A e q o p w ↔ TStep (tables A e q) o r (key e w) := by
  constructor
  · intro a t le b hb h
    obtain ⟨X,x,rfl⟩ := hb
    obtain ⟨v,z,rfl⟩ := h
    constructor
    · rintro g ⟨u,i,s,qu⟩
      have m : Sub (key e w) (key e u) := s.symm ▸ le
      exact (a u m X x i).1 g qu
    · intro g k
      obtain ⟨u,i,p',qu⟩ := (a v le X x z).2 g k
      exact ⟨key e u,⟨u,i,rfl,qu⟩,(hyp u).mp p'⟩
  · intro h v inc X x z
    have a := h (key e v) inc _ ⟨X,x,rfl⟩ ⟨v,z,rfl⟩
    refine ⟨fun g t => a.1 g ⟨v,z,rfl,t⟩,fun g t => ?_⟩
    obtain ⟨s,⟨u,ux,rfl,gu⟩,m⟩ := a.2 g t
    exact ⟨u,ux,(hyp u).mpr m,gu⟩

theorem iterate (n : Nat) (w : W) :
    Stage A e q o n w ↔ TIter (tables A e q) o n (key e w) := by
  induction n generalizing w with
  | zero => exact Iff.rfl
  | succ n ih => exact lift ih w

theorem quotient {ws : List W} (cov : Cover e ws) (w : W) :
    Core A e q o w ↔ TIter (tables A e q) o ws.length (key e w) := by
  rw [← terminates cov]
  exact iterate ws.length w

/-- Every part of the proof refers to the same legal pool. -/
theorem report {X p : W → Prop} {r : (K → Prop) → Prop} (hyp : ∀ w, p w ↔ r (key e w)) :
    (Hit X p ∧ Exact X p q o) ↔
    (∃ t, (table e q X).live t ∧ r t) ∧
    (∀ g, o g ↔ ∃ t, (table e q X).has g t ∧ r t) := by
  constructor
  · rintro ⟨⟨w,z,ok⟩,h⟩
    refine ⟨⟨_,⟨w,z,rfl⟩,(hyp w).mp ok⟩,fun g => ⟨?_,?_⟩⟩
    · intro t
      obtain ⟨v,z,a,u⟩ := (h g).mp t
      exact ⟨_,⟨v,z,rfl,u⟩,(hyp v).mp a⟩
    · rintro ⟨_,⟨v,z,rfl,u⟩,a⟩
      exact (h g).mpr ⟨v,z,(hyp v).mpr a,u⟩
  · rintro ⟨⟨_,⟨w,z,rfl⟩,ok⟩,h⟩
    refine ⟨⟨w,z,(hyp w).mpr ok⟩,fun g => ⟨?_,?_⟩⟩
    · intro t
      obtain ⟨_,⟨v,z,rfl,u⟩,a⟩ := (h g).mp t
      exact ⟨v,z,(hyp v).mpr a,u⟩
    · rintro ⟨v,z,a,u⟩
      exact (h g).mpr ⟨_,⟨v,z,rfl,u⟩,(hyp v).mp a⟩

theorem not_one :
    let obs := fun (_ : Unit) (_ : Bool) => True
    let ask := fun (g w : Bool) => g = w
    (∀ w v, key obs w = key obs v) ∧
    (∀ g, (table obs ask (fun _ => True)).has g (key obs true)) ∧
    ∀ w, ¬∀ g, ask g w := by
  exact ⟨fun _ _ => rfl,fun g => ⟨g,trivial,rfl,rfl⟩, fun w h => by
    have b : false = true := (h false).trans (h true).symm
    cases b⟩

end Profile62
