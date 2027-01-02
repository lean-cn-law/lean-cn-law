import JointRows
import Carry
import PeerA63

namespace Audit46
open OpenExt
variable {X A W E V : Type}

structure Packet (X A W E V : Type) where
  domain : State X → Prop
  source : Rules X (Sum A E)
  truth : State X → V
  seen : State X → E → Bool
  kind : V → A → Prop
  heads : List A
  model : Policy.Model W E V
  rows : List W
  atRow : W → State X
  held : E → Bool
  history : List Bool

variable (f : Packet X A W E V)
def tab := Carry.restrict f.model f.held
def outer : Policy.Model (State X) E V :=
  ⟨f.seen,f.truth,(tab f).menu,f.model.price⟩
def slots := f.heads.map (Sum.inl (β := E)) ++ (tab f).menu.map (Sum.inr (α := A))
def mark (v : V) (read : E → Bool) : Sum A E → Prop
  | .inl a => f.kind v a
  | .inr e => read e = true
def listed (x : State X) := ∃ w ∈ f.rows, f.atRow w = x
def tied (x : State X) (w : W) :=
  f.truth x = f.model.target w ∧ ∀ e ∈ (tab f).menu, f.seen x e = f.model.read w e

-- Authorship of this independent vocabulary, domain and binding belongs
-- outside the engine. Rows must be genuine, even if they look equivalent.
structure Evidence (f : Packet X A W E V) : Prop where
  basis : ∃ d b, Width f.source d ∧ BlockBound f.source b ∧
    Basis f.domain ((slots f).length * max d b) (listed f)
  distinct : ∀ a b, (∀ h ∈ f.heads, f.kind a h ↔ f.kind b h) → a = b
  raw : ∀ x, f.domain x → ∀ j ∈ slots f,
    mark f (f.truth x) (f.seen x) j ↔ Gives f.source j x
  genuine : ∀ w ∈ f.rows, f.domain (f.atRow w)
  checked : ∀ w ∈ f.rows, ∀ j ∈ slots f,
    mark f (f.model.target w) (f.model.read w) j ↔ Gives f.source j (f.atRow w)

theorem bind (c : Evidence f) {x w} (hx : f.domain x) (hw : w ∈ f.rows)
    (eq : ∀ j ∈ slots f, Gives f.source j x ↔ Gives f.source j (f.atRow w)) :
    tied f x w := by
  have cmp (j) (hj : j ∈ slots f) :=
    ((c.raw x hx j hj).trans (eq j hj)).trans (c.checked w hw j hj).symm
  constructor
  · apply c.distinct
    intro a ha
    exact cmp (.inl a) (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)))
  · intro e he
    have h : f.seen x e = true ↔ f.model.read w e = true :=
      cmp (.inr e) (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e,he,rfl⟩)))
    cases a : f.seen x e <;> cases b : f.model.read w e <;> try simp [a,b] at h <;> rfl

theorem represent (c : Evidence f) :
    (∀ x, f.domain x → ∃ w ∈ f.rows, tied f x w) ∧
    (∀ w ∈ f.rows, ∃ x, f.domain x ∧ tied f x w) := by
  obtain ⟨_,_,wd,bb,base⟩ := c.basis
  constructor
  · intro x hx
    obtain ⟨_,_,⟨w,hw,rfl⟩,eq⟩ := JointRows.representatives wd bb (slots f) base x hx
    exact ⟨w,hw,bind f c hx hw eq⟩
  · exact fun w hw => ⟨_,c.genuine w hw,bind f c (c.genuine w hw) hw (fun _ _ => Iff.rfl)⟩

-- A joint test may inspect the entire outcome, including a set of results,
-- and all permitted observations on that very same configuration.
def view (m : Policy.Model W E V) (w : W) : V × ({e // e ∈ m.menu} → Bool) :=
  (m.target w,fun e => m.read w e.val)

theorem image (c : Evidence f) (p : V × ({e // e ∈ (tab f).menu} → Bool) → Prop) :
    (∃ x, f.domain x ∧ p (view (outer f) x)) ↔ ∃ w ∈ f.rows, p (view (tab f) w) := by
  have eq {x w} (h : tied f x w) : view (outer f) x = view (tab f) w :=
    Prod.ext h.1 (funext fun e => h.2 _ e.property)
  constructor
  · rintro ⟨x,hx,t⟩
    obtain ⟨w,hw,z⟩ := (represent f c).1 x hx
    exact ⟨w,hw,(eq z) ▸ t⟩
  · rintro ⟨w,hw,t⟩
    obtain ⟨x,hx,z⟩ := (represent f c).2 w hw
    exact ⟨x,hx,(eq z).symm ▸ t⟩

theorem inhabited_iff (c : Evidence f) : (∃ x, f.domain x) ↔ ∃ w, w ∈ f.rows := by
  simpa only [and_true] using image f c (fun _ => True)

def holds {Z : Type} (m : Policy.Model Z E V) (z : Z) (p : Policy.Plan E V) (b : Nat) :=
  Policy.good m p z ∧ Policy.cost m z p ≤ b

theorem follow {x w} (h : tied f x w) (p : Policy.Plan E V) (b : Nat) :
    holds (outer f) x p b ↔ holds (tab f) w p b := by
  induction p generalizing b with
  | stop v =>
    change ((True ∧ v = f.truth x) ∧ 0 ≤ b) ↔ ((True ∧ v = f.model.target w) ∧ 0 ≤ b)
    rw [h.1]
  | ask e l r il ir =>
    have step {Z : Type} (m : Policy.Model Z E V) (z : Z) :
        holds m z (.ask e l r) b ↔ e ∈ m.menu ∧ m.price e ≤ b ∧
          (if m.read z e then holds m z l (b - m.price e) else holds m z r (b - m.price e)) := by
      cases hz : m.read z e <;>
        simp only [holds,Policy.good,Policy.legal,Policy.run,Policy.cost,hz,ite_true,ite_false,Bool.false_eq_true] <;>
        constructor
      all_goals
        first
        | rintro ⟨⟨⟨a,k⟩,u⟩,le⟩
          exact ⟨a,by omega,⟨k,u⟩,by omega⟩
        | rintro ⟨a,g,⟨k,u⟩,le⟩
          exact ⟨⟨⟨a,k⟩,u⟩,by omega⟩
    rw [step,step]
    refine and_congr_right fun he => ?_
    have same : (outer f).read x e = (tab f).read w e := h.2 _ he
    rw [same]
    change f.model.price e ≤ b ∧ _ ↔ f.model.price e ≤ b ∧ _
    split <;> exact and_congr Iff.rfl (by first | apply il | apply ir)
end Audit46
