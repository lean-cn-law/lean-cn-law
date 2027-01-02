import Use

namespace Policy
variable {W Q V : Type}

structure Model (W Q V : Type) where
  read : W → Q → Bool
  target : W → V
  menu : List Q
  price : Q → Nat

inductive Plan (Q V : Type) where
  | stop (out : V)
  | ask (q : Q) (yes no : Plan Q V)

variable (m : Model W Q V)

def branch (d : List W) (q : Q) (s : Bool) :=
  d.filter fun w => decide (m.read w q = s)

theorem member {d : List W} {q : Q} {s : Bool} {w : W} :
    w ∈ branch m d q s ↔ w ∈ d ∧ m.read w q = s := by
  simp [branch]

def run (w : W) : Plan Q V → V
  | .stop v => v
  | .ask q l r => if m.read w q then run w l else run w r

def cost (w : W) : Plan Q V → Nat
  | .stop _ => 0
  | .ask q l r => m.price q + if m.read w q then cost w l else cost w r

def legal (w : W) : Plan Q V → Prop
  | .stop _ => True
  | .ask q l r => q ∈ m.menu ∧ if m.read w q then legal w l else legal w r

def good (p : Plan Q V) (w : W) :=
  legal m w p ∧ run m w p = m.target w

def fits (d : List W) (p : Plan Q V) (b : Nat) :=
  ∀ w ∈ d, good m p w ∧ cost m w p ≤ b

def attainable (d : List W) (b : Nat) := ∃ p, fits m d p b

theorem relax {p : Plan Q V} {d : List W} {a b : Nat}
    (h : fits m d p a) (le : a ≤ b) : fits m d p b :=
  fun w hw => ⟨(h w hw).1,Nat.le_trans (h w hw).2 le⟩

theorem ask_iff (d : List W) (w : W) (hw : w ∈ d)
    (q : Q) (l r : Plan Q V) (b : Nat) :
    fits m d (.ask q l r) b ↔
      q ∈ m.menu ∧ m.price q ≤ b ∧
      fits m (branch m d q true) l (b-m.price q) ∧
      fits m (branch m d q false) r (b-m.price q) := by
  constructor
  · intro h
    obtain ⟨⟨⟨ok,_⟩,_⟩,c⟩ := h w hw
    rw [cost] at c
    refine ⟨ok,by omega,?_,?_⟩
    · intro v hv
      obtain ⟨vd,e⟩ := (member m).mp hv
      have a := h v vd
      simp [good,legal,run,cost,e] at a
      exact ⟨⟨a.1.1.2,a.1.2⟩,by have := a.2; omega⟩
    · intro v hv
      obtain ⟨vd,e⟩ := (member m).mp hv
      have a := h v vd
      simp [good,legal,run,cost,e] at a
      exact ⟨⟨a.1.1.2,a.1.2⟩,by have := a.2; omega⟩
  · rintro ⟨ok,le,a,c⟩ v vd
    cases e : m.read v q with
    | true =>
      obtain ⟨⟨t,u⟩,f⟩ := a v ((member m).mpr ⟨vd,e⟩)
      simp [good,legal,run,cost,e,ok,t,u]
      omega
    | false =>
      obtain ⟨⟨t,u⟩,f⟩ := c v ((member m).mpr ⟨vd,e⟩)
      simp [good,legal,run,cost,e,ok,t,u]
      omega

def separates (d : List W) : Prop :=
  ∀ x ∈ d, ∀ y ∈ d, m.target x ≠ m.target y →
    ∃ q ∈ m.menu, m.read x q ≠ m.read y q

theorem static_bridge (d : List W) :
    separates m d ↔ ∀ x ∈ d, Nested.pins (fun y => y ∈ d)
      m.read m.target x (fun q => q ∈ m.menu) := by
  simp only [separates, Nested.separates]

theorem branch_sub {d : List W} {q : Q} {s : Bool} :
    branch m d q s ⊆ d := fun _ h => ((member m).mp h).1

theorem branch_all {d : List W} {q : Q} {s : Bool}
    (h : ∀ w ∈ d, m.read w q = s) : branch m d q s = d := by
  simp [branch,List.filter_eq_self]
  exact h

end Policy
