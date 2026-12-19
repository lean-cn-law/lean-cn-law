import Std

namespace PeerA63

variable {W S A : Type}

def LocalOK (s : W → S) (e : W → W → Prop) (t : W → A → Prop) : Prop :=
  ∀ x y, e x y → s x = s y → ∀ a, t x a ↔ t y a

def Enough (s : W → S) (t : W → A → Prop) : Prop :=
  ∀ x y, s x = s y → ∀ a, t x a ↔ t y a

inductive Walk (s : W → S) (e : W → W → Prop) : W → W → Prop where
  | stay (x : W) : Walk s e x x
  | edge {x y : W} : e x y → s x = s y → Walk s e x y
  | rev {x y : W} : Walk s e x y → Walk s e y x
  | join {x y z : W} : Walk s e x y → Walk s e y z → Walk s e x z

def Connected (s : W → S) (e : W → W → Prop) : Prop :=
  ∀ x y, s x = s y → Walk s e x y

theorem walkSig {s : W → S} {e : W → W → Prop} {x y : W}
    (p : Walk s e x y) : s x = s y := by
  induction p with
  | stay _ => rfl
  | edge _ hs => exact hs
  | rev _ ih => exact ih.symm
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem along {s : W → S} {e : W → W → Prop} {t : W → A → Prop}
    (h : LocalOK s e t) {x y : W} (p : Walk s e x y) (a : A) :
    t x a ↔ t y a := by
  induction p with
  | stay _ => exact Iff.rfl
  | edge he hs => exact h _ _ he hs a
  | rev _ ih => exact ih.symm
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem exactCriterion (s : W → S) (e : W → W → Prop) (a₀ : A) :
    (∀ t : W → A → Prop, LocalOK s e t → Enough s t) ↔
      Connected s e := by
  constructor
  · intro h x y hs
    let t : W → A → Prop := fun z _ => Walk s e x z
    have hl : LocalOK s e t := by
      intro u v huv heq a
      have p : Walk s e u v := Walk.edge huv heq
      exact ⟨fun q => Walk.join q p, fun q => Walk.join q (Walk.rev p)⟩
    exact (h t hl x y hs a₀).mp (Walk.stay x)
  · intro hc t hl x y hs a
    exact along hl (hc x y hs) a

def oneBit (p q : Bool × Bool) : Prop :=
  (p.1 ≠ q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 ≠ q.2)

def diagEdge (x y : Bool) : Prop := oneBit (x, x) (y, y)
def flat (_ : Bool) : Unit := ()
def tag (x a : Bool) : Prop := a = x

theorem twoWorlds :
    LocalOK flat diagEdge tag ∧ ¬ Enough flat tag ∧
      ¬ Connected flat diagEdge := by
  have hl : LocalOK flat diagEdge tag := by
    intro x y he
    unfold diagEdge oneBit at he
    rcases he with ⟨hne, heq⟩ | ⟨heq, hne⟩
    · exact False.elim (hne heq)
    · exact False.elim (hne heq)
  have hn : ¬ Enough flat tag := by
    intro h
    have bad : false = true := (h false true rfl false).mp rfl
    cases bad
  exact ⟨hl, hn, fun hc =>
    hn ((exactCriterion flat diagEdge false).mpr hc tag hl)⟩

theorem minimal [Subsingleton W] (s : W → S) (e : W → W → Prop) :
    Connected s e := by
  intro x y _
  have h : x = y := Subsingleton.elim x y
  subst y
  exact Walk.stay x

end PeerA63
