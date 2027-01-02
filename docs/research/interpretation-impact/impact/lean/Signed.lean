import Std

/- Edges certify equality (false) or inequality (true) of ONE Boolean
   output in a fixed alignment. A cycle of odd parity rejects the book.
   No assumption that the vertices are finite, connected, or legal cases. -/
namespace Signed
variable {X : Type}
abbrev Book (X : Type) := X → X → Bool → Prop
def bit (a b : Bool) : Bool := a != b
def Fits (e : Book X) (v : X → Bool) : Prop :=
  ∀ x y b, e x y b → bit (v x) (v y) = b
def Live (e : Book X) : Prop := ∃ v, Fits e v

inductive Walk (e : Book X) : X → X → Bool → Prop where
  | stay (x) : Walk e x x false
  | step {x y b} : e x y b → Walk e x y b
  | back {x y b} : Walk e x y b → Walk e y x b
  | join {x y z a b} : Walk e x y a → Walk e y z b → Walk e x z (bit a b)

variable {e : Book X} {v : X → Bool} {x y z : X} {b : Bool}

theorem bit_self (p : Bool) : bit p p = false := by cases p <;> rfl
theorem bit_swap (p q : Bool) : bit p q = bit q p := by cases p <;> cases q <;> rfl
theorem bit_zero (p q : Bool) : bit p q = false ↔ p = q := by
  cases p <;> cases q <;> decide
theorem bit_one (p q : Bool) : bit p q = true ↔ p ≠ q := by
  cases p <;> cases q <;> decide
theorem bit_comp (p q r : Bool) : bit p r = bit (bit p q) (bit q r) := by
  cases p <;> cases q <;> cases r <;> rfl

theorem sound (h : Fits e v) (p : Walk e x y b) : bit (v x) (v y) = b := by
  induction p with
  | stay => exact bit_self _
  | step q => exact h _ _ _ q
  | back _ ih => exact (bit_swap _ _).trans ih
  | @join x y z _ _ _ _ hl hr => rw [bit_comp (v x) (v y) (v z),hl,hr]

def Related (e : Book X) (x y : X) := ∃ b, Walk e x y b

theorem along (p : e y z b) : Related e x y ↔ Related e x z := by
  constructor
  · rintro ⟨_,p₁⟩
    exact ⟨_,.join p₁ (.step p)⟩
  · rintro ⟨_,p₁⟩
    exact ⟨_,.join p₁ (.back (.step p))⟩

noncomputable def toggle (e : Book X) (v : X → Bool) (x t : X) : Bool := by
  classical
  exact if Related e x t then !(v t) else v t

theorem toggle_ok (h : Fits e v) (x : X) : Fits e (toggle e v x) := by
  classical
  intro y z c p
  have t := h y z c p
  unfold toggle
  by_cases a : Related e x y
  · rw [ite_eq_left a,ite_eq_left ((along p).mp a)]
    rw [← t]
    cases v y <;> cases v z <;> rfl
  · rw [ite_eq_right a,ite_eq_right (mt (along p).mpr a)]
    exact t

theorem ambiguous (l : Live e) (h : ¬ Related e x y) :
    ∃ f g, Fits e f ∧ Fits e g ∧ bit (f x) (f y) ≠ bit (g x) (g y) := by
  classical
  obtain ⟨f,hf⟩ := l
  refine ⟨f,toggle e f x,hf,toggle_ok hf x,?_⟩
  have xx : Related e x x := ⟨_,.stay x⟩
  unfold toggle
  rw [ite_eq_left xx,ite_eq_right h]
  cases f x <;> cases f y <;> decide

theorem entails_iff (l : Live e) :
    Walk e x y b ↔ ∀ f, Fits e f → bit (f x) (f y) = b := by
  constructor
  · intro p _ hf
    exact sound hf p
  · intro all
    by_cases h : Related e x y
    · obtain ⟨c,p⟩ := h
      obtain ⟨f,hf⟩ := l
      have cb : c = b := (sound hf p).symm.trans (all f hf)
      exact cb ▸ p
    · obtain ⟨f,g,hf,hg,ne⟩ := ambiguous l h
      exact False.elim (ne ((all f hf).trans (all g hg).symm))

theorem unique (l : Live e) (p : Walk e x y b) {c : Bool} (q : Walk e x y c) :
    b = c := by
  obtain ⟨f,hf⟩ := l
  exact (sound hf p).symm.trans (sound hf q)

theorem oddReject (p : Walk e x x true) : ¬ Live e := by
  rintro ⟨f,h⟩
  exact (bit_one _ _).mp (sound h p) rfl

-- Conversely an independently chosen representative in every component
-- lets us orient the labels. The section is constructed by classical choice.
noncomputable def root (e : Book X) (x : X) : X := by
  classical
  exact Classical.choose (show ∃ r, Related e x r from ⟨x,_,.stay x⟩)

theorem root_related (e : Book X) (x : X) : Related e x (root e x) :=
  Classical.choose_spec (show ∃ r, Related e x r from ⟨x,_,.stay x⟩)

theorem choose_same (p q : X → Prop) (h : p = q) (a : ∃ w, p w) (b : ∃ w, q w) :
    Classical.choose a = Classical.choose b := by
  subst q
  rfl

theorem common_root (p : e y z b) : root e y = root e z := by
  have same : Related e y = Related e z := by
    funext w
    apply propext
    constructor
    · rintro ⟨_,q⟩
      exact ⟨_,.join (.back (.step p)) q⟩
    · rintro ⟨_,q⟩
      exact ⟨_,.join (.step p) q⟩
  exact choose_same _ _ same _ _

theorem consistent (e : Book X) : Live e ↔ ∀ w, ¬ Walk e w w true := by
  constructor
  · exact fun h _ p => oddReject p h
  · intro no
    let label := fun w => Classical.choose (root_related e w)
    have path (w : X) : Walk e w (root e w) (label w) :=
      Classical.choose_spec (root_related e w)
    refine ⟨label,?_⟩
    intro u v c p
    have q := path v
    rw [← common_root p] at q
    have k := Walk.join (Walk.back (path u)) (Walk.join (.step p) q)
    apply Classical.byContradiction
    intro n
    have odd : bit (label u) (bit c (label v)) = true := by
      revert n
      cases label u <;> cases c <;> cases label v <;> decide
    rw [odd] at k
    exact no _ k

end Signed
