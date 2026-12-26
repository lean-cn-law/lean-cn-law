namespace FCA36
variable {M T : Type}
abbrev Row (M : Type) := M → Prop
def Sub {U : Type} (x y : U → Prop) := ∀ a, x a → y a
def impl (s : Row M → Prop) (x : Row M) (a : M) :=
  ∀ r, s r → Sub x r → r a
def hull (s : Row M → Prop) (r : Row M) :=
  ∀ x a, impl s x a → Sub x r → r a
def meet (k : Row M → Prop) : Row M := fun a => ∀ r, k r → r a

theorem included (s : Row M → Prop) : Sub s (hull s) :=
  fun r hr _ _ i e => i r hr e

theorem theory (s : Row M → Prop) (x : Row M) (a : M) :
    impl (hull s) x a ↔ impl s x a := by
  exact ⟨fun i r hr => i r (included s r hr),fun i r hr => hr x a i⟩

/-- All definite implications recover exactly the arbitrary intersections,
including the intersection of no rows. -/
theorem intersections (s : Row M → Prop) (r : Row M) :
    hull s r ↔ ∃ k, Sub k s ∧ r = meet k := by
  constructor
  · intro h
    refine ⟨fun u => s u ∧ Sub r u,fun _ hu => hu.1,?_⟩
    funext a
    apply propext
    constructor
    · exact fun ra u hu => hu.2 a ra
    · intro z
      exact h r a (fun u hu sub => z u ⟨hu,sub⟩) (fun _ b => b)
  · rintro ⟨k,inside,rfl⟩ x a i e u hu
    exact i u (inside u hu) (fun b xb => e b xb u hu)

theorem exact (s : Row M → Prop) :
    hull s = s ↔ ∀ k, Sub k s → s (meet k) := by
  constructor
  · intro h k p
    have g := (intersections s (meet k)).mpr ⟨k,p,rfl⟩
    exact h ▸ g
  · intro close
    funext r
    apply propext
    refine ⟨fun h => ?_,included s r⟩
    obtain ⟨k,sub,rfl⟩ := (intersections s r).mp h
    exact close k sub

theorem sameTheory (s u : Row M → Prop) :
    (∀ x a, impl s x a ↔ impl u x a) ↔ hull s = hull u := by
  constructor
  · intro h
    funext r
    simp only [hull,h]
  · intro e x a
    rw [←theory s,e,theory]

theorem lowerUpper (lo hi : Row M → Prop) (inB : Sub lo hi) (x : Row M) (a : M) :
    ((∀ s, Sub lo s → Sub s hi → impl s x a) ↔ impl hi x a) ∧
    ((∃ s, Sub lo s ∧ Sub s hi ∧ impl s x a) ↔ impl lo x a) := by
  constructor
  · exact ⟨fun h => h hi inB (fun _ b => b),fun h _ _ e r hr => h r (e r hr)⟩
  · constructor
    · rintro ⟨s,h,_,i⟩ r hr
      exact i r (h r hr)
    · exact fun i => ⟨lo,fun _ b => b,inB,i⟩

/-- A signed description includes both positive and negative attributes.
Only consistent, total descriptions are in the decoding range. -/
def sign (r : Row M) : Row (M × Bool) :=
  fun p => if p.2 then r p.1 else ¬r p.1
def image (s : Row M → Prop) : Row (M × Bool) → Prop :=
  fun z => ∃ r, s r ∧ sign r = z

theorem signSub (r u : Row M) : Sub (sign r) (sign u) ↔ r = u := by
  constructor
  · intro h
    funext a
    apply propext
    exact ⟨h (a,true),fun ua => Classical.byContradiction fun nr => h (a,false) nr ua⟩
  · rintro rfl a ha
    exact ha

theorem signedExact (s : Row M → Prop) (r : Row M) (a : M) :
    hull (image s) (sign r) ↔ s r := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have all : ∀ b : Bool, sign r (a,b) := by
      intro b
      apply h (sign r) (a,b) _ (fun _ z => z)
      rintro _ ⟨v,hv,rfl⟩ e
      exact False.elim (no ((signSub _ _).mp e ▸ hv))
    exact (show ¬r a from all false) (all true)
  · exact fun hr => included _ _ ⟨r,hr,rfl⟩

theorem signedSeparation (s u : Row M → Prop) (a : M)
    (all : ∀ x b, impl (image s) x b ↔ impl (image u) x b) : s = u := by
  funext r
  apply propext
  rw [←signedExact s r a,(sameTheory _ _).mp all,signedExact u r a]

/-- With no attributes even full signed implications cannot detect emptiness. -/
theorem noAttribute : (∀ x a, impl (image (fun _ : Row Empty => True)) x a ↔
    impl (image (fun _ : Row Empty => False)) x a) ∧
    ((fun _ : Row Empty => True) ≠ (fun _ => False)) := by
  constructor
  · rintro x ⟨a,_⟩
    cases a
  · intro e
    have k : True = False := congrFun e (fun _ => True)
    exact k ▸ trivial
end FCA36

#print axioms FCA36.included
#print axioms FCA36.theory
#print axioms FCA36.intersections
#print axioms FCA36.exact
#print axioms FCA36.sameTheory
#print axioms FCA36.lowerUpper
#print axioms FCA36.signSub
#print axioms FCA36.signedExact
#print axioms FCA36.signedSeparation
#print axioms FCA36.noAttribute
