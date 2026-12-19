import Archive40
namespace Cert40
variable {W X A Q : Type}

/-- An envelope. An experiment may permit several masks of discarded reports.
    An empty mask list is inconsistent, not a certificate. -/
structure Panel (X Q : Type) where
  domain : List X
  masks : List (List Q)
  fits : Q → X → Bool
  seed : List X

def pass (p : Panel X Q) (x : X) :=
  p.masks.any fun clean => clean.all fun q => p.fits q x
def hi (p : Panel X Q) := p.domain.filter (pass p)
def permit (p : Panel X Q) (b : Q → Prop) :=
  ∃ clean ∈ p.masks, ∀ q, ¬b q ↔ q ∈ clean
def emit (f : X → List A) (rows : List X) := rows.flatMap f
def pending [DecidableEq A] (l u : List A) := u.eraseDups.filter fun a => decide (a ∉ l)

theorem pendingSpec [DecidableEq A] (l u : List A) (a : A) :
    a ∈ pending l u ↔ a ∈ u ∧ a ∉ l := by simp [pending]

theorem passSpec (p : Panel X Q) (x : X) :
    x ∈ hi p ↔ Upper38.bound (· ∈ p.domain) (fun q t => p.fits q t = true)
      (permit p) x := by
  classical
  simp only [hi,List.mem_filter,pass,List.any_eq_true,List.all_eq_true,Upper38.bound,permit]
  constructor
  · rintro ⟨d,c,m,h⟩
    exact ⟨d,(fun q => q ∉ c),⟨c,m,fun _ => ⟨Classical.byContradiction,fun u n => n u⟩⟩,fun q v => h q (Classical.byContradiction v)⟩
  · rintro ⟨d,b,⟨c,m,k⟩,h⟩
    exact ⟨d,c,m,fun q v => h q ((k q).mpr v)⟩

/-- External obligations are explicit. A world is one coherent interpretation
    and fact assignment. No cardinality assumption on W. -/
structure Evidence (p : Panel X Q) (law : W → Prop) (code : W → X) : Prop where
  domain : ∀ w, law w → code w ∈ p.domain
  clean : ∀ w, law w → ∃ b, permit p b ∧ ∀ q, ¬b q → p.fits q (code w) = true
  anchored : ∀ x ∈ p.seed, ∃ w, law w ∧ code w = x

theorem outer {p : Panel X Q} {law : W → Prop} {code : W → X} (e : Evidence p law code) :
    Upper38.covers law code (· ∈ hi p) := by
  intro w h
  exact (passSpec ..).mpr (Upper38.sound law code (· ∈ p.domain)
    (fun q t => p.fits q t = true) (permit p) e.domain e.clean w h)

theorem nested {p : Panel X Q} {law : W → Prop} {code : W → X} (e : Evidence p law code) :
    ∀ x, x ∈ p.seed → x ∈ hi p := by
  intro x mem
  obtain ⟨w,h,rfl⟩ := e.anchored x mem
  exact outer e w h

/-- Necessary and sufficient for all choices between these two lists. -/
theorem interval [DecidableEq A] (p : Panel X Q) (f : X → List A)
    (inc : ∀ x, x ∈ p.seed → x ∈ hi p) :
    pending (emit f p.seed) (emit f (hi p)) = [] ↔
      ∀ mid : X → Prop, (∀ x, x ∈ p.seed → mid x) → (∀ x, mid x → x ∈ hi p) →
        ∀ a, (∃ x, mid x ∧ a ∈ f x) ↔ a ∈ emit f p.seed := by
  have t := Limit20.stopIff (· ∈ p.seed) (· ∈ hi p) (fun x a => a ∈ f x) inc
  constructor
  · intro done mid lo up a
    have close : ∀ a, Limit20.image (· ∈ hi p) (fun x a => a ∈ f x) a →
        Limit20.image (· ∈ p.seed) (fun x a => a ∈ f x) a := by
      intro b ub
      change ∃ x ∈ p.seed, b ∈ f x
      rw [← List.mem_flatMap]
      change b ∈ emit f p.seed
      apply Classical.byContradiction
      intro n
      have m := (pendingSpec (emit f p.seed) (emit f (hi p)) b).mpr ⟨List.mem_flatMap.mpr ub,n⟩
      rw [done] at m
      cases m
    exact (t.mp close mid lo up a).trans List.mem_flatMap.symm
  · intro all
    have close := t.mpr (fun x l u a => (all x l u a).trans List.mem_flatMap)
    cases eq : pending (emit f p.seed) (emit f (hi p)) with
    | nil => rfl
    | cons a xs =>
      have m : a ∈ pending (emit f p.seed) (emit f (hi p)) := eq.symm ▸ List.mem_cons_self
      obtain ⟨u,n⟩ := (pendingSpec ..).mp m
      exact False.elim (n (List.mem_flatMap.mpr (close a (List.mem_flatMap.mp u))))

/-- A common anchor plus two one-way bridges suffice. Soundness only needs
    to hold for witnessed lower codes. Missing data can never certify a witness. -/
theorem master [DecidableEq A] (p : Panel X Q) (law : W → Prop) (code : W → X)
    (target : W → A → Prop) (f : X → List A) (e : Evidence p law code)
    (completeOut : ∀ w a, law w → target w a → a ∈ f (code w))
    (precision : ∀ w a, law w → code w ∈ p.seed → a ∈ f (code w) → target w a)
    (done : pending (emit f p.seed) (emit f (hi p)) = []) :
    ∀ a, (∃ w, law w ∧ target w a) ↔ a ∈ emit f p.seed := by
  have all := (interval p f (nested e)).mp done
  apply Upper38.sandwich law code (· ∈ hi p) target (fun x a => a ∈ f x)
    (· ∈ emit f p.seed) _ (outer e) completeOut
  · exact fun a => (all _ (nested e) (fun _ m => m) a).mp
  · intro a m
    obtain ⟨x,h,t⟩ := List.mem_flatMap.mp m
    obtain ⟨w,b,rfl⟩ := e.anchored x h
    exact ⟨w,b,precision w a b h t⟩

theorem distinguish [DecidableEq A] (p : Panel X Q) (f : X → List A)
    (a : A) (m : a ∈ pending (emit f p.seed) (emit f (hi p))) :
    (∃ x ∈ hi p, a ∈ f x) ∧ (∀ x ∈ p.seed, a ∉ f x) := by
  obtain ⟨u,n⟩ := (pendingSpec ..).mp m
  exact ⟨List.mem_flatMap.mp u,fun x h a => n (List.mem_flatMap.mpr ⟨x,h,a⟩)⟩
end Cert40

#print axioms Cert40.pendingSpec
#print axioms Cert40.passSpec
#print axioms Cert40.outer
#print axioms Cert40.nested
#print axioms Cert40.interval
#print axioms Cert40.master
#print axioms Cert40.distinguish
