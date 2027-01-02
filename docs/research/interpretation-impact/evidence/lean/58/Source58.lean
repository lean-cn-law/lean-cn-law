import Question58
import Segment58
namespace Source58
open Tree58 Forest58 Question58 Local58 Windows58 Segment58
variable {W A K N F U : Type}

-- Every complete admitted reading can be queried on any of its leaves.
def Safe (ps : (F → Prop) → Prop) (field : W → F → Cell A) (key : W → K) :=
  ∀ r, ps r → ∀ p : Q F, (∀ a ∈ support p, r a) → ∀ e : Env A,
    Class57.Stable key (fun w => ask field p w e)

theorem sufficientIff (ps : (F → Prop) → Prop) (field : W → F → Cell A) (key : W → K) :
    (∀ a, (∃ r, ps r ∧ r a) → Class57.Stable key (fun w => field w a)) ↔ Safe ps field key := by
  constructor
  · intro h r hr
    exact (allPrograms field r key).mp (fun a m => h a ⟨r,hr,m⟩)
  · rintro h a ⟨r,hr,m⟩
    exact (allPrograms field r key).mpr (h r hr) a m

-- Requiring a reading prevents the empty-grammar success.
def cert (sites : List F) (existsReading : Prop) (field : W → F → Cell A) (key : W → K) :=
  existsReading ∧ ∀ a ∈ sites, Class57.Stable key (fun w => field w a)

theorem grammarIff [DecidableEq N] (g : Grammar N F) (s : N) (field : W → F → Cell A)
    (key : W → K) :
    cert (may g s) (s ∈ productive g) field key ↔
      (∃ r, Profile g s r) ∧ Safe (Profile g s) field key := by
  have feas : s ∈ productive g ↔ ∃ r, Profile g s r := by
    rw [exactProductive]
    exact ⟨remember,fun ⟨_,p⟩ => forget p⟩
  rw [cert,feas,← sufficientIff]
  simp only [mayIff,Possible]

theorem textIff [DecidableEq U] (t : List U) (d : List (List U))
    (field : W → Window U → Cell A) (key : W → K) :
    cert (may (lex t d) 0) (0 ∈ productive (lex t d)) field key ↔
      (∃ r, Seg d 0 t r) ∧ Safe (Seg d 0 t) field key := by
  rw [cert,parseIff,← sufficientIff]
  simp only [extraction]

-- Uniform minimality of the set of sites when their meaning is not known.
-- A *single* reading containing the missing site witnesses failure.
theorem minimal [DecidableEq F] (ps : (F → Prop) → Prop) (used : List F) :
    (∀ w, (∃ r, ps r ∧ r w) → w ∈ used) ↔
    ∀ field : Bool → F → Cell Unit,
      (∀ a ∈ used, Class57.Stable (fun _ : Bool => ()) (fun w => field w a)) →
      Safe ps field (fun _ => ()) := by
  constructor
  · intro h field st
    exact (sufficientIff ps field _).mp (fun a m => st _ (h a m))
  · intro h w m
    by_cases hw : w ∈ used
    · exact hw
    · let f := fun (x : Bool) a => Cell.known (A:=Unit) (if a=w then x else false)
      have good : ∀ a ∈ used, Class57.Stable (fun _ : Bool => ()) (fun x => f x a) := by
        intro a ha x y _
        have diff : a ≠ w := fun e => hw (e ▸ ha)
        simp [f,diff]
      have bad := (sufficientIff ps f _).mpr (h f good) w m false true rfl
      simp [f] at bad

theorem minimalFromText [DecidableEq U] (t : List U) (d : List (List U))
    (used : List (Window U)) :
    (∀ w ∈ may (lex t d) 0, w ∈ used) ↔
    ∀ field : Bool → Window U → Cell Unit,
      (∀ a ∈ used, Class57.Stable (fun _ : Bool => ()) (fun w => field w a)) →
      Safe (Seg d 0 t) field (fun _ => ()) := by
  rw [← minimal]
  simp only [extraction]

-- The law-side and the model-side may have different representations.
theorem transport {ps : (F → Prop) → Prop} {field : W → F → Cell A} {key : W → K}
    (h : Safe ps field key) {r : F → Prop} (mr : ps r) {q : Q F}
    (mq : ∀ a ∈ support q, r a) (e : Env A) (rs : List W) (rep : Class57.Reps key rs)
    (model : W → Bool) (stable : Class57.Stable key model) :
    (∀ x ∈ rs, ask field q x e = model x) ↔ (fun x => ask field q x e) = model :=
  Class57.liftCheck key rs rep _ _ (h _ mr _ mq e) stable

-- A single *external* reading has one supporting parse and one environment
-- across all facts and all probes. Observations must separate whole answers.
theorem release {I V H : Type} {ps : (F → Prop) → Prop} {field : W → F → Cell A}
    {key : W → K} (h : Safe ps field key) (law : I → W → V)
    (probe : V → H → Bool) (reflect : ∀ a b, (∀ t, probe a t = probe b t) → a = b)
    (cover : ∀ i, ∃ r e, ∃ p : H → Q F, ps r ∧ (∀ t a, a ∈ support (p t) → r a) ∧
       ∀ x t, probe (law i x) t = ask field (p t) x e) :
    ∀ i, Class57.Stable key (law i) := by
  intro i x y eq
  obtain ⟨r,e,p,hr,hp,repr⟩ := cover i
  exact reflect _ _ fun t =>
    (repr x t).trans ((h r hr _ (hp t) e x y eq).trans (repr y t).symm)
end Source58
#print axioms Source58.sufficientIff
#print axioms Source58.grammarIff
#print axioms Source58.textIff
#print axioms Source58.minimal
#print axioms Source58.minimalFromText
#print axioms Source58.transport
#print axioms Source58.release
