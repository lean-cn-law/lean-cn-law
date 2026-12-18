-- Append to FiniteGrounded.lean (04) and Complete.lean (05).
namespace Robust
open Ground Complete
variable {F I : Type} {n : Nat}
structure Problem (F I : Type) (n : Nat) where
  facts : List F
  readings : F → List I
  net : F → I → Graph n
  win : F → I → Marks n → Bool

inductive Q where | every | some
  deriving Repr, DecidableEq
def scan {A : Type} (q : Q) (xs : List A) (p : A → Bool) : Bool :=
  match q with
  | .every => xs.all p
  | .some => xs.any p

def quant {A : Type} (q : Q) (domain : A → Prop) (p : A → Prop) : Prop :=
  match q with
  | .every => ∀ x, domain x → p x
  | .some => ∃ x, domain x ∧ p x

theorem scanExact {A : Type} (q : Q) (xs : List A) (p : A → Bool)
    (domain test : A → Prop) (d : ∀ a, a ∈ xs ↔ domain a)
    (t : ∀ a, p a = true ↔ test a) :
    scan q xs p = true ↔ quant q domain test := by
  cases q <;> simp only [scan,quant,List.all_eq_true,List.any_eq_true,d,t]

def valid (d : Problem F I n) : Prop :=
  d.facts ≠ [] ∧ ∀ f ∈ d.facts, d.readings f ≠ []
def ready (d : Problem F I n) : Bool :=
  !d.facts.isEmpty && d.facts.all fun f => !(d.readings f).isEmpty

theorem readyExact (d : Problem F I n) : ready d = true ↔ valid d := by
  simp [ready,valid,List.all_eq_true]

def check (d : Problem F I n) (a b c : Q) : Option Bool :=
  if ready d then some (scan a d.facts fun f =>
    scan b (d.readings f) fun i => scan c (Cached.family (d.net f i)) (d.win f i))
  else none

def holds (d : Problem F I n) (a b c : Q) : Prop :=
  quant a (· ∈ d.facts) fun f =>
    quant b (· ∈ d.readings f) fun i =>
      quant c (fun s => extension (d.net f i) (den s)) fun s => d.win f i s = true

theorem checkExact (d : Problem F I n) (a b c : Q) :
    check d a b c = some true ↔ valid d ∧ holds d a b c := by
  unfold check holds
  by_cases h : ready d = true
  · rw [ite_eq_left h]
    simp only [Option.some.injEq, (readyExact d).mp h, true_and]
    apply scanExact _ _ _ _ _ (fun _ => Iff.rfl)
    intro f
    apply scanExact _ _ _ _ _ (fun _ => Iff.rfl)
    intro i
    apply scanExact _ _ _ _ _ _ (fun _ => Iff.rfl)
    intro s
    rw [Cached.familyExact,enumerateIff]
  · have no : ¬valid d := fun yes => h ((readyExact d).mpr yes)
    simp [h,no]

theorem checkMissing (d : Problem F I n) (a b c : Q) :
    check d a b c = none ↔ ¬ valid d := by
  simp [check,←readyExact]

theorem checkFalse (d : Problem F I n) (a b c : Q) :
    check d a b c = some false ↔ valid d ∧ ¬ holds d a b c := by
  have yes := checkExact d a b c
  have missing := checkMissing d a b c
  cases h : check d a b c with
  | none => simp [(missing.mp h)]
  | some v =>
    have ok : valid d := Classical.byContradiction fun no => by
      have eq := missing.mpr no
      rw [h] at eq
      contradiction
    rw [h] at yes
    simp [ok] at yes
    simp [ok,←yes]

def reach (d : Problem F I n) (f : F) (i : I) (s : Marks n) : Prop :=
  f ∈ d.facts ∧ i ∈ d.readings f ∧ extension (d.net f i) (den s)
def possibleResult (d : Problem F I n) (v : Bool) : Prop :=
  ∃ f i s, reach d f i s ∧ d.win f i s = v

theorem completeWitness (d : Problem F I n) (h : valid d) (f : F) (hf : f ∈ d.facts) :
    ∃ i s, reach d f i s := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (h.2 f hf)
  exact ⟨i,solve (d.net f i),hf,hi,groundExt _⟩

theorem nonempty (d : Problem F I n) (h : valid d) : ∃ v, possibleResult d v := by
  obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ h.1
  obtain ⟨i,s,w⟩ := completeWitness d h f hf
  exact ⟨_,f,i,s,w,rfl⟩

theorem someYes (d : Problem F I n) :
    check d .some .some .some = some true ↔ valid d ∧ possibleResult d true := by
  simp only [checkExact,holds,quant,possibleResult,reach]
  constructor
  · rintro ⟨v,f,hf,i,hi,s,e,w⟩
    exact ⟨v,f,i,s,⟨hf,hi,e⟩,w⟩
  · rintro ⟨v,f,i,s,⟨hf,hi,e⟩,w⟩
    exact ⟨v,f,hf,i,hi,s,e,w⟩

theorem everyYes (d : Problem F I n) :
    check d .every .every .every = some true ↔ valid d ∧ ¬ possibleResult d false := by
  rw [checkExact]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,?_⟩
    rintro ⟨f,i,s,⟨hf,hi,e⟩,no⟩
    exact Bool.false_ne_true (no.symm.trans (h f hf i hi s e))
  · rintro ⟨ok,h⟩
    refine ⟨ok,?_⟩
    intro f hf i hi s e
    cases hw : d.win f i s with
    | true => rfl
    | false => exact False.elim (h ⟨f,i,s,⟨hf,hi,e⟩,hw⟩)

def robust (d : Problem F I n) (v : Bool) : Prop :=
  valid d ∧ ∀ f i s, reach d f i s → d.win f i s = v

theorem robustIff (d : Problem F I n) (v : Bool) :
    robust d v ↔ valid d ∧ ¬ possibleResult d (!v) := by
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,?_⟩
    rintro ⟨f,i,s,w,bad⟩
    have e := (h f i s w).symm.trans bad
    cases v <;> contradiction
  · rintro ⟨ok,no⟩
    refine ⟨ok,?_⟩
    intro f i s w
    have ne : d.win f i s ≠ !v := fun h => no ⟨f,i,s,w,h⟩
    cases v <;> cases h : d.win f i s <;> simp_all

theorem robustUnique (d : Problem F I n) {a b : Bool} (ha : robust d a) (hb : robust d b) :
    a = b := by
  obtain ⟨_,f,i,s,w,_⟩ := nonempty d ha.1
  exact (ha.2 f i s w).symm.trans (hb.2 f i s w)

-- Restriction is only valid if each remaining fact retains an admitted reading.
theorem narrow (d : Problem F I n) (v : Bool) (stable : robust d v)
    (fs : List F) (is : F → List I) (subF : fs ⊆ d.facts)
    (subI : ∀ f ∈ fs, is f ⊆ d.readings f)
    (ok : valid {d with facts := fs, readings := is}) :
    robust {d with facts := fs, readings := is} v := by
  refine ⟨ok,?_⟩
  rintro f i s ⟨hf,hi,h⟩
  exact stable.2 f i s ⟨subF hf,subI f hf hi,h⟩

-- A common reading must be available at every completion.
def uniform (d : Problem F I n) : Prop :=
  valid d ∧ ∃ i, ∀ f ∈ d.facts, i ∈ d.readings f ∧
    ∀ s, extension (d.net f i) (den s) → d.win f i s = true
theorem uniformImpliesLocal (d : Problem F I n) (h : uniform d) :
    check d .every .some .every = some true := by
  obtain ⟨ok,i,w⟩ := h
  exact (checkExact _ _ _ _).mpr ⟨ok,fun f hf => ⟨i,w f hf⟩⟩

def flip : Problem Bool Bool 0 :=
  ⟨[false,true],fun _ => [false,true],fun _ _ => chain 0,fun f i _ => f == i⟩
theorem cannotSwap :
    check flip .every .some .every = some true ∧ ¬uniform flip := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,i,h⟩
  have a := (h false (by decide)).2 (solve _) (groundExt _)
  have b := (h true (by decide)).2 (solve _) (groundExt _)
  cases i <;> first | contradiction | simp [flip] at a b

def disputed : Problem Unit Unit 2 :=
  ⟨[()],fun _ => [()],fun _ _ => duel,fun _ _ s => has s 0⟩
theorem extensionGap :
    check disputed .every .every .some = some true ∧
    check disputed .every .every .every = some false := by decide
theorem failClosed :
    check {flip with facts := []} .every .every .every = none ∧
    check {flip with readings := fun f => if f then [] else [false]}
      .some .some .some = none := by decide
end Robust

namespace Evidence
variable {X J Y B : Type}

def knows (answer : X → Y) (ask : J → X → B) (qs : List J) : Prop :=
  ∀ x y, (∀ j ∈ qs, ask j x = ask j y) → answer x = answer y

def hits (answer : X → Y) (ask : J → X → B) (qs : List J) : Prop :=
  ∀ x y, answer x ≠ answer y → ∃ j ∈ qs, ask j x ≠ ask j y

theorem pairCover (answer : X → Y) (ask : J → X → B) (qs : List J) :
    knows answer ask qs ↔ hits answer ask qs := by
  constructor
  · intro h x y ne
    apply Classical.byContradiction
    intro missing
    exact ne (h x y (fun j mem =>
      Classical.byContradiction fun diff => missing ⟨j,mem,diff⟩))
  · intro h x y eq
    apply Classical.byContradiction
    intro ne
    obtain ⟨j,mem,diff⟩ := h x y ne
    exact diff (eq j mem)

theorem hiddenSplit (answer : X → Y) (ask : J → X → B)
    (x y : X) (same : ∀ j, ask j x = ask j y) (diff : answer x ≠ answer y) :
    ∀ qs, ¬ knows answer ask qs :=
  fun _ h => diff (h x y (fun j _ => same j))

-- Observational equivalence under all finite future updates.
-- For partial actions the state may explicitly include a rejection tag.
def future (out : X → Y) (next : X → J → X) (x y : X) : Prop :=
  ∀ events : List J, out (events.foldl next x) = out (events.foldl next y)

theorem futureCons (out : X → Y) (next : X → J → X) (x y : X) :
    future out next x y ↔
      out x = out y ∧ ∀ j, future out next (next x j) (next y j) := by
  constructor
  · exact fun h => ⟨h [],fun j js => h (j::js)⟩
  · rintro ⟨cur,step⟩ (_|⟨j,js⟩)
    · exact cur
    · exact step j js

theorem safeSummary (out : X → Y) (next : X → J → X) (key : X → B)
    (observe : ∀ x y, key x = key y → out x = out y)
    (step : ∀ x y, key x = key y → ∀ j, key (next x j) = key (next y j))
    (x y : X) (h : key x = key y) : future out next x y := by
  intro js
  induction js generalizing x y with
  | nil => exact observe x y h
  | cons j js ih => exact ih _ _ (step x y h j)
end Evidence

#print axioms Robust.scanExact
#print axioms Robust.readyExact
#print axioms Robust.checkExact
#print axioms Robust.checkMissing
#print axioms Robust.checkFalse
#print axioms Robust.completeWitness
#print axioms Robust.nonempty
#print axioms Robust.someYes
#print axioms Robust.everyYes
#print axioms Robust.robustIff
#print axioms Robust.robustUnique
#print axioms Robust.narrow
#print axioms Robust.uniformImpliesLocal
#print axioms Robust.cannotSwap
#print axioms Robust.extensionGap
#print axioms Robust.failClosed
#print axioms Evidence.pairCover
#print axioms Evidence.hiddenSplit
#print axioms Evidence.futureCons
#print axioms Evidence.safeSummary
