-- Append to the pinned fourth-round FiniteGrounded.lean (Lean 4.36.0).
namespace Complete
open Ground
variable {n : Nat}
abbrev Bits (n : Nat) := Fin n → Bool
abbrev Lock (n : Nat) := Fin n → Option Bool

-- A complete extension is a conflict-free fixed point, not just a fixed point.
def den (s : Marks n) : Fin n → Prop := fun x => has s x = true
def consistent (g : Graph n) (P : Fin n → Prop) : Prop :=
  ∀ a x, P a → P x → hit g a x = true → False
def extension (g : Graph n) (P : Fin n → Prop) : Prop :=
  consistent g P ∧ fixedPoint g P
def admissible (g : Graph n) (P : Fin n → Prop) : Prop :=
  consistent g P ∧ ∀ x, P x → characteristic g P x

def verify (g : Graph n) (s : Marks n) : Bool :=
  let out := attacked g s
  (decide (defended g out = s)) &&
  (List.finRange n).all (fun x => !(has s x && has out x))

theorem fixedIff (g : Graph n) (s : Marks n) :
    step g s = s ↔ fixedPoint g (den s) := by
  constructor
  · intro h x
    have eq := stepSpec g s x
    rw [h] at eq
    exact eq
  · intro h
    apply Vector.ext
    intro i hi
    let x : Fin n := ⟨i,hi⟩
    exact Bool.eq_iff_iff.mpr ((stepSpec g s x).trans (h x).symm)

theorem verifyIff (g : Graph n) (s : Marks n) :
    verify g s = true ↔ extension g (den s) := by
  simp only [verify,Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨eq,h⟩
    refine ⟨?_,(fixedIff g s).mp eq⟩
    intro a x ha hx e
    have out := (hitSpec g s x).mpr ⟨a,ha,e⟩
    have bad := h x (List.mem_finRange x)
    unfold den at hx
    simp [hx,out] at bad
  · rintro ⟨cf,fp⟩
    refine ⟨(fixedIff g s).mpr fp,?_⟩
    intro x _
    cases hx : has s x with
    | false => rfl
    | true =>
      cases ho : has (attacked g s) x with
      | false => rfl
      | true =>
        obtain ⟨a,ha,e⟩ := (hitSpec g s x).mp ho
        exact False.elim (cf a x ha hx e)

theorem groundExt (g : Graph n) : extension g (accepted g) :=
  ⟨conflictFree g,semanticFixed g⟩

theorem alwaysIff (g : Graph n) (x : Fin n) :
    (∀ P, extension g P → P x) ↔ accepted g x :=
  ⟨fun h => h _ (groundExt g),fun hx P p => (correct g).2 P p.2 x hx⟩

-- Fix all grounded IN and OUT positions and all inactive positions.
def pin (g : Graph n) : Lock n :=
  let s := solve g
  let out := attacked g s
  fun x => if has s x then some true
    else if !g.live x || has out x then some false else none

def fits (p : Lock n) (v : Bits n) : Prop := ∀ i b, p i = some b → v i = b
theorem pinned (g : Graph n) (s : Marks n) (h : extension g (den s)) :
    fits (pin g) (has s) := by
  intro i b eq
  have lower := (correct g).2 _ h.2
  by_cases a : has (solve g) i = true
  · simp [pin,a] at eq
    subst b
    exact lower i a
  · by_cases inside : has s i = true
    · have live := ((h.2 i).mp inside).1
      have no : ¬has (attacked g (solve g)) i = true := by
        intro out
        obtain ⟨z,hz,zi⟩ := (hitSpec g (solve g) i).mp out
        exact h.1 z i (lower z hz) inside zi
      simp [pin,a,live,no] at eq
    · simp [pin,a] at eq
      rw [eq.2]
      simpa using inside

theorem openIff (g : Graph n) (x : Fin n) :
    pin g x = none ↔ label g x = .unresolved := by
  rw [(labelsCorrect g x).2.2.2]
  unfold accepted pin
  rw [←hitSpec g (solve g) x]
  cases g.live x <;> cases has (solve g) x <;>
    cases has (attacked g (solve g)) x <;> simp

def addBit (b : Bool) (v : Bits n) : Bits (n+1) :=
  fun i => if h : i.val = 0 then b else v ⟨i.val-1, by omega⟩
def tail {α : Type} (p : Fin (n+1) → α) := fun i : Fin n => p i.succ

def cube : (n : Nat) → Lock n → List (Bits n)
  | 0, _ => [fun _ => false]
  | k+1, p =>
    let ts := cube k (tail p)
    match p 0 with
    | some b => ts.map (addBit b)
    | none => ts.map (addBit false) ++ ts.map (addBit true)

def freedoms : (n : Nat) → Lock n → Nat
  | 0, _ => 0
  | k+1, p => match p 0 with
    | some _ => freedoms k (tail p)
    | none => freedoms k (tail p) + 1

theorem cubeSize (p : Lock n) : (cube n p).length = 2 ^ freedoms n p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases h : p 0 <;> simp [cube,freedoms,h,ih,Nat.pow_succ,Nat.mul_two]

theorem prependIff (xs : List (Bits n)) (b : Bool) (v : Bits (n+1)) :
    v ∈ xs.map (addBit b) ↔ v 0 = b ∧ tail v ∈ xs := by
  rw [List.mem_map]
  constructor
  · rintro ⟨u,mem,rfl⟩
    exact ⟨rfl,mem⟩
  · rintro ⟨h,mem⟩
    refine ⟨tail v,mem,?_⟩
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact h.symm

theorem cubeIff (p : Lock n) (v : Bits n) : v ∈ cube n p ↔ fits p v := by
  induction n with
  | zero =>
    have eq : v = fun _ => false := funext (fun x => Fin.elim0 x)
    exact ⟨fun _ i => Fin.elim0 i,fun _ => by simp [cube,eq]⟩
  | succ k ih =>
    have splitFit : fits p v ↔ (∀ b, p 0 = some b → v 0 = b) ∧ fits (tail p) (tail v) := by
      exact ⟨fun h => ⟨h 0,fun i => h i.succ⟩,
        fun h i => Fin.cases h.1 (fun j => h.2 j) i⟩
    rw [splitFit]
    cases e : p 0 with
    | some b => simp [cube,e,prependIff,ih]
    | none => cases a : v 0 <;> simp [cube,e,prependIff,ih,a]

theorem uniqueMap {A B : Type} (f : A → B) (inj : ∀ a b, f a = f b → a = b)
    (xs : List A) (nd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih rest⟩
    intro h
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
    exact fresh (inj b a eq ▸ hb)

theorem cubeUnique (p : Lock n) : (cube n p).Nodup := by
  induction n with
  | zero => simp [cube]
  | succ k ih =>
    have each (b : Bool) := uniqueMap (addBit b)
      (fun a c e => funext (fun i => congrFun e i.succ)) _ (ih (tail p))
    cases e : p 0 with
    | some b => simpa only [cube,e] using each b
    | none =>
      simp only [cube,e,List.nodup_append]
      refine ⟨each false,each true,?_⟩
      intro a ha b hb eq
      subst b
      have l := (prependIff _ _ _).mp ha
      have r := (prependIff _ _ _).mp hb
      exact Bool.false_ne_true (l.1.symm.trans r.1)

def enumerate (g : Graph n) : List (Marks n) :=
  ((cube n (pin g)).map (fun v => Vector.ofFn v)).filter (verify g)

theorem enumerateIff (g : Graph n) (s : Marks n) :
    s ∈ enumerate g ↔ extension g (den s) := by
  rw [enumerate,List.mem_filter,verifyIff]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  refine List.mem_map.mpr ⟨has s,(cubeIff _ _).mpr (pinned g s h),?_⟩
  apply Vector.ext
  intro i hi
  simp [has]

theorem noDuplicates (g : Graph n) : (enumerate g).Nodup := by
  have inj : ∀ v w : Bits n, Vector.ofFn v = Vector.ofFn w → v = w := by
    intro v w eq
    funext i
    have e := congrArg (fun s : Marks n => has s i) eq
    simpa [has] using e
  have h := uniqueMap (fun v : Bits n => Vector.ofFn v) inj _ (cubeUnique (pin g))
  unfold enumerate
  exact List.Pairwise.filter _ h

-- Every mathematical extension, including those presented by predicates,
-- has an enumerated vector representative.
theorem represent (P : Fin n → Prop) : ∃ s : Marks n, den s = P := by
  classical
  refine ⟨Vector.ofFn (fun x => decide (P x)),?_⟩
  funext x
  simp [den,has]

theorem covers (g : Graph n) (P : Fin n → Prop) :
    extension g P ↔ ∃ s ∈ enumerate g, den s = P := by
  constructor
  · intro h
    obtain ⟨s,rfl⟩ := represent P
    exact ⟨s,(enumerateIff g s).mpr h,rfl⟩
  · rintro ⟨s,h,rfl⟩
    exact (enumerateIff g s).mp h

theorem hasGround (g : Graph n) : solve g ∈ enumerate g :=
  (enumerateIff _ _).mpr (groundExt g)

def possible (g : Graph n) (x : Fin n) : Prop := ∃ P, extension g P ∧ P x

-- Search can return an explicit accepting extension.
def witness (g : Graph n) (x : Fin n) := (enumerate g).find? fun s => has s x

theorem witnessSound (g : Graph n) (x : Fin n) (s : Marks n)
    (h : witness g x = some s) : extension g (den s) ∧ den s x :=
  ⟨(enumerateIff g s).mp (List.mem_of_find?_eq_some h), List.find?_some (p := fun v => has v x) (a := s) h⟩

theorem witnessNone (g : Graph n) (x : Fin n) :
    witness g x = none ↔ ¬ possible g x := by
  rw [witness,List.find?_eq_none]
  constructor
  · rintro h ⟨P,p,hx⟩
    obtain ⟨s,mem,rfl⟩ := (covers g P).mp p
    exact h s mem hx
  · intro h s mem hx
    exact h ⟨_,(enumerateIff g s).mp mem,hx⟩

def can (g : Graph n) (x : Fin n) := (witness g x).isSome
theorem canIff (g : Graph n) (x : Fin n) : can g x = true ↔ possible g x := by
  unfold can
  cases h : witness g x with
  | none => simp [(witnessNone g x).mp h]
  | some s =>
    have w := witnessSound g x s h
    exact ⟨fun _ => ⟨_,w.1,w.2⟩,fun _ => rfl⟩

inductive Verdict where | inactive | always | sometimes | never
  deriving DecidableEq, Repr
def classify (g : Graph n) (x : Fin n) : Verdict :=
  if !g.live x then .inactive else if has (solve g) x then .always
  else if can g x then .sometimes else .never

theorem classification (g : Graph n) (x : Fin n) :
    (classify g x = .inactive ↔ g.live x = false) ∧
    (classify g x = .always ↔ ∀ P, extension g P → P x) ∧
    (classify g x = .sometimes ↔
      (∃ P, extension g P ∧ P x) ∧ (∃ Q, extension g Q ∧ ¬ Q x)) ∧
    (classify g x = .never ↔ g.live x = true ∧ ¬ possible g x) := by
  have act (p : possible g x) : g.live x = true := by
    obtain ⟨P,h,hx⟩ := p
    exact ((h.2 x).mp hx).1
  have po (a : accepted g x) : possible g x := ⟨_,groundExt g,a⟩
  have neg : (∃ Q, extension g Q ∧ ¬ Q x) ↔ ¬ accepted g x := by
    constructor
    · rintro ⟨Q,h,hn⟩ a
      exact hn ((alwaysIff g x).mpr a Q h)
    · exact fun a => ⟨_,groundExt g,a⟩
  rw [alwaysIff,neg]
  change _ ∧ _ ∧ (_ ↔ possible g x ∧ _) ∧ _
  unfold classify
  by_cases a : accepted g x
  · have p := po a
    simp [act p,a,p,show has (solve g) x = true from a]
  · have z : has (solve g) x ≠ true := a
    by_cases p : possible g x
    · simp [act p,a,p,z,(canIff _ _).mpr p]
    · have h : can g x ≠ true := fun c => p ((canIff _ _).mp c)
      cases g.live x <;> simp [h,p,z,a]

-- Grow any conflict-free self-defending seed to a complete extension.
theorem extendSeed (g : Graph n) (k : Nat) (s : Marks n)
    (bound : n ≤ size s + k) (cf : free g s) (up : sub s (step g s)) :
    ∃ t, extension g (den t) ∧ sub s t := by
  induction k generalizing s with
  | zero =>
    have eq : step g s = s := by
      apply Classical.byContradiction
      intro neq
      have inc := proper up (Ne.symm neq)
      have total : size (step g s) + size (attacked g (step g s)) ≤ n := by
        simpa only [size,List.length_finRange] using
          disjointCount g (stepFree g cf) (List.finRange n)
      omega
    exact ⟨s,⟨cf,(fixedIff _ _).mp eq⟩,fun _ h => h⟩
  | succ k ih =>
    by_cases e : step g s = s
    · exact ⟨s,⟨cf,(fixedIff _ _).mp e⟩,fun _ h => h⟩
    · have inc := proper up (Ne.symm e)
      obtain ⟨t,p,w⟩ := ih (step g s) (by omega) (stepFree g cf) (stepMono g up)
      exact ⟨t,p,fun x h => w x (up x h)⟩

theorem allTogether (g : Graph n) (required : Fin n → Prop) :
    (∃ P, extension g P ∧ ∀ x, required x → P x) ↔
    (∃ P, admissible g P ∧ ∀ x, required x → P x) := by
  constructor
  · rintro ⟨P,h,r⟩
    exact ⟨P,⟨h.1,fun x => (h.2 x).mp⟩,r⟩
  · rintro ⟨P,h,r⟩
    obtain ⟨s,rfl⟩ := represent P
    have up : sub s (step g s) := fun x hx => (stepSpec g s x).mpr (h.2 x hx)
    obtain ⟨t,p,w⟩ := extendSeed g n s (by omega) h.1 up
    exact ⟨_,p,fun x hx => w x (r x hx)⟩

theorem possibleSeed (g : Graph n) (x : Fin n) :
    possible g x ↔ ∃ P, admissible g P ∧ P x := by
  simpa [possible] using allTogether g (fun y => y = x)

theorem noSelf (g : Graph n) (x : Fin n) (e : hit g x x = true) :
    ¬ possible g x := by
  rintro ⟨P,h,hx⟩
  exact h.1 x x hx hx e

end Complete
namespace Joint
open Ground Complete
variable {n : Nat}
def supports (g : Graph n) (xs : List (Fin n)) : Bool :=
  (enumerate g).any fun s => xs.all (has s)

theorem supportsIff (g : Graph n) (xs : List (Fin n)) :
    supports g xs = true ↔ ∃ P, extension g P ∧ ∀ x ∈ xs, P x := by
  simp only [supports,List.any_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨s,m,h⟩
    exact ⟨_,(enumerateIff _ _).mp m,h⟩
  · rintro ⟨P,e,h⟩
    obtain ⟨s,m,rfl⟩ := (covers _ _).mp e
    exact ⟨s,m,h⟩

theorem noJointAttack (g : Graph n) (x y : Fin n) (e : hit g x y = true) :
    supports g [x,y] = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨P,p,c⟩ := (supportsIff _ _).mp h
  exact p.1 x y (c x (by simp)) (c y (by simp)) e

-- x=0 has to be defended against 3 by 4 or 5. The corresponding
-- defenders are incompatible with y=1 and z=2 respectively.
def splitDefence : Graph 6 := ⟨fun _ => true,fun a b =>
  [(3,0),(4,3),(5,3),(1,4),(4,1),(2,5),(5,2)].contains (a.val,b.val)⟩

def coexists (i j : Fin 6) := ∃ P, extension splitDefence P ∧ P i ∧ P j

theorem pairsSucceed : coexists 0 1 ∧ coexists 0 2 ∧ coexists 1 2 := by
  refine ⟨⟨den #v[true,true,false,false,false,true],?_,rfl,rfl⟩,
          ⟨den #v[true,false,true,false,true,false],?_,rfl,rfl⟩,
          ⟨den #v[false,true,true,true,false,false],?_,rfl,rfl⟩⟩ <;>
    apply (verifyIff _ _).mp <;> decide

theorem tripleFails :
    ¬ ∃ P, extension splitDefence P ∧ P 0 ∧ P 1 ∧ P 2 := by
  rintro ⟨P,h,x,y,z⟩
  obtain ⟨d,hd,e⟩ := ((h.2 0).mp x).2 3 (by decide)
  have rule : ∀ a : Fin 6, hit splitDefence a 3 = true → a = 4 ∨ a = 5 := by decide
  rcases rule d e with rfl|rfl
  · exact h.1 1 4 y hd (by decide)
  · exact h.1 2 5 z hd (by decide)

theorem duelSeparate : classify duel 0 = .sometimes ∧ classify duel 1 = .sometimes ∧
    supports duel [0,1] = false := by decide

def odd : Graph 3 := ⟨fun _ => true,fun a b => (a.val+1)%3 == b.val⟩
theorem noSelfAttackYetNever :
    ∀ x, hit odd x x = false ∧ label odd x = .unresolved ∧ classify odd x = .never := by decide

theorem resolvedUnique (g : Graph n) (decided : ∀ i, label g i ≠ .unresolved)
    (s : Marks n) (e : extension g (den s)) : s = solve g := by
  apply Vector.ext
  intro i hi
  let j : Fin n := ⟨i,hi⟩
  have locked : pin g j ≠ none := fun h => decided j ((openIff g j).mp h)
  cases eq : pin g j with
  | none => exact False.elim (locked eq)
  | some b =>
    have h := pinned g s e j b eq
    exact h.trans (pinned g (solve g) (groundExt g) j b eq).symm

end Joint
-- Upstream 356d670956f6c8549d057f25acec3d5f95a8965a, Conflict.lean 40-55 and 62-102.
namespace CnLaw.Semantics.Legislation
inductive Side where | left | right
  deriving Repr, DecidableEq

/-- Relative specialness and newness after establishing inconsistency in the same matter.
`none` means neither side has that preference. Insufficient factual evidence is separate. -/
structure Preference where
  special : Option Side
  newer : Option Side
  deriving Repr, DecidableEq

def art103Select (sameIssuer : Bool) (p : Preference) : Option Side :=
  if sameIssuer then match p.special, p.newer with
  | none, n => n
  | s, none => s
  | some s, some n => if s == n then some s else none
  else none

inductive Authority where | standingCommittee | stateCouncil | issuingBody
  deriving Repr, DecidableEq

inductive CouncilOpinion where | pending | preferLocal | preferDepartmental
  deriving Repr, DecidableEq

/-- Verified patterns under Arts. 105–106, including the State Council's
already issued opinion where a local regulation conflicts with a department rule. -/
inductive Residual where
  | oldSpecialNewGeneralLaws | oldSpecialNewGeneralAdmin
  | oldSpecialNewGeneralLocalSameIssuer
  | localVersusDepartmental (opinion : CouncilOpinion)
  | differentDepartmentRules | departmentVersusLocalGovernment
  | authorizedRegulationVersusLaw
  deriving Repr, DecidableEq

inductive Outcome where
  | insufficientFacts | article105ConditionsNotMet | refer (toBody : Authority) | seekStateCouncilOpinion | applyLocalByCouncilDecision
  deriving Repr, DecidableEq

/-- `none` means that the facts needed to identify a statutory route have not
been established. The stated routes presuppose incompatible rules on the same
matter and, where the statute requires it, undetermined application. -/
def referral : Option Residual → Outcome
  | none => .insufficientFacts
  | some .oldSpecialNewGeneralLaws | some .authorizedRegulationVersusLaw => .refer .standingCommittee
  | some .oldSpecialNewGeneralAdmin | some .differentDepartmentRules
  | some .departmentVersusLocalGovernment => .refer .stateCouncil
  | some .oldSpecialNewGeneralLocalSameIssuer => .refer .issuingBody
  | some (.localVersusDepartmental .pending) => .seekStateCouncilOpinion
  | some (.localVersusDepartmental .preferLocal) => .applyLocalByCouncilDecision
  | some (.localVersusDepartmental .preferDepartmental) => .refer .standingCommittee

/-- Art. 105: laws on the same matter, with opposing specialness and newness,
and an established inability to determine applicability. -/
def art105Laws (sameMatter inconsistent cannotDetermine : Bool) (p : Preference) : Outcome :=
  match p.special, p.newer with
  | some s, some n =>
    if sameMatter && inconsistent && cannotDetermine && s != n then referral (some .oldSpecialNewGeneralLaws)
    else .article105ConditionsNotMet
  | _, _ => .article105ConditionsNotMet
end CnLaw.Semantics.Legislation

namespace LegislationExperiment
open Ground Complete CnLaw.Semantics.Legislation
-- Each side needs at least one of the recorded preferences. The two sides
-- are incompatible in this experimental graph. The three Art.105 gates
-- remain external inputs, never inferred from an undecided label.
def backs (p : Preference) (s : Side) :=
  p.special == some s || p.newer == some s
def conflict (p : Preference) : Graph 2 :=
  ⟨fun i => backs p (if i.val == 0 then .left else .right),fun i j => i != j⟩
def select (sameIssuer : Bool) (p : Preference) : Option Side :=
  if !sameIssuer then none
  else if classify (conflict p) 0 == .always then some .left
  else if classify (conflict p) 1 == .always then some .right else none
def disputed (p : Preference) : Bool :=
  classify (conflict p) 0 == .sometimes && classify (conflict p) 1 == .sometimes
def route (matter inconsistent cannotDetermine : Bool) (p : Preference) : Outcome :=
  if matter && inconsistent && cannotDetermine && disputed p then .refer .standingCommittee
  else .article105ConditionsNotMet

theorem singleExact (sameIssuer : Bool) (p : Preference) :
    select sameIssuer p = art103Select sameIssuer p := by
  rcases p with ⟨s,t⟩
  cases s with
  | none => cases t with
    | none => cases sameIssuer <;> decide
    | some b => cases b <;> cases sameIssuer <;> decide
  | some a => cases t with
    | none => cases a <;> cases sameIssuer <;> decide
    | some b => cases a <;> cases b <;> cases sameIssuer <;> decide

theorem splitExact (p : Preference) :
    disputed p = (match p.special,p.newer with
      | some a, some b => a != b
      | _,_ => false) := by
  rcases p with ⟨s,t⟩
  cases s with
  | none => cases t with
    | none => decide
    | some b => cases b <;> decide
  | some a => cases t with
    | none => cases a <;> decide
    | some b => cases a <;> cases b <;> decide

theorem routeExact (m i c : Bool) (p : Preference) :
    route m i c p = art105Laws m i c p := by
  unfold route art105Laws
  rw [splitExact]
  cases p.special <;> cases p.newer <;> simp [referral]

def opposing : Preference := ⟨some .left,some .right⟩
def neutral : Preference := ⟨none,none⟩

theorem sameNoneDifferentGrounds :
    art103Select true neutral = none ∧ art103Select true opposing = none ∧
    (enumerate (conflict neutral)).length = 1 ∧
    (enumerate (conflict opposing)).length = 3 ∧
    disputed neutral = false ∧ disputed opposing = true ∧
    route true true true neutral = .article105ConditionsNotMet ∧
    route true true true opposing = .refer .standingCommittee := by decide

theorem noAutomaticReferral :
    disputed opposing = true ∧
    route true true false opposing = .article105ConditionsNotMet ∧
    route true false true opposing = .article105ConditionsNotMet ∧
    route false true true opposing = .article105ConditionsNotMet := by decide

theorem priorityUnique (l h bl bh : Bool) (s : Marks 4)
    (e : extension (Adapt.routes l h bl bh) (den s)) :
    s = solve (Adapt.routes l h bl bh) := by
  refine Joint.resolvedUnique _ ?_ _ e
  cases l <;> cases h <;> cases bl <;> cases bh <;> decide

theorem challengeUnique (base counter : Bool) (s : Marks 2)
    (e : extension (Adapt.challenge base counter) (den s)) :
    s = solve (Adapt.challenge base counter) := by
  refine Joint.resolvedUnique _ ?_ _ e
  cases base <;> cases counter <;> decide

end LegislationExperiment
-- A sharp lower bound for pairwise checks. If every pair in a requested
-- family can coexist but the family cannot, at least three OTHER nodes
-- are needed. Repeated pairs are included to ensure each member is possible.
namespace Joint
open Ground Complete
variable {n : Nat}
def pairwisePossible (g : Graph n) (K : Fin n → Prop) : Prop :=
  ∀ x y, K x → K y → ∃ P, extension g P ∧ P x ∧ P y
def failure (g : Graph n) (K : Fin n → Prop) : Prop :=
  ¬ ∃ P, extension g P ∧ ∀ x, K x → P x

theorem threeOutsiders (g : Graph n) (K : Fin n → Prop)
    (pairs : pairwisePossible g K) (bad : failure g K) :
    ∃ a b c, ¬K a ∧ ¬K b ∧ ¬K c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have cf : consistent g K := by
    intro x y kx ky e
    obtain ⟨P,h,hx,hy⟩ := pairs x y kx ky
    exact h.1 x y hx hy e
  have miss : ∃ x a, K x ∧ hit g a x = true ∧ ¬∃ b, K b ∧ hit g b a = true := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply (allTogether g K).mpr
    refine ⟨K,⟨cf,?_⟩,fun _ h => h⟩
    intro x kx
    obtain ⟨P,h,hx,_⟩ := pairs x x kx kx
    refine ⟨((h.2 x).mp hx).1,?_⟩
    intro a e
    exact Classical.byContradiction fun none => no ⟨x,a,kx,e,none⟩
  obtain ⟨x,a,kx,e,undef⟩ := miss
  have ka : ¬K a := fun h => cf a x h kx e
  obtain ⟨S,hs,sx,_⟩ := pairs x x kx kx
  obtain ⟨b,sb,ba⟩ := ((hs.2 x).mp sx).2 a e
  have kb : ¬K b := fun h => undef ⟨b,h,ba⟩
  have ab : a ≠ b := fun eq => hs.1 a x (eq.symm ▸ sb) sx e
  apply Classical.byContradiction
  intro small
  let T : Fin n → Prop := fun z => K z ∨ z = b
  have incl (P) (p : extension g P) (px : P x) : ∀ z, P z → T z := by
    intro z pz
    by_cases kz : K z
    · exact Or.inl kz
    by_cases bz : b = z
    · exact Or.inr bz.symm
    have az : a ≠ z := fun eq => p.1 a x (eq.symm ▸ pz) px e
    exact False.elim (small ⟨a,b,z,ka,kb,kz,ab,az,bz⟩)
  have forced (P) (p : extension g P) (px : P x) : P b := by
    obtain ⟨d,pd,da⟩ := ((p.2 x).mp px).2 a e
    rcases incl P p px d pd with kd|eq
    · exact False.elim (undef ⟨d,kd,da⟩)
    · exact eq ▸ pd
  have each (z) (tz : T z) : ∃ P, extension g P ∧ P x ∧ P z ∧ P b := by
    rcases tz with kz|rfl
    · obtain ⟨P,p,px,pz⟩ := pairs x z kx kz
      exact ⟨P,p,px,pz,forced P p px⟩
    · exact ⟨S,hs,sx,sb,sb⟩
  apply bad
  apply (allTogether g K).mpr
  refine ⟨T,⟨?_,?_⟩,fun _ h => Or.inl h⟩
  · intro y z ty tz edge
    obtain ⟨P,p,_,py,pb⟩ := each y ty
    obtain ⟨Q,q,_,qz,qb⟩ := each z tz
    rcases ty with ky|rfl
    · rcases tz with kz|rfl
      · exact cf y z ky kz edge
      · exact p.1 y _ py pb edge
    · exact q.1 _ z qb qz edge
  · intro z tz
    obtain ⟨P,p,px,pz,_⟩ := each z tz
    obtain ⟨live,defence⟩ := (p.2 z).mp pz
    refine ⟨live,?_⟩
    intro y yz
    obtain ⟨w,pw,wy⟩ := defence y yz
    exact ⟨w,incl P p px w pw,wy⟩

theorem atLeastSix (g : Graph n) (K : Fin n → Prop)
    (pairs : pairwisePossible g K) (bad : failure g K)
    (x y z : Fin n) (kx : K x) (ky : K y) (kz : K z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : 6 ≤ n := by
  obtain ⟨a,b,c,na,nb,nc,ab,ac,bc⟩ := threeOutsiders g K pairs bad
  have dis (u v : Fin n) (hu : ¬K u) (hv : K v) : u ≠ v :=
    fun e => hu (e.symm ▸ hv)
  have ax := dis a x na kx
  have ay := dis a y na ky
  have az := dis a z na kz
  have bx := dis b x nb kx
  have by' := dis b y nb ky
  have bz := dis b z nb kz
  have cx := dis c x nc kx
  have cy := dis c y nc ky
  have cz := dis c z nc kz
  have nd : [a,b,c,x,y,z].Nodup := by
    simp [ab,ac,ax,ay,az,bc,bx,by',bz,cx,cy,cz,xy,xz,yz]
  have len := nd.length_le_of_subset
    (show [a,b,c,x,y,z] ⊆ List.finRange n from fun i _ => List.mem_finRange i)
  simpa only [List.length_finRange,List.length_cons,List.length_nil] using len

-- The lower bound is attained with x,y,z = 0,1,2.
def target (i : Fin 6) : Prop := i = 0 ∨ i = 1 ∨ i = 2
theorem sharpExample :
    pairwisePossible splitDefence target ∧ failure splitDefence target := by
  constructor
  · intro x y hx hy
    obtain ⟨⟨P,p,p0,p1⟩,⟨Q,q,q0,q2⟩,⟨R,r,r1,r2⟩⟩ := pairsSucceed
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl
    · exact ⟨P,p,p0,p0⟩
    · exact ⟨P,p,p0,p1⟩
    · exact ⟨Q,q,q0,q2⟩
    · exact ⟨P,p,p1,p0⟩
    · exact ⟨P,p,p1,p1⟩
    · exact ⟨R,r,r1,r2⟩
    · exact ⟨Q,q,q2,q0⟩
    · exact ⟨R,r,r2,r1⟩
    · exact ⟨Q,q,q2,q2⟩
  · rintro ⟨P,e,allIn⟩
    exact tripleFails ⟨P,e,allIn 0 (.inl rfl),allIn 1 (.inr (.inl rfl)),allIn 2 (.inr (.inr rfl))⟩
end Joint

#print axioms Complete.fixedIff
#print axioms Complete.verifyIff
#print axioms Complete.groundExt
#print axioms Complete.alwaysIff
#print axioms Complete.pinned
#print axioms Complete.openIff
#print axioms Complete.cubeSize
#print axioms Complete.prependIff
#print axioms Complete.cubeIff
#print axioms Complete.uniqueMap
#print axioms Complete.cubeUnique
#print axioms Complete.enumerateIff
#print axioms Complete.noDuplicates
#print axioms Complete.represent
#print axioms Complete.covers
#print axioms Complete.hasGround
#print axioms Complete.witnessSound
#print axioms Complete.witnessNone
#print axioms Complete.canIff
#print axioms Complete.classification
#print axioms Complete.extendSeed
#print axioms Complete.allTogether
#print axioms Complete.possibleSeed
#print axioms Complete.noSelf
#print axioms Joint.supportsIff
#print axioms Joint.noJointAttack
#print axioms Joint.pairsSucceed
#print axioms Joint.tripleFails
#print axioms Joint.duelSeparate
#print axioms Joint.noSelfAttackYetNever
#print axioms Joint.resolvedUnique
#print axioms LegislationExperiment.singleExact
#print axioms LegislationExperiment.splitExact
#print axioms LegislationExperiment.routeExact
#print axioms LegislationExperiment.sameNoneDifferentGrounds
#print axioms LegislationExperiment.noAutomaticReferral
#print axioms LegislationExperiment.priorityUnique
#print axioms LegislationExperiment.challengeUnique
#print axioms Joint.threeOutsiders
#print axioms Joint.atLeastSix
#print axioms Joint.sharpExample

namespace Cached
open Ground Complete
variable {n : Nat}
-- Pass computed vectors to the search explicitly rather than evaluating
-- a partially applied graph predicate at each level of the cube.
def lockWith (g : Graph n) (s out : Marks n) : Lock n :=
  fun i => if has s i then some true else if !g.live i || has out i then some false else none
@[noinline] def familyWith (g : Graph n) (s out : Marks n) :=
  ((cube n (lockWith g s out)).map (fun v => Vector.ofFn v)).filter (verify g)
def family (g : Graph n) :=
  let s := solve g
  familyWith g s (attacked g s)
@[noinline] def widthWith (g : Graph n) (s out : Marks n) :=
  freedoms n (lockWith g s out)
def width (g : Graph n) :=
  let s := solve g
  widthWith g s (attacked g s)
theorem familyExact (g : Graph n) : family g = enumerate g := by rfl
theorem widthExact (g : Graph n) : width g = freedoms n (pin g) := by rfl
end Cached
#print axioms Cached.familyExact
#print axioms Cached.widthExact
