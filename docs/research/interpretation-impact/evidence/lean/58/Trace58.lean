import Std

namespace Trace58

variable {V A I : Type}

/-- An arbitrary finite walk. Repeated vertices are allowed. -/
inductive Path (f : V → List V) (s : V) : V → Prop where
  | start : Path f s s
  | step {x y : V} : Path f s x → y ∈ f x → Path f s y

variable [DecidableEq V]

/-- The list bounds the allowed intermediate vertices, not the walk length. -/
def reach (f : V → List V) : List V → V → List V
  | [], x => x :: f x
  | k :: ks, x =>
    let old := reach f ks x
    if k ∈ old then old ++ (reach f ks k).filter (fun y => decide (y ∉ old))
    else old

variable {f : V → List V} {ks : List V} {s x y k : V}

theorem pivot :
    y ∈ reach f (k :: ks) x ↔
      y ∈ reach f ks x ∨ (k ∈ reach f ks x ∧ y ∈ reach f ks k) := by
  by_cases hk : k ∈ reach f ks x
  · by_cases hy : y ∈ reach f ks x <;> simp [reach, hk, hy]
  · simp [reach, hk]

theorem seed (h : y = x ∨ y ∈ f x) : y ∈ reach f ks x := by
  induction ks with
  | nil => exact List.mem_cons.mpr h
  | cons _ _ ih => exact pivot.mpr (.inl ih)

theorem through (hk : k ∈ ks) (l : k ∈ reach f ks x) (r : y ∈ reach f ks k) :
    y ∈ reach f ks x := by
  induction ks generalizing x y with
  | nil => cases hk
  | cons b bs ih =>
    rw [pivot] at l r ⊢
    rcases List.mem_cons.mp hk with h | h
    · subst k
      exact Or.inr ⟨l.elim id And.left, r.elim id And.right⟩
    · rcases l with left | ⟨xb, bk⟩
      · rcases r with right | ⟨kb, tailY⟩
        · exact .inl (ih (x := x) (y := y) h left right)
        · exact .inr ⟨ih (x := x) (y := b) h left kb, tailY⟩
      · rcases r with right | ⟨_, tailY⟩
        · exact .inr ⟨xb, ih (x := b) (y := y) h bk right⟩
        · exact .inr ⟨xb, tailY⟩

theorem sound (p : Path f s x) (h : y ∈ reach f ks x) : Path f s y := by
  induction ks generalizing x y with
  | nil =>
    change y ∈ x :: f x at h
    rcases List.mem_cons.mp h with rfl | e
    · exact p
    · exact .step p e
  | cons b _ ih =>
    rcases pivot.mp h with direct | ⟨first, last⟩
    · exact ih (x := x) (y := y) p direct
    · exact ih (x := b) (y := y) (ih (x := x) (y := b) p first) last

theorem paths (cover : ∀ u v, Path f s u → v ∈ f u → u ∈ ks) :
    y ∈ reach f ks s ↔ Path f s y := by
  constructor
  · exact sound .start
  · intro p
    induction p with
    | start => exact seed (.inl rfl)
    | step prev edge ih => exact through (cover _ _ prev edge) ih (seed (.inr edge))

/-- Rows with the same key contribute jointly. A key with an empty row is present. -/
structure Row (V A I : Type) where
  key : V
  refs : List V
  atoms : List A
  gaps : List I

inductive Need (A I : Type) where
  | atom (a : A)
  | resolve (site : I)
  | supply
  deriving DecidableEq

def keys (d : List (Row V A I)) : List V := d.map Row.key

def rows (d : List (Row V A I)) (x : V) : List (Row V A I) :=
  d.filter (fun r => decide (r.key = x))

def arcs (d : List (Row V A I)) (x : V) : List V :=
  (rows d x).flatMap Row.refs

def here (d : List (Row V A I)) (x : V) : List (Need A I) :=
  ((rows d x).flatMap fun r => r.atoms.map Need.atom ++ r.gaps.map Need.resolve) ++
    (if x ∈ keys d then [] else [Need.supply (A := A) (I := I)])

def extract (d : List (Row V A I)) (s : V) : List (V × Need A I) :=
  (reach (arcs d) (keys d) s).flatMap fun x => (here d x).map (fun q => (x, q))

/-- Local specification in terms of witnesses in the original rows. -/
def Owes (d : List (Row V A I)) (x : V) : Need A I → Prop
  | .atom a => ∃ r ∈ d, r.key = x ∧ a ∈ r.atoms
  | .resolve i => ∃ r ∈ d, r.key = x ∧ i ∈ r.gaps
  | .supply => x ∉ keys d

variable {d : List (Row V A I)} {q : Need A I}

theorem arcIff : y ∈ arcs d x ↔ ∃ r ∈ d, r.key = x ∧ y ∈ r.refs := by
  simp [arcs, rows, List.mem_flatMap, and_assoc]

theorem hereIff : q ∈ here d x ↔ Owes d x q := by
  by_cases h : x ∈ keys d <;> cases q <;>
    simp [here, Owes, rows, List.mem_flatMap, List.mem_map, and_assoc, h]

theorem exactNeeds :
    (x, q) ∈ extract d s ↔ Path (arcs d) s x ∧ Owes d x q := by
  have cover : ∀ u v, Path (arcs d) s u → v ∈ arcs d u → u ∈ keys d := by
    intro u v _ e
    obtain ⟨r, hr, he, _⟩ := arcIff.mp e
    exact List.mem_map.mpr ⟨r, hr, he⟩
  unfold extract
  constructor
  · intro h
    obtain ⟨z, hz, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
    change (z, t) = (x, q) at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨(paths cover).mp hz, hereIff.mp ht⟩
  · rintro ⟨hp, hq⟩
    exact List.mem_flatMap.mpr
      ⟨x, (paths cover).mpr hp, List.mem_map.mpr ⟨q, hereIff.mpr hq, rfl⟩⟩

def isAtom : Need A I → Bool
  | .atom _ => true
  | _ => false

def clear (ns : List (V × Need A I)) : Bool := ns.all (fun e => isAtom e.2)

theorem clearIff :
    clear (extract d s) = true ↔
      ∀ v, Path (arcs d) s v →
        v ∈ keys d ∧ ∀ r ∈ d, r.key = v → ∀ i, i ∉ r.gaps := by
  unfold clear
  rw [List.all_eq_true]
  constructor
  · intro pass v hp
    constructor
    · by_cases hv : v ∈ keys d
      · exact hv
      · have bad := pass (v, .supply) (exactNeeds.mpr ⟨hp, hv⟩)
        cases bad
    · intro r hr he i hi
      have bad := pass (v, .resolve i) (exactNeeds.mpr ⟨hp, ⟨r, hr, he, hi⟩⟩)
      cases bad
  · rintro ok ⟨v, t⟩ hm
    obtain ⟨hp, ht⟩ := exactNeeds.mp hm
    obtain ⟨hv, hg⟩ := ok v hp
    cases t with
    | atom a => rfl
    | resolve i =>
      obtain ⟨r, hr, he, hi⟩ := ht
      exact False.elim (hg r hr he i hi)
    | supply => exact False.elim (ht hv)

/-- A synthetic two-world test. Only the atom named true varies. -/
abbrev Sample := List (Row Nat Bool Nat)

def cycleDoc (bridge : Bool) : Sample :=
  [⟨0, [1], [false], []⟩,
   ⟨1, if bridge then [0, 2] else [0], [false], []⟩,
   ⟨2, [], [true], []⟩]

def observe (d : Sample) (w : Bool) : Option (List Bool) :=
  let ns := extract d 0
  if clear ns then
    some (ns.filterMap fun e =>
      match e.2 with
      | .atom a => some (if a then w else true)
      | _ => none)
  else none

def answer (d : Sample) (w : Bool) : Option Bool :=
  (observe d w).map (fun bits => bits.all id)

theorem lostEdge :
    (cycleDoc false).map (fun r => (r.key, r.atoms, r.gaps)) =
      (cycleDoc true).map (fun r => (r.key, r.atoms, r.gaps)) ∧
    (2, Need.atom true) ∈ extract (cycleDoc true) 0 ∧
    (2, Need.atom true) ∉ extract (cycleDoc false) 0 ∧
    observe (cycleDoc false) false = observe (cycleDoc false) true ∧
    answer (cycleDoc false) false = some true ∧
    answer (cycleDoc false) true = some true ∧
    answer (cycleDoc true) false = some false ∧
    answer (cycleDoc true) true = some true := by
  decide

theorem noRecovery (g : Option (List Bool) → Option Bool) :
    ¬ ∀ w, g (observe (cycleDoc false) w) = answer (cycleDoc true) w := by
  intro h
  obtain ⟨_, _, _, same, _, _, lo, hi⟩ := lostEdge
  have collapse : answer (cycleDoc true) false = answer (cycleDoc true) true :=
    (h false).symm.trans ((congrArg g same).trans (h true))
  simp [lo, hi] at collapse

def incomplete : Sample := [⟨0, [1], [], []⟩, ⟨1, [0, 2], [], [7]⟩]

theorem blocked :
    (1, Need.resolve 7) ∈ extract incomplete 0 ∧
    (2, Need.supply) ∈ extract incomplete 0 ∧
    answer incomplete true = none ∧
    answer [⟨0, [], [], [7]⟩] true = none ∧
    answer [⟨0, [2], [], []⟩] true = none ∧
    answer ([⟨0, [], [], []⟩] : Sample) true = some true ∧
    answer [] true = none := by
  decide

#print axioms Trace58.pivot
#print axioms Trace58.seed
#print axioms Trace58.through
#print axioms Trace58.sound
#print axioms Trace58.paths
#print axioms Trace58.arcIff
#print axioms Trace58.hereIff
#print axioms Trace58.exactNeeds
#print axioms Trace58.clearIff
#print axioms Trace58.lostEdge
#print axioms Trace58.noRecovery
#print axioms Trace58.blocked

end Trace58
