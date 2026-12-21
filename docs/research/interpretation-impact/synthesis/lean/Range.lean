import Version
namespace S2Range
open S2Route S2Transport RuleGauge RuleGauge.Contest

-- Domains are JOINTLY feasible alternatives. Published omissions do not
-- license a Cartesian product; a Cartesian product is one explicit scenario.
def may (D : Alternatives → Prop) (s : Docket) (b : Bool) :=
  ∃ a, D a ∧ optionOf s a = b

def port (p : Stage) (s : Docket) (a : Alternatives) := effect p (optionOf s a)

theorem port_iff (D : Alternatives → Prop) (s : Docket) (p q : Stage) (b : Bool) :
    image D (port p s) (effect q b) ↔ p = q ∧ may D s b := by
  constructor
  · rintro ⟨a,da,h⟩
    obtain ⟨e,f⟩ := (effect_iff ..).mp h
    exact ⟨e,a,da,f⟩
  · rintro ⟨rfl,a,da,h⟩
    exact ⟨a,da,(effect_iff ..).mpr ⟨rfl,h⟩⟩

-- A complete invariant for sets of outcomes with a fixed stage on each side.
-- A witness on the left suffices, since the transfer supplies one on the right.
theorem transfer_sets (D E : Alternatives → Prop) (s t : Docket) (p q : Stage)
    (live : ∃ a, D a) :
    image D (port p s) = image E (port q t) ↔
      p = q ∧ (∀ b, may D s b ↔ may E t b) := by
  constructor
  · intro eq
    obtain ⟨a,da⟩ := live
    have h : image E (port q t) (effect p (optionOf s a)) := by
      rw [← eq]
      exact ⟨a,da,rfl⟩
    have qp := ((port_iff ..).mp h).1
    subst q
    refine ⟨rfl,fun b => ?_⟩
    have e := congrFun eq (effect p b)
    simpa only [port_iff,true_and,eq_self] using Iff.of_eq e
  · rintro ⟨rfl,h⟩
    apply (image_iff ..).mpr
    constructor
    · intro a da
      obtain ⟨b,eb,v⟩ := (h (optionOf s a)).mp ⟨a,da,rfl⟩
      exact ⟨b,eb,trivial,(effect_iff ..).mpr ⟨rfl,v.symm⟩⟩
    · intro b eb
      obtain ⟨a,da,v⟩ := (h (optionOf t b)).mpr ⟨b,eb,rfl⟩
      exact ⟨a,da,trivial,(effect_iff ..).mpr ⟨rfl,v⟩⟩

-- Exact reachability of the replacement action. The supplier count and
-- existence of an eligible alternative must hold in the SAME world.
theorem option_iff (D : Alternatives → Prop) (s : Docket) :
    may D s true ↔ flexible s = true ∧ ∃ a, D a ∧ countOK a ∧ poolOK a := by
  constructor
  · rintro ⟨a,h,ha⟩
    obtain ⟨yes,p⟩ := Bool.and_eq_true_iff.mp ha
    exact ⟨yes,a,h,(eligible a).mp p⟩
  · rintro ⟨yes,a,h,ha⟩
    exact ⟨a,h,Bool.and_eq_true_iff.mpr ⟨yes,(eligible a).mpr ha⟩⟩

theorem restart_only (D : Alternatives → Prop) (s : Docket) :
    (may D s false ∧ ¬ may D s true) ↔
      (∃ a, D a) ∧ (flexible s = true → ¬ ∃ a, D a ∧ countOK a ∧ poolOK a) := by
  constructor
  · rintro ⟨⟨a,h,_⟩,no⟩
    exact ⟨⟨a,h⟩,fun h u => no ((option_iff ..).mpr ⟨h,u⟩)⟩
  · rintro ⟨⟨a,h⟩,no⟩
    have bad : ¬ may D s true := fun u =>
      no ((option_iff ..).mp u).1 ((option_iff ..).mp u).2
    exact ⟨⟨a,h,by cases v : optionOf s a; rfl; exact (bad ⟨a,h,v⟩).elim⟩,bad⟩

theorem rigid_file (D : Alternatives → Prop) (live : ∃ a, D a) :
    may D .file false ∧ ¬ may D .file true :=
  (restart_only ..).mpr ⟨live,by intro h; cases h⟩

def apart (a : Alternatives) := a = few ∨ a = noNext
def together (a : Alternatives) := a = can ∨ a = neither

-- Marginal booleans are identical. Only one of these two domains has a
-- joint witness. This also supplies a sharp nonempty lower/upper example.
theorem same_marginals :
    (∀ b : Bool, ∃ a, apart a ∧ a.meets = b) ∧
    (∀ b : Bool, ∃ a, together a ∧ a.meets = b) ∧
    (∀ b : Bool, ∃ a, apart a ∧ (!a.pool.isEmpty) = b) ∧
    (∀ b : Bool, ∃ a, together a ∧ (!a.pool.isEmpty) = b) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro b <;> cases b
  · exact ⟨few,.inl rfl,rfl⟩
  · exact ⟨noNext,.inr rfl,rfl⟩
  · exact ⟨neither,.inr rfl,rfl⟩
  · exact ⟨can,.inl rfl,rfl⟩
  · exact ⟨noNext,.inr rfl,rfl⟩
  · exact ⟨few,.inl rfl,rfl⟩
  · exact ⟨neither,.inr rfl,rfl⟩
  · exact ⟨can,.inl rfl,rfl⟩

theorem split :
    may apart .result false ∧ ¬ may apart .result true ∧
      may together .result false ∧ may together .result true := by
  refine ⟨⟨few,.inl rfl,rfl⟩,?_,⟨neither,.inr rfl,rfl⟩,⟨can,.inl rfl,rfl⟩⟩
  rintro ⟨a,rfl|rfl,h⟩ <;> cases h

-- A genuine omission of the independent supervisory route is observable in
-- RuleGauge itself. Nothing in this theorem licenses routing an actual case.
theorem supervised (v : Irregularity) (p : Stage) (a : Alternatives) (b : Bool)
    (on : v.triggered = true) :
    supervise v (asPhase p) a b = some (effect p (!a.pool.isEmpty)) := by
  cases p <;> cases alt : a.pool.isEmpty <;>
    simp [supervise,on,outcome,asPhase,alt,effect]

theorem same_supervision_iff (v : Irregularity) (p : Stage) (s : Docket)
    (i : Impact) (a : Alternatives) (b : Bool)
    (on : v.triggered = true) (hi : i ≠ .none) :
    supervise v (asPhase p) a b = some (resolve (asSubject s) (asPhase p) i a b) ↔
       a.pool = [] ∨ (flexible s = true ∧ a.meets = true) := by
  rw [supervised _ _ _ _ on]
  have h := (gate_iff ..).mp (actual JMOutcome.clear s p i a b (by exact ⟨rfl,rfl,rfl⟩) hi)
  rw [h.2, Option.some.injEq, effect_iff]
  cases hp : a.pool <;> cases hs : flexible s <;> cases hm : a.meets <;>
    simp [optionOf,hs,Alternatives.replace,hp,hm]

theorem no_shortcut :
    supervise {article71or72 := true,remainingImpact := .possible} .named few false =
        some .invalidateReplace ∧
    resolve .result .named .possible few false = .invalidateRestart ∧
    supervise {} .named few false = none := by
  have h := different_routes few (by decide) rfl
  exact ⟨h.1,h.2,rfl⟩
end S2Range
