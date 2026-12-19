namespace Extract23
open CnLaw.Semantics.GiftRevocation CnLaw.Semantics.TortLiabilityBoundaries
open CnLaw.Semantics.PropertyOvercharge CnLaw.Examples.GuidingCases

open Bound23 Kernel23 Box23
namespace stream
abbrev Row := (Option Bool) × (Option Bool) × (Option Bool) × (Option Bool) × (Option Bool) × (Option Bool)
abbrev Target := Route189
def source (row : Row) : Target :=
  let (a, b, c, d, e, f) := row
  route189 ⟨a,b,c,d,e,f⟩
def mix (x y z : Row) :=
  allowed x.1 y.1 z.1 && (allowed x.2.1 y.2.1 z.2.1 && (allowed x.2.2.1 y.2.2.1 z.2.2.1 && (allowed x.2.2.2.1 y.2.2.2.1 z.2.2.2.1 && (allowed x.2.2.2.2.1 y.2.2.2.2.1 z.2.2.2.2.1 && (allowed x.2.2.2.2.2 y.2.2.2.2.2 z.2.2.2.2.2)))))
def s0 := field mix (fun r => r.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.1)
def s1 := field mix (fun r => r.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.1)
def s2 := field mix (fun r => r.2.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.1)
def s3 := field mix (fun r => r.2.2.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.2.1)
def s4 := field mix (fun r => r.2.2.2.2.1) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.2.2.1)
def s5 := field mix (fun r => r.2.2.2.2.2) (by
  intro x y z h
  simp only [mix, Bool.and_eq_true] at h
  exact h.2.2.2.2.2)
def paths : List (Region mix × Target) :=
  [ (conj (s2 [none, some false]) (conj (s1 [none, some true]) (conj (s0 [none]) (anyRow mix))), .missing),
    (conj (s2 [none, some false]) (conj (s1 [none]) (conj (s0 [none, some true]) (anyRow mix))), .missing),
    (conj (s2 [none]) (conj (s1 [none, some true]) (conj (s0 [none, some true]) (anyRow mix))), .missing),
    (conj (s4 [none, some true]) (conj (s3 [none]) (conj (s2 [none, some false]) (conj (s1 [none, some true]) (conj (s0 [none, some true]) (anyRow mix))))), .missing),
    (conj (s4 [none]) (conj (s3 [none, some true]) (conj (s2 [none, some false]) (conj (s1 [none, some true]) (conj (s0 [none, some true]) (anyRow mix))))), .missing),
    (conj (s0 [some false]) (anyRow mix), .outside),
    (conj (s1 [some false]) (anyRow mix), .outside),
    (conj (s2 [some true]) (anyRow mix), .outside),
    (conj (s3 [some false]) (conj (s2 [some false]) (conj (s1 [some true]) (conj (s0 [some true]) (anyRow mix)))), .breachOnly),
    (conj (s4 [some false]) (conj (s2 [some false]) (conj (s1 [some true]) (conj (s0 [some true]) (anyRow mix)))), .breachOnly),
    (conj (s5 [none, some false]) (conj (s4 [some true]) (conj (s3 [some true]) (conj (s2 [some false]) (conj (s1 [some true]) (conj (s0 [some true]) (anyRow mix)))))), .benefitEvidenceNeeded),
    (conj (s5 [some true]) (conj (s4 [some true]) (conj (s3 [some true]) (conj (s2 [some false]) (conj (s1 [some true]) (conj (s0 [some true]) (anyRow mix)))))), .mayConsiderBenefit)]
def ok (x : Row) := verified (source x) (results paths x)
theorem passed : ([none,some false,some true] : List (Option Bool)).all (fun a => ([none,some false,some true] : List (Option Bool)).all (fun b => ([none,some false,some true] : List (Option Bool)).all (fun c => ([none,some false,some true] : List (Option Bool)).all (fun d => ([none,some false,some true] : List (Option Bool)).all (fun e => ([none,some false,some true] : List (Option Bool)).all (fun f => ok (a, b, c, d, e, f))))))) = true := by decide
theorem allOK (x : Row) : ok x = true := by
  rcases x with ⟨a,b,c,d,e,f⟩
  have v0 := passed
  have v1 := List.all_eq_true.mp v0 a (by rcases a with _ | (_|_) <;> decide)
  have v2 := List.all_eq_true.mp v1 b (by rcases b with _ | (_|_) <;> decide)
  have v3 := List.all_eq_true.mp v2 c (by rcases c with _ | (_|_) <;> decide)
  have v4 := List.all_eq_true.mp v3 d (by rcases d with _ | (_|_) <;> decide)
  have v5 := List.all_eq_true.mp v4 e (by rcases e with _ | (_|_) <;> decide)
  have v6 := List.all_eq_true.mp v5 f (by rcases f with _ | (_|_) <;> decide)
  exact v6
theorem upper : valid source mix paths (fun p x => p.1.test x = true) Prod.snd :=
  certify source paths allOK
theorem exactAnswer (x : Row) (y : Target) : (true,y) ∈ results paths x ↔ y = source x :=
  (Kernel23.exact _ _).mp (allOK x) y
def witnesses : List Row := [(none, some true, some false, none, some false, none), (some true, none, some false, none, some false, none), (some true, some true, none, none, some false, none), (some true, some true, some false, none, some true, none), (some true, some true, some false, some true, none, none), (none, none, some true, none, none, none), (none, some false, none, none, none, none), (some false, none, none, none, none, none), (some true, some true, some false, none, some false, none), (some true, some true, some false, some false, none, none), (some true, some true, some false, some true, some true, none), (some true, some true, some false, some true, some true, some true)]
def blockers : List Row := [(some true, some true, some false, none, some false, none), (some true, some true, some false, some true, some true, none), (none, none, none, none, none, none), (some true, some true, some false, none, none, none)]
theorem incompatible : witnesses.Pairwise (fun x y => disjoint source mix blockers x y = true) := by decide
theorem minimum {P : Type} (ps : List P) (hit : P → Row → Prop) (value : P → Target)
    (v : valid source mix ps hit value) : paths.length ≤ ps.length :=
  packing source mix witnesses blockers incompatible ps hit value v
theorem size : paths.length = 12 := rfl
end stream
#print axioms stream.passed
#print axioms stream.allOK
#print axioms stream.upper
#print axioms stream.exactAnswer
#print axioms stream.incompatible
#print axioms stream.minimum
#print axioms stream.size
end Extract23
