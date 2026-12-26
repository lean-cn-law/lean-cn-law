import Envelope44
namespace Synthesis44
open Source42 Back42 Forward43 Bridge42 Hull44 Env41 Link41 Source40 Cert40 Text31
variable {A K W X Q T J : Type}

def emptyOn [DecidableEq K] (f : F K) (r : K → Prop) :=
  ∀ x, ¬r x → can (both f (.atom x)) true = false
theorem equivalent [DecidableEq K] (f : F K) (p : List (F K)) (r : K → Prop)
    (done : gap f (synth f p) = false) :
    Unified.exclude f r ↔ emptyOn (synth f p) r := by
  rw [Unified.auditIff]
  have h := (preciseBoth _ _).mp ⟨done,certified f p⟩
  have eq (x : K) : can (both f (.atom x)) true = true ↔
      can (both (synth f p) (.atom x)) true = true := by
    simp only [solve,conjunction,h]
  have same (x : K) : can (both f (.atom x)) true =
      can (both (synth f p) (.atom x)) true := by
    have e := eq x
    cases l : can (both f (.atom x)) true <;>
      cases k : can (both (synth f p) (.atom x)) true <;> simp_all
  simp only [emptyOn,same]

theorem checkResidual [DecidableEq K] (f : F K) (p : List (F K)) (r : K → Prop) :
    Unified.exclude f r ↔ emptyOn (synth f p) r ∧ emptyOn (except f (synth f p)) r := by
  have missing (g : F K) : emptyOn g r ↔ ∀ t, eval t g = true → ∀ x, t x = true → r x :=
    (onlyMissing g r).symm.trans (precise g r)
  change Unified.exclude f r ↔ _
  rw [Unified.auditIff]
  change emptyOn f r ↔ _
  rw [missing,missing,missing]
  constructor
  · intro h
    exact ⟨fun t e => h t ((noGap _ _).mp (certified f p) t e),
      fun t e => h t (by rw [except,conjunction,Bool.and_eq_true] at e; exact e.1)⟩
  · rintro ⟨a,b⟩ t e
    cases k : eval t (synth f p)
    · exact b t (by rw [except,conjunction,eval,e,k]; rfl)
    · exact a t k

theorem jointRelease [DecidableEq (W × Head)] (p : Panel X Q) (law : W → Prop) (code : W → X)
    (target : W → Head → Prop) (d : X → Front T K J)
    (facts : W → J → Prop) (bits : X → J → Bool)
    (e : Evidence p law code)
    (atom : ∀ w, law w → ∀ j, bits (code w) j = true ↔ facts w j)
    (anchor : W × Head) (gs : List (List (Mark (W × Head))))
    (lo hi : W × Head → Bool)
    (pos : Derivation (scope law target) (fun x => hi x = true))
    (neg : Derivation (fun x => ¬scope law target x) (fun x => lo x = false))
    (joint : accepts hi gs)
    (pool : List (F (W × Head)))
    (hit : emptyOn (synth (build anchor gs) pool) (report code d facts))
    (tail : emptyOn (except (build anchor gs) (synth (build anchor gs) pool)) (report code d facts))
    (auth : ∀ w a, law w → code w ∈ p.seed →
      report code d facts (w,a) → lo (w,a) = true)
    (done : pending (emit (fun x => result (d x) (bits x)) p.seed)
      (emit (fun x => result (d x) (bits x)) (Cert40.hi p)) = []) :
    feasible (book (build anchor gs)) ∧
    ∀ a, (∃ w, law w ∧ target w a) ↔ a ∈ emit (fun x => result (d x) (bits x)) p.seed :=
by
  have band := anchored lo hi pos neg
  exact Unified.release p law code target d facts bits e atom anchor gs hi band.2 joint
    ((checkResidual _ pool _).mpr ⟨hit,tail⟩) (fun w a l g h => (band.1 (w,a) (auth w a l g h)).2) done

/- The sub-language of conjunctive signed fact patterns is sufficient for
    every formula in this fixed grammar. -/

def literal (l : Lit K) : F K := if l.2 then .atom l.1 else .neg (.atom l.1)
def pattern (k : K) : Term K → F K
  | [] => topF k
  | l::ls => both (literal l) (pattern k ls)
def basis (k : K) (s : F K) := (cubes s true).map (pattern k)
theorem patternSpec (t : K → Bool) (k : K) (p : Term K) :
    eval t (pattern k p) = true ↔ ∀ l ∈ p, t l.1 = l.2 := by
  induction p with
  | nil => simp [pattern,topOk]
  | cons l p ih =>
    rw [pattern,conjunction,Bool.and_eq_true,ih,List.forall_mem_cons]
    apply and_congr_left
    intro _
    obtain ⟨x,b⟩ := l
    cases b <;> simp [literal,eval]
theorem basisComplete [DecidableEq K] (k : K) (s : F K) :
    gap s (synth s (basis k s)) = false := by
  apply (complete _ _).mpr
  intro t h
  obtain ⟨p,m,b⟩ := (generate t s true).mpr h
  refine ⟨pattern k p,List.mem_map.mpr ⟨p,m,rfl⟩,?_,(patternSpec t k p).mpr b⟩
  intro u e
  exact (generate u s true).mp ⟨p,m,(patternSpec u k p).mp e⟩
theorem basisAudit [DecidableEq K] (k : K) (s : F K) (r : K → Prop) :
    Unified.exclude s r ↔ emptyOn (synth s (basis k s)) r :=
  equivalent s _ r (basisComplete k s)
end Synthesis44

#print axioms Synthesis44.equivalent
#print axioms Synthesis44.checkResidual
#print axioms Synthesis44.jointRelease
#print axioms Synthesis44.patternSpec
#print axioms Synthesis44.basisComplete
#print axioms Synthesis44.basisAudit
