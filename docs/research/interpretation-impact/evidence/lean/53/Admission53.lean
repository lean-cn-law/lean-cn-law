import Ledger51
namespace Admission53
open Text31 Source48 Books51 Verify51 Receipt51 Ledger51 Evidence45 ByKey46 Source42
variable {K J W V Q B L : Type} (D : W → Prop) (law : W → Claim K → Prop)
  (b : W → Book K J) (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
  (names : List Head) (label : Entry D R names → L)
  [DecidableEq L] (seed : L) (rules : List (F L))
def matching (d : File (Entry D R names) L) (a : Query names) (u : V) (t : Q → B) :=
  ∃ e ∈ d.rows, e.1.2 = a ∧ v e.1.1.val.1 = u ∧ ∀ q, S q → e.1.1.val.2 q = t q
def accepted (a : Query names) (u : V) (t : Q → B) :=
  ∃ d : File (Entry D R names) L, d.key = label ∧
  matchesFile d (Master47.goal (target D law R names)) ∧
  certificate d seed rules (Master47.goal (target D law R names))
    (Master47.goal (target D law R names)) ∧ matching D v R S names d a u t

theorem atObservation (fit : ∀ x, D x → Fit (law x) (b x))
    (cat : ∀ x, D x → namesAll names (b x))
    (k : keys D v R S names label) (a : Query names) (u : V) (t : Q → B) :
    accepted D law v R S names label seed rules a u t ↔
      reliable D (answer law) v R S ∧ reps D v R S ∧ ∃ x, admits D v R S x u t := by
  have f := realizable D law b v R S names label seed rules fit cat k a
  constructor
  · rintro ⟨d,l,m,c,y,h,_,v0,e⟩
    obtain ⟨ok,r⟩ := f.mp ⟨d,l,m,c⟩
    exact ⟨ok,r,y.1.1.val.1,y.1.1.property.1,v0,y.1.1.val.2,y.1.1.property.2,e⟩
  · rintro ⟨ok,r,x,dx,vx,s,rs,eq⟩
    obtain ⟨d,l,m,c⟩ := f.mpr ⟨ok,r⟩
    refine ⟨d,l,m,c,?_⟩
    let w : State D R := ⟨(x,s),dx,rs⟩
    have h := (Master47.certIffSeen d seed rules m).mp c (w,a)
    have h' : ∃ bit, seen d bit (w,a) = true :=
      h.elim (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)
    obtain ⟨bit,seenRow⟩ := h'
    obtain ⟨y,my,e,_⟩ := (seenIff d bit _).mp seenRow
    rw [l] at e
    obtain ⟨kp,qa⟩ := (k _ _).mp e
    obtain ⟨fv,obs⟩ := (Separate47.sameKey _ _ _ _ _).mp kp
    exact ⟨y,my,qa.symm,fv.symm.trans vx,fun q sq => (obs q sq).symm.trans (eq q sq)⟩

/-- An empty feasible domain cannot certify an observation. -/
theorem barren (no : ∀ x, ¬ D x) (a : Query names) (u : V) (t : Q → B) :
    ¬accepted D law v R S names label seed rules a u t := by
  rintro ⟨d,_,_,_,y,_⟩
  exact no _ y.1.1.property.1
end Admission53

#print axioms Admission53.atObservation
#print axioms Admission53.barren
