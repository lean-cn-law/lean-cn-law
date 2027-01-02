import Admission53
namespace Submit53
open Text31 Source48 Books51 Verify51 Receipt51 Ledger51 Admission53 Evidence45 ByKey46 Source42
variable {K J W V Q B L : Type} (D : W → Prop) (law : W → Claim K → Prop)
  (b : W → Book K J) (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
  (names : List Head) [DecidableEq L] (d : File (Entry D R names) L)
  (seed : L) (rules : List (F L))
def validFile (a : Query names) (u : V) (t : Q → B) :=
  matchesFile d (Master47.goal (target D law R names)) ∧
  certificate d seed rules (Master47.goal (target D law R names))
    (Master47.goal (target D law R names)) ∧ matching D v R S names d a u t
def labelled := Master47.faithful (target D law R names) d
def complete := ∀ x, seen d true x = true ∨ seen d false x = true

/-- The actual file must have correct signs, cover every requested key
and exhibit the observation. Existence of a different file cannot suffice. -/
theorem submitted (fit : ∀ x, D x → Fit (law x) (b x))
    (cat : ∀ x, D x → namesAll names (b x))
    (k : keys D v R S names d.key) (a : Query names) (u : V) (t : Q → B) :
    validFile D law v R S names d seed rules a u t ↔
      reliable D (answer law) v R S ∧ labelled D law R names d ∧ complete D R names d ∧
      ∃ x, admits D v R S x u t := by
  have keep : ∀ x, D x → ∀ h, answer law x h → h ∈ names := by
    intro x dx h m
    exact memberTitle names (b x) (cat _ dx) h
      ((Iff.of_eq (congrFun (bookExact _ _ (fit _ dx)) h)).mpr m)
  have link := onStates D law v R S names keep
  have good : Master47.coherent (Receipt51.read D R) S (prior D v R) d := k
  constructor
  · rintro ⟨m,c,y,_,_,v0,e⟩
    exact ⟨link.mpr ((Master47.fileIff _ _ _ _ _ good m.2).mp m),m.2,
       (Master47.certIffSeen d seed rules m).mp c,
       y.1.1.val.1,y.1.1.property.1,v0,y.1.1.val.2,y.1.1.property.2,e⟩
  · rintro ⟨safe,l,full,x,dx,vx,s,rs,eq⟩
    have m := (Master47.fileIff _ _ _ _ _ good l).mpr (link.mp safe)
    refine ⟨m,(Master47.certIffSeen _ _ _ m).mpr full,?_⟩
    let w : State D R := ⟨(x,s),dx,rs⟩
    have h : ∃ bit, seen d bit (w,a) = true :=
      (full (w,a)).elim (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)
    obtain ⟨bit,seenRow⟩ := h
    obtain ⟨y,my,e,_⟩ := (seenIff d bit _).mp seenRow
    obtain ⟨kp,qa⟩ := (k _ _).mp e
    obtain ⟨fv,obs⟩ := (Separate47.sameKey _ _ _ _ _).mp kp
    exact ⟨y,my,qa.symm,fv.symm.trans vx,fun q sq => (obs q sq).symm.trans (eq q sq)⟩

/-- Check each submitted sign and reject contrary labels; a successful
lookup alone cannot detect contradictory duplicates. -/
def labelsOK := d.rows.all fun y => decide (rowLabel D b R names y.1 = y.2)

omit [DecidableEq L] in
theorem checksLabels (fit : ∀ x, D x → Fit (law x) (b x)) :
    labelsOK D b R names d = true ↔ labelled D law R names d := by
  have e (x : Entry D R names) :
      target D law R names x.1 x.2 ↔ rowLabel D b R names x = true := by
    rw [rowLabel,decide_eq_true_eq]
    exact Iff.of_eq (congrFun (bookExact _ _ (fit _ x.1.property.1)).symm x.2.val)
  rw [labelsOK,List.all_eq_true]
  constructor
  · intro test y m
    exact (e y.1).trans (by rw [of_decide_eq_true (test y m)])
  · intro h y m
    have bit := (e y.1).symm.trans (h y m)
    apply decide_eq_true
    cases t : rowLabel D b R names y.1 <;> cases v : y.2 <;> simp [t,v] at bit ⊢
end Submit53

#print axioms Submit53.submitted
#print axioms Submit53.checksLabels
