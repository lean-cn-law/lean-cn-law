import Receipt51
namespace Ledger51
open Text31 Source48 Books51 Verify51 Receipt51 Evidence45 ByKey46 Source42
variable {K J W V Q B L : Type} (D : W → Prop) (law : W → Claim K → Prop)
  (b : W → Book K J) (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
  (names : List Head)
abbrev Entry := State D R × Query names
def reps := ∃ xs : List (State D R),
  ∀ x : State D R, ∃ y ∈ xs, packet v S x.val = packet v S y.val
def rowLabel (x : Entry D R names) := decide (x.2.val ∈ outputs (b x.1.val.1))
def rows (xs : List (State D R)) :=
  (xs.flatMap fun x => names.attach.map fun a => (x,a)).map
    fun y => (y,rowLabel D b R names y)

variable (label : Entry D R names → L)
def keys := ∀ x y, label x = label y ↔
  packet v S x.1.val = packet v S y.1.val ∧ x.2 = y.2
def file (xs : List (State D R)) : File (Entry D R names) L :=
  ⟨label,rows D b R names xs⟩

theorem clean (fit : ∀ x, D x → Fit (law x) (b x)) (xs : List (State D R)) :
    Master47.faithful (target D law R names) (file D b R names label xs) := by
  intro u m
  obtain ⟨x,_,e⟩ := List.mem_map.mp m
  subst u
  change answer law x.1.val.1 x.2.val ↔ rowLabel D b R names x = true
  rw [rowLabel,decide_eq_true_eq]
  exact Iff.of_eq (congrFun (bookExact _ _ (fit _ x.1.property.1)).symm x.2.val)

variable [DecidableEq L] (seed : L) (rules : List (F L))
def certified := ∃ d : File (Entry D R names) L, d.key = label ∧
  matchesFile d (Master47.goal (target D law R names)) ∧
  certificate d seed rules (Master47.goal (target D law R names))
    (Master47.goal (target D law R names))

theorem record (k : keys D v R S names label)
    (xs : List (State D R))
    (rep : ∀ x : State D R, ∃ y ∈ xs, packet v S x.val = packet v S y.val) :
    ∀ x, seen (file D b R names label xs) true x = true ∨
      seen (file D b R names label xs) false x = true := by
  rintro ⟨x,a⟩
  obtain ⟨y,m,e⟩ := rep x
  have row : ((y,a),rowLabel D b R names (y,a)) ∈ (file D b R names label xs).rows :=
    List.mem_map.mpr ⟨(y,a),List.mem_flatMap.mpr ⟨y,m,
      List.mem_map.mpr ⟨a,by simp,rfl⟩⟩,rfl⟩
  have h := (seenIff (file D b R names label xs) (rowLabel D b R names (y,a)) (x,a)).mpr
    ⟨_,row,(k (x,a) (y,a)).mpr ⟨e,rfl⟩,rfl⟩
  cases t : rowLabel D b R names (y,a)
  · exact Or.inr (t ▸ h)
  · exact Or.inl (t ▸ h)

/-- With a nonempty head catalog, a faithful finite signed file exists iff
the observation classes have finite representatives and are answer-stable. -/
theorem realizable (fit : ∀ x, D x → Fit (law x) (b x))
    (cat : ∀ x, D x → namesAll names (b x))
    (k : keys D v R S names label) (a : Query names) :
    certified D law R names label seed rules ↔
      reliable D (answer law) v R S ∧ reps D v R S := by
  have keep : ∀ x, D x → ∀ h, answer law x h → h ∈ names := by
    intro x dx h v
    exact memberTitle names (b x) (cat _ dx) h
      ((Iff.of_eq (congrFun (bookExact _ _ (fit x dx)) h)).mpr v)
  have link := onStates D law v R S names keep
  constructor
  · rintro ⟨d,e,m,c⟩
    have keyOK : Master47.coherent (Receipt51.read D R) S (prior D v R) d := by
      intro x y
      rw [e]
      exact k x y
    have stable := (Master47.fileIff _ _ _ _ _ keyOK m.2).mp m
    refine ⟨link.mpr stable,d.rows.map (fun t => t.1.1),?_⟩
    intro x
    have h := (Master47.certIffSeen d seed rules m).mp c (x,a)
    have h' : ∃ bit, seen d bit (x,a) = true :=
      h.elim (fun t => ⟨true,t⟩) (fun t => ⟨false,t⟩)
    obtain ⟨bit,r⟩ := h'
    obtain ⟨u,ur,eq,_⟩ := (seenIff d bit _).mp r
    exact ⟨u.1.1,List.mem_map.mpr ⟨u,ur,rfl⟩,((keyOK _ _).mp eq).1⟩
  · rintro ⟨safe,xs,w⟩
    let d := file D b R names label xs
    have keyOK : Master47.coherent (Receipt51.read D R) S (prior D v R) d := k
    have trusted := (Master47.fileIff _ _ _ _ _ keyOK (clean D law b R names label fit xs)).mpr
      (link.mp safe)
    exact ⟨d,rfl,trusted,(Master47.certIffSeen _ _ _ trusted).mpr
      (record D b v R S names label k xs w)⟩
end Ledger51

#print axioms Ledger51.clean
#print axioms Ledger51.record
#print axioms Ledger51.realizable
