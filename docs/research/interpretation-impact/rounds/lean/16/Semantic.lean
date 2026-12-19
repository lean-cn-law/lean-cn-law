namespace Text16
variable {A W M Y : Type}
inductive Phrase (A : Type) where
  | atom (a : A)
  | both (p q : Phrase A)
  | either (p q : Phrase A)
  | exceptIf (p e : Phrase A)
def means (v : A → Prop) : Phrase A → Prop
  | .atom a => v a
  | .both p q => means v p ∧ means v q
  | .either p q => means v p ∨ means v q
  | .exceptIf p e => means v p ∧ ¬ means v e

inductive Code (A : Type) where
  | leaf (b : Bool)
  | test (a : A) (yes no : Code A)
def run (v : A → Bool) : Code A → Bool
  | .leaf b => b
  | .test a y n => if v a then run v y else run v n
def compile : Phrase A → Code A → Code A → Code A
  | .atom a, y,n => .test a y n
  | .both p q, y,n => compile p (compile q y n) n
  | .either p q, y,n => compile p y (compile q y n)
  | .exceptIf p e, y,n => compile p (compile e n y) n

theorem simulation (s : A → Prop) (b : A → Bool)
    (hs : ∀ a, b a = true ↔ s a) (p : Phrase A) (y n : Code A) :
    run b (compile p y n) = true ↔
      (means s p ∧ run b y = true) ∨ (¬ means s p ∧ run b n = true) := by
  induction p generalizing y n with
  | atom a =>
    simp only [compile,run,means]
    split <;> grind
  | both p q hp hq => rw [compile,hp,hq,means]; grind
  | either p q hp hq => rw [compile,hp,hq,means]; grind
  | exceptIf p q hp hq => rw [compile,hp,hq,means]; grind

def accept (b : A → Bool) (p : Phrase A) :=
  run b (compile p (.leaf true) (.leaf false))
theorem faithful (s : A → Prop) (b : A → Bool)
    (hs : ∀ a, b a = true ↔ s a) (p : Phrase A) :
    accept b p = true ↔ means s p := by
  simpa [run,accept] using simulation s b hs p (.leaf true) (.leaf false)

-- Atomic faithfulness is both necessary and sufficient for all source expressions.
theorem iffAtoms (s : A → Prop) (b : A → Bool) :
    (∀ p, accept b p = true ↔ means s p) ↔ (∀ a, b a = true ↔ s a) := by
  refine ⟨fun h a => ?_,fun h p => faithful s b h p⟩
  simpa [accept,compile,run,means] using h (.atom a)

-- A joint candidate must carry the same reading through every atom.
theorem answers (valid : W → Prop) (pool : M → Prop) (rel : M → W → Prop)
    (s : W → A → Prop) (b : M → A → Bool) (rule : Y → Phrase A)
    (covers : ∀ w, valid w → ∃ m, pool m ∧ rel m w)
    (ground : ∀ m, pool m → ∃ w, valid w ∧ rel m w)
    (atoms : ∀ m w, pool m → valid w → rel m w → ∀ a, b m a = true ↔ s w a) :
    ∀ y, (∃ m, pool m ∧ accept (b m) (rule y) = true) ↔
      JointSet.Ans valid (fun w z => means (s w) (rule z)) y := by
  apply JointSet.assemble valid (fun w z => means (s w) (rule z))
    (fun m w => pool m ∧ valid w ∧ rel m w)
    (fun m y => pool m ∧ accept (b m) (rule y) = true)
  · intro w
    constructor
    · intro v
      obtain ⟨m,h,r⟩ := covers w v
      exact ⟨m,h,v,r⟩
    · rintro ⟨m,_,v,_⟩; exact v
  · rintro m y ⟨h,u⟩
    obtain ⟨w,v,r⟩ := ground m h
    exact ⟨w,⟨h,v,r⟩,(faithful _ _ (atoms _ _ h v r) _).mp u⟩
  · rintro m w y ⟨h,v,r⟩ u
    exact ⟨h,(faithful _ _ (atoms _ _ h v r) _).mpr u⟩

-- A slot is fixed or open. The independent specification is an inductive relation.
inductive Fits : List (Option Bool) → List Bool → Prop where
  | nil : Fits [] []
  | next {h hs b bs} (here : h = none ∨ h = some b) (tail : Fits hs bs) :
      Fits (h::hs) (b::bs)
def opts : Option Bool → List Bool
  | none => [false,true]
  | some b => [b]
def generate : List (Option Bool) → List (List Bool)
  | [] => [[]]
  | h::hs => (opts h).flatMap (fun b => (generate hs).map (fun bs => b::bs))
theorem memOpts (h : Option Bool) (b : Bool) :
    b ∈ opts h ↔ h = none ∨ h = some b := by
  cases h with
  | none => cases b <;> decide
  | some t => cases t <;> cases b <;> decide
theorem generateIff (ds : List (Option Bool)) (x : List Bool) :
    x ∈ generate ds ↔ Fits ds x := by
  induction ds generalizing x with
  | nil =>
    constructor
    · intro e; have : x = [] := by simpa [generate] using e
      subst x; exact .nil
    · intro e; cases e; simp [generate]
  | cons h hs ih =>
    rw [generate,List.mem_flatMap]
    constructor
    · rintro ⟨b,hb,hx⟩
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp hx
      exact .next ((memOpts _ _).mp hb) ((ih t).mp mt)
    · intro e
      cases e with
      | next h1 ht => exact ⟨_,(memOpts _ _).mpr h1,List.mem_map.mpr ⟨_,(ih _).mpr ht,rfl⟩⟩

def candidates (ds : List (Option Bool)) (ok : List Bool → Bool) :=
  (generate ds).filter ok
theorem filtered (ds : List (Option Bool)) (ok : List Bool → Bool) (law : List Bool → Prop)
    (h : ∀ x, Fits ds x → (ok x = true ↔ law x)) (x : List Bool) :
    x ∈ candidates ds ok ↔ Fits ds x ∧ law x := by
  rw [candidates,List.mem_filter,generateIff]
  exact ⟨fun ⟨u,v⟩ => ⟨u,(h x u).mp v⟩,fun ⟨u,v⟩ => ⟨u,(h x u).mpr v⟩⟩

theorem executable (ds : List (Option Bool)) (ok : List Bool → Bool) (law : List Bool → Prop)
    (h : ∀ x, Fits ds x → (ok x = true ↔ law x))
    (s : List Bool → A → Prop) (b : List Bool → A → Bool) (rule : Y → Phrase A)
    (atoms : ∀ x, Fits ds x → law x → ∀ a, b x a = true ↔ s x a) (y : Y) :
    (candidates ds ok).any (fun x => accept (b x) (rule y)) = true ↔
      ∃ x, Fits ds x ∧ law x ∧ means (s x) (rule y) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x,u,v⟩
    obtain ⟨p,q⟩ := (filtered ds ok law h x).mp u
    exact ⟨x,p,q,(faithful _ _ (atoms x p q) _).mp v⟩
  · rintro ⟨x,p,q,v⟩
    exact ⟨x,(filtered ds ok law h x).mpr ⟨p,q⟩,(faithful _ _ (atoms x p q) _).mpr v⟩
end Text16

#print axioms Text16.simulation
#print axioms Text16.faithful
#print axioms Text16.iffAtoms
#print axioms Text16.answers
#print axioms Text16.memOpts
#print axioms Text16.generateIff
#print axioms Text16.filtered
#print axioms Text16.executable
