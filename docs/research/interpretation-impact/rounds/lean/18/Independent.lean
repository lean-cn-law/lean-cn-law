import Std
namespace Independent18
variable {A R D : Type}
-- The generator receives no incumbent list.
def grid : List (List A) → List (List A)
  | [] => [[]]
  | row :: rest => row.flatMap (fun x => (grid rest).map (List.cons x))
def aligns : List (List A) → List A → Prop
  | [], [] => True
  | row::rs, x::xs => x ∈ row ∧ aligns rs xs
  | _, _ => False
theorem gridIff (rows : List (List A)) (xs : List A) :
    xs ∈ grid rows ↔ aligns rows xs := by
  induction rows generalizing xs with
  | nil => cases xs <;> simp [grid,aligns]
  | cons row rest ih =>
    cases xs with
    | nil => simp [grid,aligns]
    | cons x xs =>
      simp only [grid,List.mem_flatMap,List.mem_map,List.cons.injEq,aligns]
      constructor
      · rintro ⟨y,h,t,m,rfl,rfl⟩
        exact ⟨h,(ih t).mp m⟩
      · rintro ⟨h,t⟩
        exact ⟨x,h,xs,(ih xs).mpr t,rfl,rfl⟩

def make (rows : List (List A)) (ok : List A → Bool) := (grid rows).filter ok
theorem makeIff (rows : List (List A)) (ok : List A → Bool) (x : List A) :
    x ∈ make rows ok ↔ aligns rows x ∧ ok x = true := by
  simp only [make,List.mem_filter,gridIff]

-- Per-coordinate agreement cannot replace realizability of a whole row.
theorem realize (rows : List (List A)) (ok : List A → Bool) (p : R → Prop) (view : R → List A)
    (noLoss : ∀ r, p r → aligns rows (view r) ∧ ok (view r) = true)
    (joint : ∀ x, aligns rows x → ok x = true → ∃ r, p r ∧ view r = x)
    (x : List A) : x ∈ make rows ok ↔ ∃ r, p r ∧ view r = x := by
  rw [makeIff]
  exact ⟨fun h => joint x h.1 h.2,fun ⟨r,h,e⟩ => e ▸ noLoss r h⟩

def lost (p l r : A → Prop) (x : A) := p x ∧ ¬ l x ∧ ¬ r x
def sub (p q : A → Prop) := ∀ x, p x → q x
theorem interval (lo hi l r : A → Prop) (bound : sub lo hi) (x : A) :
    (lost lo l r x ↔ ∀ p, sub lo p → sub p hi → lost p l r x) ∧
    (lost hi l r x ↔ ∃ p, sub lo p ∧ sub p hi ∧ lost p l r x) := by
  exact ⟨⟨fun h _ a _ => ⟨a x h.1,h.2⟩,fun h => h lo (fun _ z => z) bound⟩,
    ⟨fun h => ⟨hi,bound,fun _ z => z,h⟩,fun ⟨_,_,a,h⟩ => ⟨a x h.1,h.2⟩⟩⟩
theorem determined (lo hi l r : A → Prop) (bound : sub lo hi) :
    (∀ p q, sub lo p → sub p hi → sub lo q → sub q hi →
        ∀ x, lost p l r x ↔ lost q l r x) ↔
      ∀ x, hi x → ¬l x → ¬r x → lo x := by
  constructor
  · intro h x top a b
    exact ((h hi lo bound (fun _ z => z) (fun _ z => z) bound x).mp ⟨top,a,b⟩).1
  · intro h p q lp ph lq qh x
    exact ⟨fun z => ⟨lq x (h x (ph x z.1) z.2.1 z.2.2),z.2⟩,
           fun z => ⟨lp x (h x (qh x z.1) z.2.1 z.2.2),z.2⟩⟩

-- Stronger than checking one pair: all choices of the two audited lists.
theorem universal (p w : A → Prop) (valid : sub w p) :
    (∀ l r, (∃ x, lost p l r x) → ∃ x, lost w l r x) ↔
      (∀ x, p x ↔ w x) := by
  constructor
  · intro h x
    refine ⟨?_,valid _⟩
    intro m
    obtain ⟨z,a,b,_⟩ := h (fun t => t ≠ x) (fun t => t ≠ x)
      ⟨x,m,fun e => e rfl,fun e => e rfl⟩
    exact (Classical.byContradiction b : z = x) ▸ a
  · rintro h _ _ ⟨x,a,b⟩
    exact ⟨x,(h x).mp a,b⟩
theorem blind (det : (Bool → Prop) → (Bool → Prop) → Prop) :
    ¬∀ p l r, (det l r ↔ ∃ x, lost p l r x) := by
  intro h
  let only := fun x : Bool => x = true
  have alarm := (h (fun _ => True) only only).mpr ⟨false,trivial,by decide,by decide⟩
  obtain ⟨_,a,b,_⟩ := (h only only only).mp alarm
  exact b a

-- One evidence path is a conjunction. Alternatives are disjunctive.
def live (paths : List (List D)) (fail : List D) :=
  ∃ path ∈ paths, ∀ d ∈ path, d ∉ fail
def cut (paths : List (List D)) (fail : List D) :=
  ∀ path ∈ paths, ∃ d ∈ path, d ∈ fail
theorem killed (paths : List (List D)) (fail : List D) :
    ¬ live paths fail ↔ cut paths fail := by
  constructor
  · intro h path m
    exact Classical.byContradiction (fun n => h ⟨path,m,fun d u v => n ⟨d,u,v⟩⟩)
  · rintro h ⟨p,m,u⟩
    obtain ⟨d,v,w⟩ := h p m
    exact u d v w
theorem resilient (paths : List (List D)) (k : Nat) :
    (∀ f, f.length ≤ k → live paths f) ↔
    ∀ f, cut paths f → k < f.length := by
  constructor
  · exact fun h f c => Nat.lt_of_not_ge (fun e => (killed _ _).mpr c (h f e))
  · intro h f e
    exact Classical.byContradiction (fun b => Nat.not_lt_of_ge e (h f ((killed _ _).mp b)))

def diff [DecidableEq A] (external left right : List A) :=
  external.filter (fun x => decide (x ∉ left ∧ x ∉ right))
theorem diffIff [DecidableEq A] (e l r : List A) (x : A) :
    x ∈ diff e l r ↔ lost (fun z => z ∈ e) (fun z => z ∈ l) (fun z => z ∈ r) x := by
  simp [diff,lost]
end Independent18

#print axioms Independent18.gridIff
#print axioms Independent18.makeIff
#print axioms Independent18.realize
#print axioms Independent18.interval
#print axioms Independent18.determined
#print axioms Independent18.universal
#print axioms Independent18.blind
#print axioms Independent18.killed
#print axioms Independent18.resilient
#print axioms Independent18.diffIff
