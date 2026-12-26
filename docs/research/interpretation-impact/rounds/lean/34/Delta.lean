namespace Delta34
inductive Gate where
  | neg
  | guard (b : Bool)
  | alt (b : Bool)
  | defeat (b : Bool)
deriving Repr, DecidableEq
def step : Gate → Bool → Bool
  | .neg, x => !x
  | .guard a, x => a && x
  | .alt a, x => a || x
  | .defeat a, x => a && !x
def live : Gate → Bool
  | .neg => true
  | .guard a | .defeat a => a
  | .alt a => !a
def flip : Gate → Bool
  | .neg | .defeat _ => true
  | _ => false
def run (cs : List Gate) (x : Bool) := cs.foldl (fun b c => step c b) x
def revs (cs : List Gate) := cs.foldr (fun g t => Bool.xor (flip g) t) false
theorem one (g : Gate) (a b : Bool) : step g a ≠ step g b ↔ live g = true ∧ a ≠ b := by
  cases g with
  | neg => cases a <;> cases b <;> decide
  | guard v | alt v | defeat v => cases v <;> cases a <;> cases b <;> decide
theorem sign (g : Gate) (a : Bool) (h : live g = true) :
    step g a = Bool.xor a (flip g) := by
  cases g with
  | neg => cases a <;> rfl
  | guard v | alt v | defeat v =>
    cases v <;> simp [live] at h <;> cases a <;> rfl
theorem visible (cs : List Gate) (a b : Bool) :
    run cs a ≠ run cs b ↔ (∀ g ∈ cs, live g = true) ∧ a ≠ b := by
  induction cs generalizing a b with
  | nil => simp [run]
  | cons g cs ih =>
    change run cs (step g a) ≠ run cs (step g b) ↔ _
    rw [ih,one]
    simp only [List.forall_mem_cons]
    exact ⟨fun ⟨p,q,r⟩ => ⟨⟨q,p⟩,r⟩,fun ⟨⟨q,p⟩,r⟩ => ⟨p,q,r⟩⟩
theorem direction (cs : List Gate) (a : Bool) (h : ∀ g ∈ cs, live g = true) :
    run cs a = Bool.xor a (revs cs) := by
  induction cs generalizing a with
  | nil => cases a <;> rfl
  | cons g cs ih =>
    change run cs (step g a) = Bool.xor a (Bool.xor (flip g) (revs cs))
    rw [ih _ (fun t m => h t (List.mem_cons_of_mem _ m)),sign g a (h g (by simp))]
    cases a <;> cases flip g <;> cases revs cs <;> rfl
theorem relocation (cs : List Gate) :
    (∀ a, run cs (!a) = !(run cs a)) ↔ ∀ g ∈ cs, live g = true := by
  constructor
  · intro h
    have d : run cs (!false) ≠ run cs false := by
      rw [h]
      cases run cs false <;> decide
    exact ((visible _ _ _).mp d).1
  · intro h a
    rw [direction cs _ h,direction cs _ h]
    cases a <;> cases revs cs <;> rfl
def chain (xs : List Bool) (tailBit : Bool) :=
  xs.foldr (fun b rest => b && !rest) tailBit
theorem layer (xs : List Bool) (a b : Bool) :
    chain xs a ≠ chain xs b ↔ (∀ i ∈ xs, i = true) ∧ a ≠ b := by
  induction xs with
  | nil => simp [chain]
  | cons x xs ih =>
    change step (.defeat x) (chain xs a) ≠ step (.defeat x) (chain xs b) ↔ _
    rw [one,ih]
    simp [live,and_assoc]
theorem cut (left right : List Bool) (a : Bool) :
    chain (left ++ right) a = chain left (chain right a) := by simp [chain]
theorem localEdit (left right : List Bool) (a b : Bool) :
    chain (left ++ (a :: right)) false ≠ chain (left ++ (b :: right)) false ↔
      (∀ i ∈ left, i = true) ∧ chain right false = false ∧ a ≠ b := by
  rw [cut,cut,layer]
  change (_ ∧ (a && !(chain right false)) ≠ (b && !(chain right false))) ↔ _
  cases chain right false <;> simp
def nested (p q r : Bool) := p && !(q && !r)
def flat (p q r : Bool) := p && !q && !r
theorem collapse (p q r : Bool) :
    nested p q r ≠ flat p q r ↔ p = true ∧ r = true := by
  cases p <;> cases q <;> cases r <;> decide
theorem unguarded (p q r : Bool) :
    nested p q r ≠ ((p && !q) || r) ↔ p = false ∧ r = true := by
  cases p <;> cases q <;> cases r <;> decide
theorem cancel :
    run [.neg,.neg] true = run [] true ∧ run [.neg] true ≠ run [] true := by decide
theorem joint :
    nested true true false = nested false true false ∧
    nested false true true = nested false true false ∧
    nested true true true ≠ nested false true false := by decide
end Delta34

#print axioms Delta34.one
#print axioms Delta34.sign
#print axioms Delta34.visible
#print axioms Delta34.direction
#print axioms Delta34.relocation
#print axioms Delta34.layer
#print axioms Delta34.cut
#print axioms Delta34.localEdit
#print axioms Delta34.collapse
#print axioms Delta34.unguarded
#print axioms Delta34.cancel
#print axioms Delta34.joint
