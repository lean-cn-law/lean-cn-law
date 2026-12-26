namespace Space17
open Ground17
variable {A I : Type}
structure Veto (A : Type) where
  trigger : A
  targets : List A
  deriving Repr
def Blocks (refute : A → Prop) (vs : List (Veto A)) (xs : List A) :=
  ∃ v ∈ vs, refute v.trigger ∧ ∀ x ∈ v.targets, x ∈ xs
-- The independent specification uses membership in finite proof trees.
def Fits (tag : A → Option I) (keys : List I) (vs : List (Veto A))
    (support refute : A → Prop) (xs : List A) :=
  xs.map tag = keys.map some ∧ (∀ x ∈ xs, support x) ∧ ¬Blocks refute vs xs
def LegalIn (tag : A → Option I) (keys : List I) (vs : List (Veto A))
    (b : List (Rule A)) := Fits tag keys vs (Proved b) (Proved b)
theorem more {tag : A → Option I} {keys : List I} {vs : List (Veto A)}
    {s r t u : A → Prop} {xs : List A}
    (p : ∀ a, s a → t a) (n : ∀ a, u a → r a)
    (h : Fits tag keys vs s r xs) : Fits tag keys vs t u xs := by
  refine ⟨h.1,fun a m => p a (h.2.1 a m),?_⟩
  rintro ⟨v,m,e,c⟩
  exact h.2.2 ⟨v,m,n _ e,c⟩

variable [DecidableEq I] [DecidableEq A]
def pick (tag : A → Option I) (pool : List A) : List I → List (List A)
  | [] => [[]]
  | i::is =>
    let tail := pick tag pool is
    (pool.filter (fun a => decide (tag a = some i))).flatMap
      (fun a => tail.map (List.cons a))
omit [DecidableEq A] in
theorem pickIff (tag : A → Option I) (pool : List A) (keys : List I) (xs : List A) :
    xs ∈ pick tag pool keys ↔ xs.map tag = keys.map some ∧ ∀ x ∈ xs, x ∈ pool := by
  induction keys generalizing xs with
  | nil => cases xs <;> simp [pick]
  | cons i is ih =>
    cases xs with
    | nil => simp [pick]
    | cons x ys =>
      simp only [pick,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,List.mem_map,
        List.cons.injEq,List.map_cons,List.mem_cons]
      constructor
      · rintro ⟨a,⟨m,e⟩,z,p,rfl,rfl⟩
        obtain ⟨c,d⟩ := (ih z).mp p
        exact ⟨⟨e,c⟩,fun w u => u.elim (fun h => h.symm ▸ m) (d w)⟩
      · rintro ⟨⟨e,c⟩,g⟩
        exact ⟨x,⟨g x (.inl rfl),e⟩,ys,(ih ys).mpr ⟨c,fun a k => g a (.inr k)⟩,rfl,rfl⟩

def banned (neg : List A) (vs : List (Veto A)) (xs : List A) :=
  vs.any (fun v => decide (v.trigger ∈ neg) && v.targets.all (fun a => decide (a ∈ xs)))
theorem bannedIff (neg : List A) (vs : List (Veto A)) (xs : List A) :
    banned neg vs xs = true ↔ Blocks (fun a => a ∈ neg) vs xs := by
  simp [banned,Blocks,List.any_eq_true,List.all_eq_true]
def proposals (tag : A → Option I) (keys : List I) (vs : List (Veto A))
    (positive negative : List (Rule A)) : List (List A) :=
  let neg := close negative
  (pick tag (close positive).eraseDups keys).filter (fun xs => !(banned neg vs xs))

theorem proposalsIff (tag : A → Option I) (keys : List I) (vs : List (Veto A))
    (positive negative : List (Rule A)) (xs : List A) :
    xs ∈ proposals tag keys vs positive negative ↔
      Fits tag keys vs (Proved positive) (Proved negative) xs := by
  have bi : banned (close negative) vs xs = true ↔ Blocks (Proved negative) vs xs := by
    rw [bannedIff]
    simp only [Blocks,closeIff]
  simp only [proposals,List.mem_filter,pickIff,List.mem_eraseDups,closeIff,Fits]
  rw [← bi]
  cases banned (close negative) vs xs <;> simp
def generate (tag : A → Option I) (keys : List I) (vs : List (Veto A))
    (b : List (Rule A)) := proposals tag keys vs b b
theorem exactSpace (tag : A → Option I) (keys : List I) (vs : List (Veto A))
    (b : List (Rule A)) (xs : List A) :
    xs ∈ generate tag keys vs b ↔ LegalIn tag keys vs b xs :=
  proposalsIff _ _ _ _ _ _
end Space17

#print axioms Space17.more
#print axioms Space17.pickIff
#print axioms Space17.bannedIff
#print axioms Space17.proposalsIff
#print axioms Space17.exactSpace
