import Cells57
namespace Grammar57
open Cells57
variable {cuts : List Nat}

def run : Rule cuts → Nat → Bool
  | .ge t, x => decide (t.val ≤ x)
  | .le t, x => decide (x ≤ t.val)
  | .conj p q, x => run p x && run q x
  | .disj p q, x => run p x || run q x
  | .neg p, x => !(run p x)
  | .except p q, x => run p x && !(run q x)

theorem faithful (x : Nat) (r : Rule cuts) : run r x = true ↔ evalAt r x := by
  induction r with
  | ge t => simp [run,evalAt]
  | le t => simp [run,evalAt]
  | conj p q a b => simp [run,evalAt,a,b]
  | disj p q a b => simp [run,evalAt,a,b]
  | neg p a => simp [run,evalAt,← a]
  | except p q a b => simp [run,evalAt,← a,← b]

def code (p : Rule cuts) := (0::points cuts).map (run p)
theorem sameCode (p q : Rule cuts) : code p = code q ↔ evalAt p = evalAt q := by
  rw [← Class57.liftCheck _ _ (representatives cuts) _ _ (structural p) (structural q)]
  unfold code
  rw [List.map_inj_left]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro _
  rw [propext (faithful x p).symm,propext (faithful x q).symm]
  cases run p x <;> cases run q x <;> simp

def Has (l : List (Rule cuts)) (r : Rule cuts) := ∃ q, q ∈ l ∧ code r = code q
def Seal (l : List (Rule cuts)) :=
  (∀ t : Cut cuts, Has l (.ge t) ∧ Has l (.le t)) ∧
  (∀ p, p ∈ l → Has l (.neg p)) ∧
  ∀ p, p ∈ l → ∀ q, q ∈ l → Has l (.conj p q) ∧ Has l (.disj p q) ∧ Has l (.except p q)

theorem hasMeaning (l : List (Rule cuts)) (r : Rule cuts) :
    Has l r ↔ ∃ q, q ∈ l ∧ evalAt r = evalAt q :=
  exists_congr fun q => and_congr_right fun _ => sameCode r q

theorem transport {l : List (Rule cuts)} {p q : Rule cuts}
    (h : Has l q) (e : evalAt p = evalAt q) : Has l p := by
  obtain ⟨z,m,a⟩ := h
  exact ⟨z,m,((sameCode _ _).mpr e).trans a⟩

-- All occurrences below quantify only over constants or representatives already stored.
theorem check (l : List (Rule cuts)) : Seal l ↔ ∀ r, Has l r := by
  constructor
  · rintro ⟨atoms,un,bin⟩ r
    induction r with
    | ge t => exact (atoms t).1
    | le t => exact (atoms t).2
    | neg p a =>
      obtain ⟨u,mu,eu⟩ := (hasMeaning l p).mp a
      exact transport (un u mu) (funext fun x => by simp only [evalAt,eu])
    | conj p q a b =>
      obtain ⟨u,mu,eu⟩ := (hasMeaning l p).mp a
      obtain ⟨v,mv,ev⟩ := (hasMeaning l q).mp b
      exact transport (bin u mu v mv).1 (funext fun x => by simp only [evalAt,eu,ev])
    | disj p q a b =>
      obtain ⟨u,mu,eu⟩ := (hasMeaning l p).mp a
      obtain ⟨v,mv,ev⟩ := (hasMeaning l q).mp b
      exact transport (bin u mu v mv).2.1 (funext fun x => by simp only [evalAt,eu,ev])
    | except p q a b =>
      obtain ⟨u,mu,eu⟩ := (hasMeaning l p).mp a
      obtain ⟨v,mv,ev⟩ := (hasMeaning l q).mp b
      exact transport (bin u mu v mv).2.2 (funext fun x => by simp only [evalAt,eu,ev])
  · exact fun g => ⟨fun _ => ⟨g _,g _⟩,fun _ _ => g _,fun _ _ _ _ => ⟨g _,g _,g _⟩⟩

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem wordsSize (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]
    omega

theorem coversWords (l : List Bool) : l ∈ words l.length := by
  induction l with
  | nil => simp [words]
  | cons b t ih =>
    rw [List.length_cons,words]
    cases b
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

theorem candidates (r : Rule cuts) : code r ∈ words (1+2*cuts.length) := by
  have m := coversWords (code r)
  have e : (code r).length = 1+2*cuts.length := by rw [code,List.length_map,budget]
  exact e ▸ m

-- Information about a *real* interpretation set must arrive independently.
-- One-sided embedding gives only a trusted upper envelope.
theorem externalUpper {I : Type} (law : I → Nat → Prop)
    (basis : ∀ i, ∃ r : Rule cuts, law i = evalAt r) (l : List (Rule cuts)) (ok : Seal l) :
    ∀ i, ∃ q, q ∈ l ∧ law i = evalAt q := by
  intro i
  obtain ⟨r,e⟩ := basis i
  obtain ⟨q,m,w⟩ := (hasMeaning l r).mp ((check l).mp ok r)
  exact ⟨q,m,e.trans w⟩

theorem entries {I : Type} (law : I → Nat → Prop) (l : List (Rule cuts))
    (ok : Seal l) (basis : ∀ i, ∃ r : Rule cuts, law i = evalAt r)
    (licensed : ∀ q, q ∈ l → ∃ i, evalAt q = law i) :
    ∀ f, (∃ i, law i = f) ↔ ∃ q, q ∈ l ∧ evalAt q = f := by
  intro f
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨q,m,e⟩ := externalUpper law basis l ok i
    exact ⟨q,m,e.symm⟩
  · rintro ⟨q,m,rfl⟩
    obtain ⟨i,e⟩ := licensed q m
    exact ⟨i,e.symm⟩
end Grammar57
#print axioms Grammar57.faithful
#print axioms Grammar57.sameCode
#print axioms Grammar57.hasMeaning
#print axioms Grammar57.transport
#print axioms Grammar57.check
#print axioms Grammar57.wordsSize
#print axioms Grammar57.coversWords
#print axioms Grammar57.candidates
#print axioms Grammar57.externalUpper
#print axioms Grammar57.entries
