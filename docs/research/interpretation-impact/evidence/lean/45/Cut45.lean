import Evidence45
namespace Cut45
open Evidence45 Synthesis44 Bridge42 Source42 Back42 Forward43
variable {A K : Type} [DecidableEq K] (d : File A K) (xs : List A)

def marks := [(xs.filter (seen d false)).map Mark.ban]

theorem acceptIff (t : A → Bool) :
    accepts t (marks d xs) ↔ ∀ x ∈ xs, seen d false x = true → t x = false := by
  simp only [accepts,marks,List.mem_singleton,exists_eq_left]
  constructor
  · intro h x m e
    exact h (.ban x) (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨m,e⟩,rfl⟩)
  · intro h j hj
    obtain ⟨x,f,rfl⟩ := List.mem_map.mp hj
    exact h x (List.mem_filter.mp f).1 (List.mem_filter.mp f).2

theorem possible : accepts (high d) (marks d xs) := by
  rw [acceptIff]
  intro x _ h
  simp [high,h]

variable [DecidableEq A] (a : A) (p : List (F A)) (r : A → Prop)
def splitTest :=
  let f := build a (marks d xs)
  emptyOn (synth f p) r ∧ emptyOn (except f (synth f p)) r

theorem concrete :
    splitTest d xs a p r ↔ ∀ x, ¬r x → x ∈ xs ∧ seen d false x = true := by
  unfold splitTest
  dsimp only
  rw [← checkResidual,Unified.auditIff]
  constructor
  · intro test x n
    apply Classical.byContradiction
    intro e
    let t := fun y => decide (y = x)
    have ok : accepts t (marks d xs) := by
      rw [acceptIff]
      intro y m b
      have ne : y ≠ x := fun eq => e (eq ▸ (show y ∈ xs ∧ seen d false y = true from ⟨m,b⟩))
      simp [t,ne]
    have w := (generated _ a _).mpr ok
    have z := (solve (both (build a (marks d xs)) (.atom x)) true).mpr
      ⟨t,by simp [conjunction,w,eval,t]⟩
    exact Bool.false_ne_true ((test x n).symm.trans z)
  · intro yes x n
    cases b : can (both (build a (marks d xs)) (.atom x)) true with
    | false => rfl
    | true =>
      obtain ⟨t,h⟩ := (solve _ _).mp b
      rw [conjunction,Bool.and_eq_true,eval] at h
      have m := (acceptIff d xs t).mp ((generated _ a _).mp h.1)
      exact (Bool.false_ne_true ((m x (yes x n).1 (yes x n).2).symm.trans h.2)).elim

theorem robust {t : A → Prop} (trust : matchesFile d t) :
    splitTest d xs a p r ↔
      (∀ x, ¬r x → x ∈ xs) ∧ (∀ u, matchesFile d u → ∀ x, u x → r x) := by
  rw [concrete,exactO5 d trust r]
  exact ⟨fun h => ⟨fun x n => (h x n).1,fun x n => (h x n).2⟩,
    fun h x n => ⟨h.1 x n,h.2 x n⟩⟩

theorem minimum {t : A → Prop} (trust : matchesFile d t)
    (ok : ∀ u, matchesFile d u → ∀ x, u x → r x)
    (all : ∀ x, ¬r x → x ∈ xs) (y : A) (missing : ¬r y) :
    splitTest d xs a p r ∧ ¬splitTest d (xs.filter (· != y)) a p r := by
  refine ⟨(robust d xs a p r trust).mpr ⟨all,ok⟩,?_⟩
  intro h
  have bad := ((concrete d _ a p r).mp h y missing).1
  simp at bad
end Cut45

#print axioms Cut45.acceptIff
#print axioms Cut45.possible
#print axioms Cut45.concrete
#print axioms Cut45.robust
#print axioms Cut45.minimum
