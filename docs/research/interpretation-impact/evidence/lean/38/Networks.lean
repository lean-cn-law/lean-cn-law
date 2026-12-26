namespace Networks38
open Fault38 Upper38
variable {H G Q A R : Type}

/-- Any one defective root. Extra roots have no effect unless the report depends on them.
A clean run is also possible when some root is admitted but acts honestly. -/
def one (d : Q → R → Prop) (_ : H) (bad : Q → Prop) :=
  ∃ r, bad = fun q => d q r

theorem oneExact (s : H → Prop) (g : H → G) (f : H → Q → A)
    (live : Q → Prop) (d : Q → R → Prop) :
    safe s g f live (one d) ↔
      ∀ h t, s h → s t → g h ≠ g t → ∀ i j, ∃ q, live q ∧ ¬d q i ∧ ¬d q j ∧ f h q ≠ f t q := by
  rw [criterion]
  constructor
  · intro test h t hs ht diff i j
    exact test h t hs ht diff _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  · rintro test h t hs ht diff _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    exact test h t hs ht diff i j

/-- A forbidden profile can only be removed if each single root leaves
at least one sound refutation. -/
theorem exclusion (scope : H → Prop) (a : Q → H → Prop) (d : Q → R → Prop)
    (x : H) (hs : scope x) :
    ¬bound scope a (one d x) x ↔ ∀ i, ∃ q, ¬d q i ∧ ¬a q x := by
  rw [reject _ _ _ _ hs]
  constructor
  · exact fun away i => away _ ⟨i,rfl⟩
  · rintro each _ ⟨i,rfl⟩
    exact each i

/-- Oriented endpoints canonically represent six two-source channels. -/
abbrev Edge := Fin 4 × Fin 4
def selected (q : Edge) := q.1 < q.2
def depends (q : Edge) (r : Fin 4) := r = q.1 ∨ r = q.2
def report (h : Bool) (_ : Edge) := h

theorem spare : ∀ i j : Fin 4, ∃ a b : Fin 4, a < b ∧
    i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b := by decide

theorem privatePair : ∀ a b : Fin 4, a < b → ∃ i j : Fin 4,
    ∀ c d : Fin 4, c < d → i ≠ c → i ≠ d → j ≠ c → j ≠ d → c = a ∧ d = b := by decide

theorem fourRoots (active : Edge → Prop) (valid : ∀ q, active q → selected q) :
    safe (fun _ => True) id report active (one depends) ↔
      ∀ q, selected q → active q := by
  rw [oneExact]
  constructor
  · intro good
    rintro ⟨a,b⟩ ok
    obtain ⟨i,j,uniq⟩ := privatePair a b ok
    obtain ⟨⟨c,d⟩,mem,l,r,_⟩ := good false true trivial trivial Bool.false_ne_true i j
    obtain ⟨rfl,rfl⟩ := uniq c d (valid _ mem) (fun u => l (.inl u)) (fun u => l (.inr u))
      (fun u => r (.inl u)) (fun u => r (.inr u))
    exact mem
  · intro all h t _ _ ne i j
    obtain ⟨a,b,k,u,v,z,w⟩ := spare i j
    exact ⟨(a,b),all _ k,fun p => p.elim u v,fun p => p.elim z w,ne⟩

theorem noThreeDisjoint :
    ∀ a b c d e f : Fin 4, a < b → c < d → e < f →
      a = c ∨ a = d ∨ b = c ∨ b = d ∨ a = e ∨ a = f ∨ b = e ∨ b = f ∨
      c = e ∨ c = f ∨ d = e ∨ d = f := by
  intro a b c d e f ab cd ef
  have five : ∀ a b c d e : Fin 4, a < b → c < d →
      a = c ∨ a = d ∨ b = c ∨ b = d ∨ a = e ∨ b = e ∨ c = e ∨ d = e := by decide
  have h := five a b c d e ab cd
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
    (Or.imp_right fun h => Or.inr (Or.imp_right (fun k => Or.inr
      (Or.imp_right (fun p => Or.inr (Or.inl p)) k)) h))))) h
end Networks38

#print axioms Networks38.oneExact
#print axioms Networks38.exclusion
#print axioms Networks38.spare
#print axioms Networks38.privatePair
#print axioms Networks38.fourRoots
#print axioms Networks38.noThreeDisjoint
