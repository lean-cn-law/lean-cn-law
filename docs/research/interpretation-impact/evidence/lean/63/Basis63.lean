import Stop63
/-!
Global rather than per-input minimisation. A subfamily is fixed before the
facts arrive. It generates every joint output on every admissible row iff it
contains certain roles. A very small test suite recognises this condition only
for deletions from the specified family of formulae.
-/
namespace Basis63
open Cards63 Merits63 Boundary63 Concrete63
variable {M : Scheme → Prop} {l s : Bool}

def sub (M : Scheme → Prop) (l : Bool) := ∀ r, M r → Menu l r
def keep (l : Bool) (M : Scheme → Prop) :=
  (∃ v, M ⟨false,v⟩) ∧ M ⟨true,.substance⟩ ∧ M ⟨true,last l⟩
def full (x : Facts) (l : Bool) (M : Scheme → Prop) :=
  ∀ z, May x (Menu l) z → May x M z
def all (s l : Bool) (M : Scheme → Prop) :=
  ∀ x, Plan63.D s x → full x l M

theorem sufficient (k : keep l M) {x} (a : allowed x) : full x l M := by
  obtain ⟨⟨v,m⟩,i,j⟩ := k
  rintro ⟨p,q⟩ u
  cases p <;> cases q
  · have g := (off ..).mp u
    exact ⟨_,m,by simp [joint,output,g]⟩
  · exact (reject _ _ u).elim
  · obtain ⟨g,f⟩ := (clean a l).mp u
    exact ⟨_,i,by simp [joint,output,g,f,consent]⟩
  · obtain ⟨g,f⟩ := (blocked a l).mp u
    exact ⟨_,j,by simp [joint,output,g,f]⟩

/-- Relative to hidden, the three process coordinates jointly change one procedure bit. -/
def linkedRow (k : Fact) := decide (k ∈ [.defect,.active,.requiredStep,.prominent,.once])
theorem tests_in_domain (s) : Plan63.D s hidden ∧ Plan63.D s linkedRow := by
  cases s <;> decide

theorem hidden_value (r : Scheme) :
    joint hidden r =
      if r.narrow then (true,decide (r.way ≠ .substance)) else (false,false) := by
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;> decide
theorem linked_value (r : Scheme) :
    joint linkedRow r =
      if r.narrow then (true,decide (r.way = .channel)) else (false,false) := by
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;> decide

theorem baseline (t : full hidden l M) :
    (∃ v, M ⟨false,v⟩) ∧ M ⟨true,.substance⟩ := by
  obtain ⟨⟨u,v⟩,m,h⟩ := t (false,false) ⟨_,base l false,by decide⟩
  obtain ⟨⟨j,w⟩,n,g⟩ := t (true,false) ⟨_,base l true,by decide⟩
  rw [hidden_value] at h g
  constructor
  · cases u
    · exact ⟨_,m⟩
    · simp at h
  · cases j <;> cases w <;> simp_all

theorem last4 (b : sub M false) (t : full hidden false M) : M ⟨true,.parallel⟩ := by
  obtain ⟨⟨u,v⟩,m,h⟩ := t (true,true) ⟨⟨true,.parallel⟩,by simp [Menu],by decide⟩
  have n := b _ m
  rw [hidden_value] at h
  cases u <;> cases v <;> simp_all [Menu]

theorem last6 (t : full linkedRow true M) : M ⟨true,.channel⟩ := by
  obtain ⟨⟨u,v⟩,m,h⟩ := t (true,true) ⟨_,top true true,by decide⟩
  rw [linked_value] at h
  cases u <;> cases v <;> simp_all

def challenge (l : Bool) (M : Scheme → Prop) :=
  full hidden l M ∧ (l = true → full linkedRow l M)

theorem tests (b : sub M l) : challenge l M ↔ keep l M := by
  constructor
  · rintro ⟨t,z⟩
    obtain ⟨a,u⟩ := baseline t
    refine ⟨a,u,?_⟩
    cases l with
    | false => exact last4 b t
    | true => exact last6 (z rfl)
  · intro k
    obtain ⟨a,d⟩ := tests_in_domain false
    exact ⟨sufficient k a.1,fun _ => sufficient k d.1⟩

theorem basis (b : sub M l) : all s l M ↔ keep l M := by
  obtain ⟨x,y⟩ := tests_in_domain s
  exact ⟨fun h => (tests b).mp ⟨h _ x,fun _ => h _ y⟩,fun k _ a => sufficient k a.1⟩

theorem compress (b : sub M l) : all s l M ↔ challenge l M :=
  (basis b).trans (tests b).symm

def three (l : Bool) (v : Reading) : List Scheme :=
  [⟨false,v⟩,⟨true,.substance⟩,⟨true,last l⟩]
theorem smallest (s l : Bool) :
    (∃ rs : List Scheme, rs.length = 3 ∧ sub (· ∈ rs) l ∧ all s l (· ∈ rs)) ∧
    (∀ rs : List Scheme, sub (· ∈ rs) l → all s l (· ∈ rs) → 3 ≤ rs.length) := by
  constructor
  · refine ⟨three l .substance,rfl,?_,?_⟩
    · intro r h
      simp only [three,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact base _ _
      · exact base _ _
      · exact top _ _
    · exact fun _ a => sufficient (M:=(· ∈ three l .substance))
        (l:=l) ⟨⟨.substance,by simp [three]⟩,by simp [three],by simp [three]⟩ a.1
  · intro rs b c
    obtain ⟨⟨v,h⟩,i,j⟩ := (basis b).mp c
    have nd : (three l v).Nodup := by cases l <;> cases v <;> decide
    apply Essential63.size nd
    intro r m
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> assumption

/-- At each single row some globally indispensable reading can be hidden
behind the parallel reading. The witness pool may depend on the test. -/
def hide (x : Facts) (r : Scheme) := r.way ≠ (if proc x then .substance else .channel)
theorem one_fails (s : Bool) (x : Facts) :
    sub (hide x) true ∧ Live (hide x) ∧ full x true (hide x) ∧ ¬all s true (hide x) := by
  have b : sub (hide x) true := fun _ _ => Or.inl rfl
  have p (u : Bool) : hide x ⟨u,.parallel⟩ := by cases e : proc x <;> simp [hide,e]
  refine ⟨b,⟨_,p false⟩,?_,?_⟩
  · rintro z ⟨⟨u,v⟩,_,rfl⟩
    by_cases h : hide x ⟨u,v⟩
    · exact ⟨_,h,rfl⟩
    · refine ⟨_,p u,?_⟩
      cases q : proc x <;> cases v <;> simp [hide,q,joint,output,consent] at h ⊢
  · intro c
    obtain ⟨_,i,j⟩ := (basis b).mp c
    cases q : proc x <;> simp [hide,q,last] at i j

theorem zero_fails (s l) :
    ∃ M, sub M l ∧ Live M ∧ ¬ all s l M := by
  let M := fun r : Scheme => r = ⟨false,.substance⟩
  have b : sub M l := by rintro r rfl; exact base _ _
  refine ⟨M,b,⟨_,rfl⟩,fun h => ?_⟩
  have c := ((basis b).mp h).2.1
  simp [M] at c
end Basis63
