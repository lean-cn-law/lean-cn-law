import Merits63

/-!
Sharp envelope of joint answers. With the optional stress reading turned off
one compares the original four cards. With it turned on one compares all six.
No claim that the actual authorities allow the full Cartesian product.
-/
namespace Boundary63
open Cards63 Merits63

def Menu (link : Bool) (r : Scheme) := link = true ∨ r.way ≠ .channel
def last (link : Bool) := if link then Reading.channel else Reading.parallel
def May (x : Facts) (M : Scheme → Prop) (z : Pair) :=
  ∃ r, M r ∧ joint x r = z
def One (x : Facts) (M : Scheme → Prop) :=
  ∀ r, M r → ∀ t, M t → joint x r = joint x t
def Live (M : Scheme → Prop) := ∃ r, M r

theorem base (l u) : Menu l ⟨u,.substance⟩ := Or.inr (by simp)
theorem top (l u) : Menu l ⟨u,last l⟩ := by cases l <;> simp [Menu,last]
theorem live (l) : Live (Menu l) := ⟨_,base l false⟩
theorem lo (x : Facts) (u : Bool) : kind x false = true → kind x u = true := by
  cases u
  · exact id
  · simp [kind]
    grind
theorem hi (x : Facts) (u : Bool) : kind x u = true → kind x true = true := by
  cases u
  · exact lo x true
  · exact id

theorem min_consent (x : Facts) (a : allowed x) (l : Bool)
    {r : Scheme} (m : Menu l r) :
    consent x (last l) = true → consent x r.way = true := by
  rcases r with ⟨u,v⟩
  unfold allowed at a
  cases l <;> cases v <;> simp [Menu,last,consent] at m ⊢ <;> grind
theorem max_consent (x : Facts) (a : allowed x) (v) :
    consent x v = true → x .active = true := by
  cases v <;> simp [consent] <;> grind [allowed]

theorem off (x l) : May x (Menu l) (false,false) ↔ kind x false = false := by
  constructor
  · rintro ⟨r,_,e⟩
    have d : kind x r.narrow = false := congrArg Prod.fst e
    cases h : kind x false
    · rfl
    · exact (lo x r.narrow h).symm.trans d
  · intro h
    exact ⟨_,base l false,by simp [joint,output,h]⟩
theorem reject (x M) : ¬May x M (false,true) := by
  rintro ⟨r,_,e⟩
  have f := legalShape x r
  rw [e] at f
  exact Bool.false_ne_true (f rfl)

theorem clean {x} (a : allowed x) (l) :
    May x (Menu l) (true,false) ↔ kind x true = true ∧ x .active = true := by
  constructor
  · rintro ⟨r,_,e⟩
    simp [joint,output] at e
    exact ⟨hi _ _ e.1,max_consent x a _ (e.2 e.1)⟩
  · rintro ⟨h,k⟩
    exact ⟨_,base l true,by simp [joint,output,consent,h,k]⟩
theorem blocked {x} (a : allowed x) (l) :
    May x (Menu l) (true,true) ↔ kind x true = true ∧ consent x (last l) = false := by
  constructor
  · rintro ⟨r,m,e⟩
    have g : kind x r.narrow = true := congrArg Prod.fst e
    have k : (kind x r.narrow && !consent x r.way) = true := congrArg Prod.snd e
    refine ⟨hi _ _ g,?_⟩
    cases d : consent x (last l)
    · rfl
    · simp [min_consent x a l m d] at k
  · rintro ⟨h,k⟩
    exact ⟨_,top l true,by simp [joint,output,h,k]⟩

def feasible (x : Facts) (l : Bool) : Pair → Bool
  | (false,false) => !kind x false
  | (false,true) => false
  | (true,false) => kind x true && x .active
  | (true,true) => kind x true && !consent x (last l)

theorem envelope {x} (a : allowed x) (l z) :
    feasible x l z = true ↔ May x (Menu l) z := by
  rcases z with ⟨i,j⟩
  cases i <;> cases j <;> simp [feasible,off,clean a,blocked a,reject]

/-- Every retained pair can have a different witness: checking just the
two extreme schemes is not a completeness test for the joint answer set. -/
theorem covers {x : Facts} (a : allowed x) (l : Bool) (M : Scheme → Prop)
    (licensed : ∀ r, M r → Menu l r) :
    (∀ z, feasible x l z = true ↔ May x M z) ↔
      (kind x false = false → May x M (false,false)) ∧
      (kind x true = true → x .active = true → May x M (true,false)) ∧
      (kind x true = true → consent x (last l) = false → May x M (true,true)) := by
  constructor
  · intro e
    simp only [← e,feasible,Bool.and_eq_true,Bool.not_eq_true']
    grind
  · rintro ⟨c,d,e⟩ z
    constructor
    · rcases z with ⟨u,v⟩
      cases u <;> cases v <;> simp [feasible] <;> grind
    · rintro ⟨r,h,w⟩
      exact (envelope a l _).mpr ⟨r,licensed r h,w⟩

theorem stable {x} (a : allowed x) (l) :
    One x (Menu l) ↔ kind x false = kind x true ∧
      (kind x true = true → x .active = true → consent x (last l) = true) := by
  constructor
  · intro e
    refine ⟨congrArg Prod.fst (e _ (base l false) _ (base l true)),?_⟩
    intro k b
    have f := e _ (base l true) _ (top l true)
    simp only [joint,output,k,consent,b] at f
    cases l <;> simp [last,consent] at f ⊢ <;> grind
  · rintro ⟨g,b⟩
    have eq (r) (m : Menu l r) : joint x r = joint x ⟨true,.substance⟩ := by
      have h : kind x r.narrow = kind x true := by cases r.narrow <;> simp [g]
      simp only [joint,output,h]
      have j : consent x .substance = x .active := rfl
      rw [j]
      have v := min_consent x a l m
      have w := max_consent x a r.way
      cases k : kind x true
      · simp
      · have d : consent x r.way = x .active :=
          Bool.eq_iff_iff.mpr ⟨w,fun i => v (b k i)⟩
        rw [d]
    exact fun r m t n => (eq r m).trans (eq t n).symm

theorem all_pools (x l) :
    One x (Menu l) ↔
      ∃ z, ∀ M, Live M → (∀ r, M r → Menu l r) → ∀ y, May x M y ↔ y = z := by
  constructor
  · rintro e
    refine ⟨joint x ⟨false,.substance⟩,?_⟩
    rintro M ⟨t,n⟩ w y
    exact ⟨fun ⟨r,h,u⟩ => u.symm.trans (e r (w r h) _ (base l false)),
      fun h => ⟨t,n,(e t (w t n) _ (base l false)).trans h.symm⟩⟩
  · rintro ⟨z,e⟩ r h t n
    have s := e _ (live l) (fun _ q => q)
    exact ((s _).mp ⟨r,h,rfl⟩).trans ((s _).mp ⟨t,n,rfl⟩).symm
end Boundary63
