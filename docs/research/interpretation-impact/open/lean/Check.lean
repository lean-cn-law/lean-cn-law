import Least

namespace OpenExt
variable {X : Type}
def words (xs : List X) : Nat → List (List X)
  | 0 => [[]]
  | n+1 => [] :: xs.flatMap (fun x => (words xs n).map (fun l => x :: l))

theorem words_iff (xs ys : List X) (n : Nat) :
    ys ∈ words xs n ↔ ys.length ≤ n ∧ inside (fromList ys) (fromList xs) := by
  induction n generalizing ys with
  | zero =>
    cases ys <;> simp [words,inside,fromList]
  | succ n ih =>
    cases ys with
    | nil => simp [words,inside,fromList]
    | cons y ys =>
      constructor
      · intro w
        rw [words] at w
        obtain ⟨x,hx,htail⟩ := List.mem_flatMap.mp ((List.mem_cons.mp w).resolve_left (by simp))
        obtain ⟨t,ht,e⟩ := List.mem_map.mp htail
        cases e
        obtain ⟨le,sub⟩ := (ih _).mp ht
        exact ⟨Nat.succ_le_succ le,fun i hi =>
          (List.mem_cons.mp hi).elim (fun e => e.symm ▸ hx) (sub i)⟩
      · rintro ⟨sz,incl⟩
        have fst : y ∈ xs := incl y (by simp [fromList])
        have sub : inside (fromList ys) (fromList xs) :=
          fun i hi => incl i (List.mem_cons.mpr (Or.inr hi))
        apply List.mem_cons.mpr
        exact Or.inr (List.mem_flatMap.mpr ⟨y,fst,List.mem_map.mpr
          ⟨ys,(ih _).mpr ⟨by simpa using sz,sub⟩,rfl⟩⟩)

def rows (D : List (List X)) (w : State X) := ∃ l, l ∈ D ∧ fromList l = w
variable [DecidableEq X]
def incl (s t : List X) : Bool := s.all fun x => decide (x ∈ t)

theorem incl_iff (s t : List X) :
    incl s t = true ↔ inside (fromList s) (fromList t) := by
  simp [incl,inside,fromList]

def verify (D F : List (List X)) (n : Nat) : Bool :=
  D.all fun w => (words w n).all fun s =>
    F.any fun v => D.any (fun u => incl u v && incl v u) && incl s v && incl v w

theorem mem_rows (D : List (List X)) (v : List X) :
    (D.any fun u => incl u v && incl v u) = true ↔ rows D (fromList v) := by
  simp only [List.any_eq_true,Bool.and_eq_true,incl_iff]
  constructor
  · rintro ⟨u,hu,uv,vu⟩
    exact ⟨u,hu,funext (fun x => propext ⟨uv x,vu x⟩)⟩
  · rintro ⟨u,hu,e⟩
    refine ⟨u,hu,?_,?_⟩ <;> rw [e] <;> exact fun _ h => h

theorem verified_basis (D F : List (List X)) (n : Nat) :
    verify D F n = true ↔ Basis (rows D) n (rows F) := by
  simp only [verify,List.all_eq_true,words_iff]
  constructor
  · rintro ok _ ⟨w,hw,rfl⟩ s len sub
    obtain ⟨v,hv,test⟩ := List.any_eq_true.mp (ok w hw s ⟨len,sub⟩)
    simp only [Bool.and_eq_true,mem_rows,incl_iff] at test
    exact ⟨fromList v,test.1.1,test.1.2,test.2,v,hv,rfl⟩
  · rintro base w hw s ⟨len,sub⟩
    obtain ⟨_,ok,sv,vw,v,hv,rfl⟩ :=
      base _ ⟨w,hw,rfl⟩ _ len sub
    refine List.any_eq_true.mpr ⟨v,hv,?_⟩
    simp only [Bool.and_eq_true,mem_rows,incl_iff]
    exact ⟨⟨ok,sv⟩,vw⟩

theorem finite_test_iff (D F : List (List X)) (d b : Nat) :
    verify D F (d+b) = true ↔
      ∀ S T : Rules X Unit, Width S d → BlockBound T b →
        (Test (rows D) S T (rows F) → Covers (rows D) S T) :=
  (verified_basis D F (d+b)).trans (tests_iff (rows D) d b (rows F)).symm

end OpenExt
