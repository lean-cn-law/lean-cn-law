import Stop57
namespace Class57
open Compact57
variable {W K V I J T : Type}
def Stable (key : W → K) (out : W → V) := ∀ x y, key x = key y → out x = out y
def Reps (key : W → K) (rs : List W) := ∀ x, ∃ y, y ∈ rs ∧ key x = key y
def Values (out : W → V) (v : V) := ∃ x, out x = v

-- Minimality in the refinement order, without assuming that outputs can be asked for.
theorem coarsest (key : W → K) (out : W → V) :
    Stable key out ↔ ∃ g : {k // Values key k} → V, ∀ x, g ⟨key x,x,rfl⟩ = out x := by
  constructor
  · intro st
    exact ⟨fun k => out (Classical.choose k.property),fun x =>
      st _ x (Classical.choose_spec (show Values key (key x) from ⟨x,rfl⟩))⟩
  · rintro ⟨g,f⟩ x y eq
    exact (f x).symm.trans ((congrArg g (Subtype.ext eq)).trans (f y))

theorem imageBound (key : W → K) (out : W → V) (rs : List W)
    (r : Reps key rs) (st : Stable key out) :
    ∀ v, Values out v → v ∈ rs.map out := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,m,e⟩ := r x
  exact List.mem_map.mpr ⟨y,m,(st x y e).symm⟩

theorem finiteIff (out : W → V) :
    (∃ (K : Type) (key : W → K) (rs : List W), Reps key rs ∧ Stable key out)
    ↔ Small (Values out) := by
  constructor
  · rintro ⟨_,key,rs,r,st⟩
    exact ⟨_,imageBound key out rs r st⟩
  · rintro ⟨l,p⟩
    have aux (a : List V) : ∃ rs : List W, ∀ x, out x ∈ a → ∃ y, y ∈ rs ∧ out x = out y := by
      induction a with
      | nil => exact ⟨[],by simp⟩
      | cons v t ih =>
        obtain ⟨rs,g⟩ := ih
        by_cases h : Values out v
        · obtain ⟨w,rfl⟩ := h
          refine ⟨w::rs,fun x mx => ?_⟩
          rcases List.mem_cons.mp mx with e | m
          · exact ⟨w,by simp,e⟩
          · obtain ⟨y,my,e⟩ := g x m
            exact ⟨y,List.mem_cons_of_mem _ my,e⟩
        · exact ⟨rs,fun x mx => g x ((List.mem_cons.mp mx).resolve_left fun e => h ⟨x,e⟩)⟩
    obtain ⟨rs,g⟩ := aux l
    exact ⟨V,out,rs,fun x => g x (p _ ⟨x,rfl⟩),fun _ _ h => h⟩

theorem liftCheck (key : W → K) (rs : List W) (r : Reps key rs)
    (a b : W → V) (ha : Stable key a) (hb : Stable key b) :
    (∀ y, y ∈ rs → a y = b y) ↔ a = b := by
  constructor
  · intro eq
    funext x
    obtain ⟨y,my,e⟩ := r x
    exact (ha x y e).trans ((eq y my).trans (hb x y e).symm)
  · rintro rfl _ _
    rfl

-- The same witness must work on every representative.
theorem portfolio (key : W → K) (rs : List W) (r : Reps key rs)
    (law : I → W → V) (model : J → W → V)
    (hl : ∀ i, Stable key (law i)) (hm : ∀ j, Stable key (model j)) :
    (∀ i, ∃ j, ∀ y, y ∈ rs → law i y = model j y) ↔ ∀ i, ∃ j, law i = model j := by
  exact forall_congr' fun i => exists_congr fun j =>
    liftCheck key rs r (law i) (model j) (hl i) (hm j)

def readsSame (test : T → W → Bool) (ts : List T) (x y : W) :=
  ∀ t, t ∈ ts → test t x = test t y

theorem refineStep (test : T → W → Bool) (all used : List T) (out : W → V)
    (basis : ∀ x y, readsSame test all x y → out x = out y)
    (x y : W) (e : readsSame test used x y) (diff : out x ≠ out y) :
    ∃ t, t ∈ all ∧ t ∉ used ∧ ¬readsSame test (t::used) x y ∧
      ∀ a b, readsSame test (t::used) a b → readsSame test used a b := by
  have pick : ∃ t, t ∈ all ∧ test t x ≠ test t y := by
    apply Classical.byContradiction
    intro no
    exact diff (basis x y fun t m => Classical.byContradiction fun n => no ⟨t,m,n⟩)
  obtain ⟨t,m,ne⟩ := pick
  exact ⟨t,m,fun u => ne (e t u),fun g => ne (g t (by simp)),
    fun _ _ g t' m' => g t' (List.mem_cons_of_mem _ m')⟩

-- A fixed two-variable comparison has two answers, yet fixing one argument
-- as a reading parameter gives infinitely many distinguishable fact profiles.
def above (x k : Nat) := decide (k ≤ x)
theorem noUniformCut :
    ¬ ∃ (K : Type) (key : Nat → K) (rs : List Nat), Reps key rs ∧ Stable key above := by
  rintro ⟨K,key,rs,r,st⟩
  obtain ⟨y,m,e⟩ := r (rs.sum+1)
  have bound (z : Nat) (l : List Nat) (u : z ∈ l) : z ≤ l.sum := by
    induction l with
    | nil => simp at u
    | cons a t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp u with rfl | hm
      · omega
      · have := ih hm
        omega
  have eq := congrFun (st _ _ e) (rs.sum+1)
  have ny := bound y rs m
  simp [above,show ¬ rs.sum+1 ≤ y by omega] at eq

theorem joint : Reps (fun p : Nat × Nat => above p.1 p.2) [(0,0),(0,1)] := by
  intro p
  by_cases h : p.2 ≤ p.1
  · exact ⟨(0,0),by simp,by simp [above,h]⟩
  · exact ⟨(0,1),by simp,by simp [above,h]⟩
end Class57
#print axioms Class57.coarsest
#print axioms Class57.imageBound
#print axioms Class57.finiteIff
#print axioms Class57.liftCheck
#print axioms Class57.portfolio
#print axioms Class57.refineStep
#print axioms Class57.noUniformCut
#print axioms Class57.joint
