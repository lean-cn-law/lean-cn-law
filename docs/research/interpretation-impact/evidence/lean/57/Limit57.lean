import External57
namespace Limit57
open External57
variable {I B : Type} (s : (I → B) → Prop)
def agree (x y : I → B) (d : List I) := ∀ i, i ∈ d → x i = y i
def probe (q : List I × (I → B)) (x : I → B) := agree x q.2 q.1
def ans (q : List I × (I → B)) := ∃ x, s x ∧ probe q x
def Closed := ∀ x, ¬s x → ∃ d : List I, ∀ y, s y → ¬agree y x d
def Private := ∀ x, s x → ∃ d : List I, ∀ y, s y → agree y x d → y = x

theorem truth : Fits probe (ans s) s := fun _ => Iff.rfl

theorem limit (x : I → B) :
    Up probe (ans s) x ↔ ∀ d : List I, ∃ y, s y ∧ agree y x d := by
  constructor
  · intro u d
    exact u (d,x) (fun _ _ => rfl)
  · intro p q obs
    obtain ⟨y,sy,ay⟩ := p q.1
    exact ⟨y,sy,fun i hi => (ay i hi).trans (obs i hi)⟩

theorem exclude : (∀ x, Up probe (ans s) x → s x) ↔ Closed s := by
  constructor
  · intro a x nx
    apply Classical.byContradiction
    intro n
    apply nx
    apply a x
    apply (limit s x).mpr
    intro d
    exact Classical.byContradiction fun none => n ⟨d,fun y sy ay => none ⟨y,sy,ay⟩⟩
  · intro c x ux
    apply Classical.byContradiction
    intro nx
    obtain ⟨d,a⟩ := c x nx
    obtain ⟨y,sy,ay⟩ := (limit s x).mp ux d
    exact a y sy ay

-- A witness isolated inside s is already isolated inside the entire upper bound.
theorem isolate (x : I → B) (sx : s x) :
    Low probe (ans s) x ↔ ∃ d : List I, ∀ y, s y → agree y x d → y = x := by
  constructor
  · rintro ⟨q,⟨z,sz,mz⟩,one⟩
    have e := one z (included _ _ (truth s) sz) mz
    subst z
    exact ⟨q.1,fun y sy ay => one y (included _ _ (truth s) sy)
      (fun i hi => (ay i hi).trans (mz i hi))⟩
  · rintro ⟨d,p⟩
    refine ⟨(d,x),⟨x,sx,fun _ _ => rfl⟩,?_⟩
    intro y uy my
    funext i
    obtain ⟨z,sz,az⟩ := (limit s y).mp uy (i::d)
    have ez := p z sz fun j hj => (az j (List.mem_cons_of_mem _ hj)).trans (my j hj)
    exact (az i (by simp)).symm.trans (congrFun ez i)

theorem identification :
    (∀ t, Fits probe (ans s) t → t = s) ↔ Closed s ∧ Private s := by
  rw [certification _ _ ⟨s,truth s⟩,exclude]
  exact and_congr_right fun _ => ⟨fun h x sx => (isolate s x sx).mp (h x sx),
    fun h x sx => (isolate s x sx).mpr (h x sx)⟩

-- A weaker requirement suffices if *both* competing targets have independent closure.
theorem closedClass (c : Closed s) (t : (I → B) → Prop) (ct : Closed t)
    (f : Fits probe (ans s) t) : t = s := by
  have e : ans s = ans t := funext fun q => propext (f q)
  have f' : Fits probe (ans t) s := e ▸ truth s
  exact funext fun x => propext ⟨fun tx => (exclude s).mpr c x (included _ _ f tx),
    fun sx => (exclude t).mpr ct x (included _ _ f' sx)⟩

-- Finite witnesses for individual violations; neither a finite rulebook nor finite I is needed.
theorem lawClosure {R : Type} (ok : R → (I → B) → Prop)
    (basis : ∀ x, s x ↔ ∀ r, ok r x)
    (localBad : ∀ r x, ¬ok r x → ∃ d : List I, ∀ y, agree y x d → ¬ok r y) :
    Closed s := by
  intro x nx
  have bad : ∃ r, ¬ok r x := Classical.byContradiction fun no =>
    nx ((basis x).mpr fun r => Classical.byContradiction fun nr => no ⟨r,nr⟩)
  obtain ⟨r,nr⟩ := bad
  obtain ⟨d,g⟩ := localBad r x nr
  exact ⟨d,fun y sy ay => g y ay ((basis y).mp sy r)⟩

def mark (n i : Nat) : Bool := decide (n = i)
def units (x : Nat → Bool) := ∃ n, x = mark n
def blank (_ : Nat) := false

theorem blankMissing : ¬units blank := by
  rintro ⟨n,e⟩
  have g := congrFun e n
  simp [blank,mark] at g

theorem blankPossible : Up probe (ans units) blank := by
  apply (limit units blank).mpr
  intro d
  refine ⟨mark (d.sum+1),⟨d.sum+1,rfl⟩,?_⟩
  intro i hi
  have le : i ≤ d.sum := by
    induction d with
    | nil => simp at hi
    | cons a t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hi with rfl | hm
      · omega
      · have := ih hm
        omega
  simp [blank,mark,show d.sum+1 ≠ i by omega]

theorem unitsForced : Private units := by
  rintro _ ⟨n,rfl⟩
  refine ⟨[n],?_⟩
  rintro _ ⟨k,rfl⟩ a
  have h := a n (by simp)
  have e : k = n := by simpa [mark] using h
  rw [e]

theorem indistinguishable :
    Fits probe (ans units) (fun x => units x ∨ x = blank) ∧ ¬Closed units := by
  refine ⟨?_,fun c => blankMissing ((exclude units).mpr c _ blankPossible)⟩
  intro q
  constructor
  · rintro ⟨x,sx,mx⟩
    exact ⟨x,Or.inl sx,mx⟩
  · rintro ⟨x,sx,mx⟩
    rcases sx with u | rfl
    · exact ⟨x,u,mx⟩
    · exact blankPossible q mx
end Limit57
#print axioms Limit57.truth
#print axioms Limit57.limit
#print axioms Limit57.exclude
#print axioms Limit57.isolate
#print axioms Limit57.identification
#print axioms Limit57.closedClass
#print axioms Limit57.lawClosure
#print axioms Limit57.blankMissing
#print axioms Limit57.blankPossible
#print axioms Limit57.unitsForced
#print axioms Limit57.indistinguishable
