import Bindings637

/- The original target may retire evidence names. Restrict the old rows
   before descent. This is a calculation of tests for all eligible old passes,
   not a way to make an ineligible old record eligible. -/
namespace Joint637.Scope
open S7
variable {E : Type} (a b z : System E) (u : Pick E)

def crop (u p : Pick E) : Pick E := fun i => p i ∧ u i
def project : System E := ⟨fun r => ∃ q, a.row q ∧ r = crop u q⟩
def inside := ∀ r, b.row r → ∀ i, r i → u i
def good := ∀ p : Pick E, (∀ i, p i → u i) → a.safe p → (z.safe p ↔ b.safe p)

theorem exchange (p : Pick E) : (project a u).safe p ↔ a.safe (crop u p) := by
  constructor
  · intro h q m
    obtain ⟨i,x,y,d⟩ := h _ ⟨q,m,rfl⟩
    exact ⟨i,⟨x,d⟩,y⟩
  · rintro h _ ⟨q,m,rfl⟩
    obtain ⟨i,⟨x,d⟩,y⟩ := h q m
    exact ⟨i,x,y,d⟩

theorem restrictScope (part : ∀ q, z.row q → b.row q) (cap : inside b u) :
    good a b z u ↔ (project a u).refinementTarget b z := by
  constructor
  · intro h p x y
    have q : z.safe (crop u p) := by
      intro r k
      obtain ⟨i,m,v⟩ := y _ k
      exact ⟨i,⟨m,cap r (part r k) i v⟩,v⟩
    exact b.mono _ (fun _ m => m.1)
      ((h _ (fun _ m => m.2) ((exchange a u p).mp x)).mp q)
  · intro g p d x
    have y := (exchange a u p).mpr (a.mono p (fun i h => ⟨h,d i h⟩) x)
    exact ⟨g p y,fun h q m => h q (part q m)⟩

def least := (∀ r, z.row r → b.row r) ∧ good a b z u ∧
  ∀ c : System E, (∀ r, c.row r → b.row r) → good a b c u → ∀ q, z.row q → c.row q

theorem sufficient (cap : inside b u) (down : (project a u).wellBased b) :
    least a b ((project a u).basis b) u := by
  have ⟨enough,lower⟩ := (project a u).basisLeast b down
  have sub : ∀ q, ((project a u).basis b).row q → b.row q := fun _ h => h.1.1
  exact ⟨sub,(restrictScope a b _ u sub cap).mpr enough,
    fun c k p => lower c k ((restrictScope a b c u k cap).mp p)⟩

/-- A least family of the actual new rows exists exactly when every
    non-inherited challenge dominates an essential one. No finiteness. -/
theorem least_iff (cap : inside b u) :
    (∃ h, least a b h u) ↔ (project a u).wellBased b := by
  let t := project a u
  refine ⟨?_,fun d => ⟨_,sufficient a b u cap d⟩⟩
  rintro ⟨h,sub,g,best⟩
  have hi : ∀ r, h.row r → t.essential b r := by
    intro r m
    let removed : System E := ⟨fun q => b.row q ∧ q ≠ r⟩
    have sub' : ∀ q, removed.row q → b.row q := fun _ j => j.1
    have fails : ¬ t.refinementTarget b removed :=
      fun c => (best removed sub' ((restrictScope a b _ u sub' cap).mpr c) r m).2 rfl
    have add : t.extra b r := by
      refine ⟨sub _ m,fun old => fails ?_⟩
      intro s k v q j
      by_cases e : q = r
      · exact e.symm ▸ ((t.guard r).mpr old s k)
      · exact v q ⟨j,e⟩
    refine ⟨add,?_⟩
    intro q j child
    apply Classical.byContradiction
    intro ne
    apply fails
    intro s _ v r' e
    by_cases same : r' = r
    · obtain ⟨i,x,y⟩ := v q ⟨j.1,ne⟩
      exact ⟨i,x,same.symm ▸ child i y⟩
    · exact v r' ⟨e,same⟩
  have cov := (t.residual b h).mp ((restrictScope a b h u sub cap).mp g)
  intro r j
  obtain ⟨q,m,y⟩ := cov r j
  exact ⟨q,hi q m,y⟩

/-- Deleting any essential row has a witness over current names. -/
theorem witness (cap : inside b u) (r : Pick E) (m : (project a u).essential b r) :
    let p := fun i => ¬r i ∧ u i
    a.safe p ∧ ¬b.safe p ∧ ∀ q, b.row q → q ≠ r → System.hit p q := by
  obtain ⟨x,y,h⟩ := (project a u).indispensable b r m
  refine ⟨(exchange a u _).mp x,fun v => y (b.mono _ (fun _ e => e.1) v),?_⟩
  intro q v ne
  obtain ⟨i,p,e⟩ := h _ v ne
  exact ⟨i,⟨p,cap _ v i e⟩,e⟩

section Executable
open S7.Finite
def restrictNames (old : Bank) (ids : Row) : Bank :=
  old.map (fun q => q.filter (fun i => ids.contains i))

theorem bankProject (old : Bank) (ids : Row) :
    bank (restrictNames old ids) = project (bank old) (holds ids) := by
  apply congrArg System.mk
  funext r
  apply propext
  have eq (q : Row) : holds (q.filter (fun i => ids.contains i)) =
      crop (holds ids) (holds q) := by funext i; simp [holds,crop]
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨q,g,rfl⟩ := List.mem_map.mp h
    exact ⟨_,⟨q,g,rfl⟩,eq q⟩
  · rintro ⟨_,⟨q,g,rfl⟩,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨q,g,rfl⟩,(eq q).symm⟩

theorem executableLeast (old new : Bank) (ids : Row)
    (cap : inside (bank new) (holds ids)) :
    least (bank old) (bank new) (bank (reduce (restrictNames old ids) new)) (holds ids) := by
  have h := finiteRows (restrictNames old ids) new
  rw [bankProject] at h
  rw [computes,bankProject]
  exact sufficient _ _ _ cap h
end Executable

end Joint637.Scope
