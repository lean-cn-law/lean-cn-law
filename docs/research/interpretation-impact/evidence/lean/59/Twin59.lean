import Choice59
import Batch59
namespace Twin59
open Surface59 Mask59 Share59 Anchor59 Sparse59 Cost59 Pattern59 Ground59 Closure59
abbrev Bits := Bool × Bool
def either (w : Bits) := w.1 || w.2
def states : List Bits := [(false,false),(false,true),(true,false),(true,true)]
def pairs := states.flatMap fun u => states.map fun v => (u,v)
theorem allStates (w : Bits) : w ∈ states := by
  obtain ⟨a,b⟩ := w
  cases a <;> cases b <;> decide
theorem allPairs (x y : Bits) : (x,y) ∈ pairs :=
  List.mem_flatMap.mpr ⟨x,allStates _,List.mem_map.mpr ⟨y,allStates _,rfl⟩⟩

def tags := [true,false]
def rows (f : Frame) : List (Entry Bool) := [(true,left f),(false,right f)]
def measure (s : Site Char Bool) (x : Bits) := if s.1 then x.1 else x.2
def meter (t : Txt) (f : Frame) := observe t tags (rows f) measure
def charge (f : Frame) := max (1+weight f.tailPart) (weight f.pre+1)
def changeX : Bits × Bits := ((false,false),(true,false))
def changeY : Bits × Bits := ((false,false),(false,true))

theorem need {t : Txt} {f : Frame} {k : Nat}
    (ok : Safe t tags (meter t f) pairs either k) : max (blocks (left f)) (blocks (right f)) ≤ k := by
  have move := (separated t tags (meter t f) pairs either k).mp ok
  have l := (character t tags (rows f) measure k changeX).mp
    (move changeX (allPairs _ _) (by decide))
  have r := (character t tags (rows f) measure k changeY).mp
    (move changeY (allPairs _ _) (by decide))
  obtain ⟨a,ma,_,lt,d⟩ := l
  obtain ⟨b,mb,_,rt,e⟩ := r
  simp [rows] at ma mb
  have h : blocks (left f) ≤ k := by
    rcases ma with rfl|rfl
    · exact lt
    · exact False.elim (d rfl)
  have j : blocks (right f) ≤ k := by
    rcases mb with rfl|rfl
    · exact False.elim (e rfl)
    · exact rt
  exact Nat.max_le.mpr ⟨h,j⟩

theorem enough {ss : List Txt} {t : Txt} {f : Frame} (m : f ∈ frames ss t)
    {k : Nat} (h : charge f ≤ k) : Safe t tags (meter t f) pairs either k := by
  obtain ⟨l,r,a,b⟩ := Share59.sharp m
  have both := Nat.max_le.mp h
  rw [← a,← b] at both
  apply (separated t tags (meter t f) pairs either k).mpr
  intro p _ diff
  apply (character t tags (rows f) measure k p).mpr
  by_cases u : p.1.1 = p.2.1
  · have v : p.1.2 ≠ p.2.2 := by
      intro q
      exact diff (by simp only [either,u,q])
    exact ⟨(false,right f),by simp [rows],⟨by simp [tags],r⟩,both.2,v⟩
  · exact ⟨(true,left f),by simp [rows],⟨by simp [tags],l⟩,both.1,u⟩

theorem sharp {ss : List Txt} {t : Txt} {f : Frame} (m : f ∈ frames ss t)
    (k : Nat) : Safe t tags (meter t f) pairs either k ↔ charge f ≤ k := by
  obtain ⟨_,_,a,b⟩ := Share59.sharp m
  exact ⟨fun h => by have z := need h; rwa [a,b] at z, enough m⟩

def books : List (Book Unit) := [⟨[],[[()]]⟩]
def query (w : Bits) (_ : Unit) : List Unit := if either w then [] else [()]
def result := signature books [()] [()] query
theorem sigEq (x y : Bits) : result x = result y ↔ either x = either y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem whole (t : Txt) (f : Frame) (k : Nat) :
    Safe t tags (meter t f) pairs result k ↔ Safe t tags (meter t f) pairs either k :=
  ⟨fun h p mp e => (sigEq _ _).mp (h p mp e),
    fun h p mp e => (sigEq _ _).mpr (h p mp e)⟩
def test (t : Txt) (f : Frame) :=
  Batch59.check books [()] [()] query t tags (rows f) measure pairs

theorem operational {ss : List Txt} {t : Txt} {f : Frame} (m : f ∈ frames ss t) :
    test t f = .passed (charge f) := by
  have eq (k : Nat) := (whole t f k).trans (sharp m k)
  have live : valid books = true := by decide
  unfold test
  rw [Batch59.same]
  unfold audit minBudget
  rw [ite_eq_left live]
  change (match Width59.width t tags (meter t f) pairs result with
    | none => Status.deficit | some n => Status.passed n) = _
  cases q : Width59.width t tags (meter t f) pairs result with
  | none =>
    have gap := (Width59.impossible _ _ _ _ _).mp q
    obtain ⟨p,mp,d,h⟩ := gap
    exact False.elim (d ((eq _).mpr (Nat.le_refl _) p mp (h _)))
  | some k =>
    have all := Width59.optimal _ _ _ _ _ q
    have le := (all _).mp ((eq _).mpr (Nat.le_refl _))
    have ge := (eq _).mp ((all _).mpr (Nat.le_refl _))
    rw [Nat.le_antisymm le ge]
end Twin59
#print axioms Twin59.allStates
#print axioms Twin59.allPairs
#print axioms Twin59.need
#print axioms Twin59.enough
#print axioms Twin59.sharp
#print axioms Twin59.sigEq
#print axioms Twin59.whole
#print axioms Twin59.operational
