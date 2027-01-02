import Pool63

/-!
Test generation for an arbitrary (possibly infinite) fact space. The
hypotheses are fixed outcome functions, with one shared subfamily for the
entire test. The answer type may encode any tuple or set. No enumeration
of natural-language interpretations is postulated.
-/
namespace Cuts63
open Pool63
variable {X W Y : Type}
def cell (m : W → Prop) (f : X → W → Y) (x : X) (b : Y) (w : W) :=
  m w ∧ f x w = b
def occupied (C : W → Prop) := ∃ w, C w
def proper (m C : W → Prop) := ∃ w, m w ∧ ¬C w
def covers (C D : W → Prop) := ∀ w, C w → D w
def hits (s C : W → Prop) := ∃ w, s w ∧ C w

variable {m : W → Prop} {f : X → W → Y} {T : X → Prop}
def pass (s : Pool m) (f : X → W → Y) (x : X) :=
  ∀ y, occupied (cell m f x y) → hits s.val (cell m f x y)
def detects (m : W → Prop) (f : X → W → Y) (T : X → Prop) :=
  ∀ s : Pool m, (∀ t, T t → pass s f t) → ∀ x, pass s f x
def basis (m : W → Prop) (f : X → W → Y) (T : X → Prop) :=
  ∀ x y, occupied (cell m f x y) → proper m (cell m f x y) →
    ∃ t b, T t ∧ occupied (cell m f t b) ∧ covers (cell m f t b) (cell m f x y)

theorem image (s : Pool m) (x : X) :
    pass s f x ↔ ∀ b, occupied (cell m f x b) ↔ out (f x) s b := by
  constructor
  · intro p b
    exact ⟨fun h => by obtain ⟨w,z,_,e⟩ := p b h;exact ⟨w,z,e⟩,
      fun ⟨w,z,e⟩ => ⟨w,s.property.2 w z,e⟩⟩
  · intro p b h
    obtain ⟨w,z,e⟩ := (p b).mp h
    exact ⟨w,z,s.property.2 w z,e⟩

/-- If no tested, nonempty cell sits inside a missed cell, retaining all
hypotheses OUTSIDE the missed cell fools every test. -/
theorem witness (x : X) (b : Y) (a : occupied (cell m f x b))
    (p : proper m (cell m f x b))
    (n : ¬∃ t y, T t ∧ occupied (cell m f t y) ∧ covers (cell m f t y) (cell m f x b)) :
    ∃ s : Pool m, (∀ t, T t → pass s f t) ∧ ¬pass s f x := by
  let s : Pool m := ⟨fun w => m w ∧ ¬cell m f x b w,p,fun _ e => e.1⟩
  refine ⟨s,?_,?_⟩
  · intro t h y e
    apply Classical.byContradiction
    intro no
    apply n
    refine ⟨t,y,h,e,fun w u => ?_⟩
    exact Classical.byContradiction fun c => no ⟨w,⟨u.1,c⟩,u⟩
  · intro q
    obtain ⟨_,i,j⟩ := q _ a
    exact i.2 j

theorem criterion : detects m f T ↔ basis m f T := by
  constructor
  · intro d x b a p
    apply Classical.byContradiction
    intro no
    obtain ⟨s,h,n⟩ := witness x b a p no
    exact n (d s h x)
  · intro b s t x y h
    by_cases v : proper m (cell m f x y)
    · obtain ⟨z,k,mz,u,c⟩ := b x y h v
      obtain ⟨w,q,r⟩ := t z mz k u
      exact ⟨w,q,c w r⟩
    · obtain ⟨w,a⟩ := s.property.1
      exact ⟨w,a,Classical.byContradiction fun k => v ⟨w,s.property.2 w a,k⟩⟩

/-- Compact suite for any fact space once all candidate functions are
indexed. A choice of fact witnesses is not an efficient solver. -/
theorem finite {k : Nat} (row : Fin k → W) (all : ∀ w, m w → ∃ i, row i = w)
    (legal : ∀ i, m (row i)) (f : X → W → Y) :
    ∃ ts : List X, ts.length ≤ 2^k-1 ∧ detects m f (· ∈ ts) := by
  classical
  by_cases e : Nonempty X
  · let pattern (z : Mask k) (t : X) := ∃ y, ∀ i, bit z i ↔ f t (row i) = y
    let choose (z : Mask k) : X :=
      if h : ∃ t, pattern z t then Classical.choose h else Classical.choice e
    let ts := (List.finRange (2^k-1)).map choose
    refine ⟨ts,by simp [ts],criterion.mpr ?_⟩
    intro x b a _
    obtain ⟨w,u,g⟩ := a
    obtain ⟨j,rfl⟩ := all w u
    obtain ⟨z,s⟩ := nonzero (fun i => f x (row i) = b) ⟨j,g⟩
    have ex : ∃ t, pattern z t := ⟨x,b,s⟩
    have pick : pattern z (choose z) := by
      unfold choose
      rw [dite_eq_left ex]
      exact Classical.choose_spec ex
    obtain ⟨y,h⟩ := pick
    refine ⟨choose z,y,List.mem_map_of_mem (List.mem_finRange z),?_,?_⟩
    · exact ⟨_,legal j,(h j).mp ((s j).mpr g)⟩
    · rintro w ⟨m',u'⟩
      obtain ⟨i,rfl⟩ := all w m'
      exact ⟨m',(s i).mp ((h i).mpr u')⟩
  · exact ⟨[],Nat.zero_le _,fun _ _ x => False.elim (e ⟨x⟩)⟩

def exactAt (i j : Nat) : Bool := i == j
/-- Each deletion removes the sole positive witness at one hidden row.
One predicate and two answer values alone give no uniform finite suite. -/
theorem infinite (ts : List Nat) :
    ¬ detects (fun _ : Nat => True) exactAt (· ∈ ts) := by
  have bound : ∃ n, ∀ i ∈ ts, i < n := by
    induction ts with
    | nil => exact ⟨0,by simp⟩
    | cons i t ih =>
      obtain ⟨k,h⟩ := ih
      refine ⟨i+k+1,?_⟩
      rintro j m
      rcases List.mem_cons.mp m with rfl|u
      · omega
      · have := h j u
        omega
  obtain ⟨n,h⟩ := bound
  let s : Pool (fun _ : Nat => True) :=
    ⟨fun w => w ≠ n,⟨n+1,by omega⟩,fun _ _ => trivial⟩
  have sent : ∀ t, t ∈ ts → pass s exactAt t := by
    intro t a y _
    have lt := h t a
    cases y with
    | false => exact ⟨n+1,by dsimp [s];omega,trivial,by simp [exactAt];omega⟩
    | true => exact ⟨t,by dsimp [s];omega,trivial,by simp [exactAt]⟩
  intro d
  obtain ⟨w,i,_,j⟩ := d s sent n true ⟨n,trivial,by simp [exactAt]⟩
  exact i (eq_of_beq j).symm
end Cuts63
