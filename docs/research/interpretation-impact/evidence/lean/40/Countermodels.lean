import Source
namespace Audit40
open Source40 Cert40 Text31
/-- Each row drops only the named premise from Source40.endToEnd. -/
inductive Hole where
  | domain | clean | anchor | atom | represented | licensed | close
  deriving DecidableEq, Repr
def tag : Head := ⟨"toy",.duty,.stop⟩
def front : Front Unit Unit Unit :=
  ⟨[⟨'甲',[],()⟩],['甲'],fun _ => [(tag,.fact ())],fun _ => .atom ()⟩
def world (k : Hole) (x : Bool) := x = false ∨ k ≠ .anchor
def bit (k : Hole) (x : Bool) : Bool :=
  x && decide (k ≠ .represented) && decide (k ≠ .atom)
def fact (k : Hole) (x : Bool) := x = true ∧ k ≠ .represented
def wants (k : Hole) (x : Bool) (a : Head) :=
  x = true ∧ k ≠ .licensed ∧ a = tag
def panel (k : Hole) : Panel Bool Unit :=
  ⟨if k = .domain then [false] else [false,true],[[()]],
    fun _ x => !x || decide (k ≠ .clean),
    if k = .anchor ∨ k = .licensed then [false,true] else [false]⟩
def out (k : Hole) (x : Bool) := result front (fun _ => bit k x)
def lower (k : Hole) := emit (out k) (panel k).seed
def upper (k : Hole) := emit (out k) (hi (panel k))
theorem fixtureReading (p : Prop) (a : Head) :
    reading front (fun _ => p) a ↔ p ∧ a = tag := by
  classical
  have t := compileCorrect front (fun _ => p) (fun _ => decide p)
    (fun _ => by simp) a
  rw [← t]
  by_cases h : p
  · have u : result front (fun _ => true) = [tag] := by decide
    simp [h,u]
  · have u : result front (fun _ => false) = [] := by decide
    simp [h,u]
theorem cleanMask (k : Hole) (x : Bool) :
    (∃ b, permit (panel k) b ∧ ∀ q, ¬b q → (panel k).fits q x = true) ↔
      x = false ∨ k ≠ .clean := by
  constructor
  · rintro ⟨b,⟨l,m,e⟩,ok⟩
    have eq : l = [()] := List.mem_singleton.mp m
    have h := ok () ((e ()).mpr (by simp [eq]))
    simpa [panel] using h
  · intro h
    refine ⟨fun _ => False,⟨[()],by simp [panel],fun _ => by simp⟩,fun _ _ => ?_⟩
    simpa [panel] using h

def holds (k : Hole) : Hole → Prop
  | .domain => ∀ x, world k x → x ∈ (panel k).domain
  | .clean => ∀ x, world k x →
      ∃ b, permit (panel k) b ∧ ∀ q, ¬b q → (panel k).fits q x = true
  | .anchor => ∀ x ∈ (panel k).seed, ∃ w, world k w ∧ w = x
  | .atom => ∀ x, world k x → ∀ _j : Unit, bit k x = true ↔ fact k x
  | .represented => ∀ x a, world k x → wants k x a → reading front (fun _ => fact k x) a
  | .licensed => ∀ x a, world k x → x ∈ (panel k).seed →
      reading front (fun _ => fact k x) a → wants k x a
  | .close => pending (lower k) (upper k) = []

theorem isolate (k i : Hole) : holds k i ↔ i ≠ k := by
  cases i with
  | domain => cases k <;> simp [holds,world,panel,Bool.forall_bool]
  | clean => cases k <;> simp [holds,cleanMask,world,Bool.forall_bool]
  | anchor => cases k <;> simp [holds,world,panel,Bool.forall_bool]
  | atom => cases k <;> simp [holds,bit,fact,world,Bool.forall_bool]
  | represented => cases k <;> simp [holds,fixtureReading,wants,world,fact,Bool.forall_bool]
  | licensed => cases k <;> simp [holds,fixtureReading,wants,world,fact,panel,Bool.forall_bool]
  | close => cases k <;> unfold holds <;> decide

theorem wrong (k : Hole) :
    ¬ ((∃ x, world k x ∧ wants k x tag) ↔ tag ∈ lower k) := by
  cases k <;> simp only [world,wants,Bool.exists_bool] <;> decide

theorem necessary (k : Hole) :
    (∀ i, i ≠ k → holds k i) ∧ ¬holds k k ∧
    world k false ∧ false ∈ (panel k).seed ∧ false ∈ hi (panel k) ∧
    ¬ ((∃ x, world k x ∧ wants k x tag) ↔ tag ∈ lower k) := by
  exact ⟨fun i e => (isolate k i).mpr e,fun h => (isolate k k).mp h rfl,
    .inl rfl,by cases k <;> decide,by cases k <;> decide,wrong k⟩
end Audit40

#print axioms Audit40.fixtureReading
#print axioms Audit40.cleanMask
#print axioms Audit40.isolate
#print axioms Audit40.wrong
#print axioms Audit40.necessary
