import Spectrum63
/-!
Every admissible summary can be realised in the stipulated event language.
This is not a statement of real-world proof, acquisition cost, or law.
-/
namespace Concrete63
open Cards63 Merits63 Events63 Plan63 Essential63 Boundary63

def chooseTrace (x : Facts) : List Event :=
  if x .active then [good (x .through)] else []

theorem realise (x : Facts) (a : allowed x) :
    trace x (chooseTrace x) = x ∧ (chooseTrace x).length ≤ 1 := by
  unfold allowed at a
  constructor
  · funext k
    cases k <;> try rfl
    all_goals
      cases g : x .active
      · have d : x .through = false := by cases b : x .through <;> grind
        simp [trace,chooseTrace,g,A,H,d]
      · simp [trace,chooseTrace,g,A,H,Events63.valid,good]
  · unfold chooseTrace
    split <;> simp

def grounded (x : Facts) := ∃ (y : Facts) (es : List Event), es.length ≤ 1 ∧ trace y es = x

theorem realised (x) : grounded x ↔ allowed x := by
  constructor
  · rintro ⟨y,es,_,rfl⟩
    exact actual y es
  · intro h
    exact ⟨x,_,(realise x h).2,(realise x h).1⟩

theorem transfer {Y : Type} (s t) (f : Facts → Y) :
    FitsTarget (fun x => D s x ∧ grounded x) f t ↔ FitsTarget (D s) f t :=
  ⟨fun h x y a b => h x y ⟨a,(realised x).mpr a.1⟩ ⟨b,(realised y).mpr b.1⟩,
    fun h x y a b => h x y a.1 b.1⟩

theorem sharp (s l t) :
    FitsTarget (fun x => D s x ∧ grounded x) (fun x => feasible x l) t ↔
      Spectrum63.catalogue s l ⊆ t :=
  (transfer _ _ _).trans (Spectrum63.tight s l t).1

/- A smaller precomputed interface gives an upper bound in a new observation
language.  It carries neither final outcome as an input. -/
def pack (x : Facts) : Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool :=
  (risk x,x .near,x .shownNear,x .defect,x .shownDefect,x .active,x .through,proc x)
theorem eight {x y : Facts} (e : pack x = pack y) (r) : joint x r = joint y r := by
  simp only [pack,Prod.mk.injEq] at e
  obtain ⟨a,b,c,d,f,g,h,i⟩ := e
  rcases r with ⟨u,v⟩
  cases v <;> simp [joint,output,kind,common,consent,a,b,c,d,f,g,h,i]

/-- Endpoints admitted, but two optional events must now co-occur. -/
def coupled (e : List Event) := e = [] ∨ e = [good false,good true]
theorem correlation :
    AnyPair [] [good false,good true] true false ∧
    ¬ ∃ e, coupled e ∧ A e = true ∧ H e = false := by
  constructor
  · exact ⟨[good false],by simp [Range],by decide,by decide⟩
  · rintro ⟨e,h,p,q⟩
    rcases h with rfl|rfl
    · contradiction
    · contradiction

/-- A seller's procedure can be present without having been used. -/
def differentWay : Facts := fun k =>
  decide (k ∈ [.activated,.requiredStep,.prominent,.once,.active])
theorem another_channel :
    D true differentWay ∧ trace differentWay [good false] = differentWay ∧
    joint differentWay ⟨false,.substance⟩ = (true,false) ∧
    joint differentWay ⟨false,.parallel⟩ = (true,false) ∧
    joint differentWay ⟨false,.channel⟩ = (true,true) := by
  have a : D true differentWay := by decide
  exact ⟨a,(realise differentWay a.1).1,by decide,by decide,by decide⟩

/-- Preloading the confirmation into the scope erases the entire prohibition. -/
theorem vacuity (x) (r : Scheme) : ((kind x r.narrow && consent x r.way) && !consent x r.way) = false := by
  simp [Bool.and_assoc]

theorem live_branch :
    output (fun k => decide (k = .health)) ⟨false,.substance⟩ .block = true := by decide

/-- Distinguishing the two endpoints does not distinguish the middle pair.
This pool licences only two correlated readings. -/
def hidden (k : Fact) := decide (k = .defect ∨ k = .active)
def diagonal (r : Scheme) := r = ⟨false,.substance⟩ ∨ r = ⟨true,.parallel⟩
theorem missed_middle :
    D true hidden ∧
    May hidden diagonal (false,false) ∧ May hidden diagonal (true,true) ∧
    May hidden (Menu false) (true,false) ∧ ¬ May hidden diagonal (true,false) := by
  refine ⟨by decide,⟨_,Or.inl rfl,by decide⟩,⟨_,Or.inr rfl,by decide⟩,
    ⟨_,base false true,by decide⟩,?_⟩
  rintro ⟨r,h,e⟩
  rcases h with rfl|rfl <;> contradiction
end Concrete63
