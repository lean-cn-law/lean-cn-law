import Binder59
namespace LinkRaw59
open Surface59 Binder59
abbrev Left := Except59.Split × (Txt × Txt) × (Txt × Txt)
abbrev Right := Head × Head
abbrev Frame := Left × Right

-- lexical grammar. Only equality of strings, never identity of the referenced case.
def isA := "为".toList
def mode := "应当".toList
def modal : Mark := ⟨"的，".toList,mode⟩
def cited : Mark := ⟨"提交".toList,"作为".toList⟩
def named (x : Txt × Txt) : Bool := !x.1.isEmpty && !x.2.isEmpty
def full (x : Head) : Bool := !x.before.isEmpty && !x.subject.isEmpty && !x.action.isEmpty
def left (t : Txt) : List Left :=
  (Except59.options t).flatMap fun p =>
    ((cuts p.gate isA).filter named).flatMap fun l =>
      ((cuts p.payload mode).filter named).map fun a => (p,l,a)
def right (u : Txt) : List Right :=
  (parse [modal] u full).flatMap fun h =>
    (parse [cited] h.before full).map fun b => (h,b)
def sync (l : Left) (r : Right) : Bool :=
  l.2.1.2 == r.2.subject && l.2.2.1 == r.1.subject
def generate (t u : Txt) : List Frame :=
  (left t).flatMap fun l => ((right u).filter (sync l)).map fun r => (l,r)

def leftSpec (t : Txt) (l : Left) :=
  (Except59.showText l.1 = t ∧ Except59.real l.1 = true) ∧
  (l.1.gate = l.2.1.1 ++ (isA ++ l.2.1.2) ∧ named l.2.1 = true) ∧
  (l.1.payload = l.2.2.1 ++ (mode ++ l.2.2.2) ∧ named l.2.2 = true)
def rightSpec (u : Txt) (r : Right) :=
  (r.1.mark = modal ∧ render r.1 = u ∧ full r.1 = true) ∧
  (r.2.mark = cited ∧ render r.2 = r.1.before ∧ full r.2 = true)
def desc (t u : Txt) (f : Frame) :=
  leftSpec t f.1 ∧ rightSpec u f.2 ∧
  (f.1.2.1.2 = f.2.2.subject ∧ f.1.2.2.1 = f.2.1.subject)

theorem leftComplete (t : Txt) (l : Left) :
    l ∈ left t ↔ leftSpec t l := by
  rcases l with ⟨p,⟨a,b⟩,⟨c,d⟩⟩
  constructor
  · intro h
    obtain ⟨x,hx,y⟩ := List.mem_flatMap.mp h
    obtain ⟨f,hf,z⟩ := List.mem_flatMap.mp y
    obtain ⟨g,hg,e⟩ := List.mem_map.mp z
    cases e
    rw [List.mem_filter,splitIff] at hf hg
    exact ⟨(Except59.exactSplit t p).mp hx,⟨hf.1.2,hf.2⟩,⟨hg.1.2,hg.2⟩⟩
  · intro h
    refine List.mem_flatMap.mpr ⟨p,(Except59.exactSplit t p).mpr h.1,?_⟩
    refine List.mem_flatMap.mpr ⟨(a,b),List.mem_filter.mpr
      ⟨(splitIff _ _ _ _).mpr ⟨by decide,h.2.1.1⟩,h.2.1.2⟩,?_⟩
    exact List.mem_map.mpr ⟨(c,d),List.mem_filter.mpr
      ⟨(splitIff _ _ _ _).mpr ⟨by decide,h.2.2.1⟩,h.2.2.2⟩,rfl⟩

theorem rightComplete (t : Txt) (r : Right) :
    r ∈ right t ↔ rightSpec t r := by
  rcases r with ⟨a,b⟩
  constructor
  · intro h
    obtain ⟨p,hp,y⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,e⟩ := List.mem_map.mp y
    cases e
    rw [parseIff,List.mem_singleton] at hp hg
    exact ⟨⟨hp.1,hp.2.2.2⟩,⟨hg.1,hg.2.2.2⟩⟩
  · rintro ⟨⟨i,u,v⟩,j,x,y⟩
    refine List.mem_flatMap.mpr ⟨a,(parseIff _ _ _ _).mpr
      ⟨List.mem_singleton.mpr i,?_,?_,u,v⟩,?_⟩
    · change a.mark.lead ≠ []
      rw [show a.mark = modal from i]
      decide
    · change a.mark.mode ≠ []
      rw [show a.mark = modal from i]
      decide
    refine List.mem_map.mpr ⟨b,(parseIff _ _ _ _).mpr
      ⟨List.mem_singleton.mpr j,?_,?_,x,y⟩,rfl⟩
    · rw [show b.mark = cited from j]
      decide
    · rw [show b.mark = cited from j]
      decide

theorem exactPairs (t u : Txt) (f : Frame) :
    f ∈ generate t u ↔ desc t u f := by
  rcases f with ⟨l,r⟩
  constructor
  · intro h
    obtain ⟨x,hx,y⟩ := List.mem_flatMap.mp h
    obtain ⟨g,hg,e⟩ := List.mem_map.mp y
    cases e
    obtain ⟨hg,eq⟩ := List.mem_filter.mp hg
    exact ⟨(leftComplete _ _).mp hx,(rightComplete _ _).mp hg,by simpa [sync] using eq⟩
  · rintro ⟨i,j,h⟩
    exact List.mem_flatMap.mpr ⟨l,(leftComplete _ _).mpr i,List.mem_map.mpr
      ⟨r,List.mem_filter.mpr ⟨(rightComplete _ _).mpr j,by simpa [sync] using h⟩,rfl⟩⟩

open Binder59.K
def wording (f : Frame) : K → Txt
  | source => f.1.2.1.1
  | tagL => f.1.2.1.2
  | excA => f.1.1.left
  | excB => f.1.1.right
  | actor => f.2.2.before
  | tagR => f.2.2.subject
  | purpose => f.2.2.action
def table (s : Bool) (f : Frame) := (choose s).map (fun c => (c,wording f c))

theorem conditions {t u : Txt} {f : Frame} (hit : f ∈ generate t u) (s : Bool) :
    desc t u f ∧ wording f tagL = wording f tagR ∧
    Safe (valid s) out (· ∈ (table s f).map Prod.fst) ∧
    (table s f).length = (if s then 6 else 7) ∧
    ∀ a : List K, Safe (valid s) out (· ∈ a) → (table s f).length ≤ a.length := by
  have d := (exactPairs _ _ _).mp hit
  have h := optimum s
  refine ⟨d,d.2.2.1,?_,?_,?_⟩
  · have eq : (table s f).map Prod.fst = choose s := by simp [table,Function.comp_def]
    rw [eq]
    exact h.1
  · rw [table,List.length_map,h.2.1]
  · rw [table,List.length_map,h.2.1]
    exact h.2.2

-- Even the very same generated text and identical six visible values do not imply identity.
theorem unknownIdentity {t u : Txt} {f : Frame} (hit : f ∈ generate t u) :
    wording f tagL = wording f tagR ∧
    ¬ Safe (valid false) out (· ∈ (table true f).map Prod.fst) := by
  refine ⟨((exactPairs _ _ _).mp hit).2.2.1,?_⟩
  have eq : (table true f).map Prod.fst = choose true := by simp [table,Function.comp_def]
  rw [eq]
  intro bad
  have h := (optimum false).2.2 _ bad
  exact (by decide : ¬7 ≤ (choose true).length) h
end LinkRaw59
#print axioms LinkRaw59.leftComplete
#print axioms LinkRaw59.rightComplete
#print axioms LinkRaw59.exactPairs
#print axioms LinkRaw59.conditions
#print axioms LinkRaw59.unknownIdentity
