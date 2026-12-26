import Label6
import Panel
/- The executable carrier uses exactly S5.Book. The new proof connects
   it to quantification over all admissible identity completions. -/
namespace S6.Engine
open S5 S5Panel File

structure Card where
  p : Panel
  spec : Spec String
  names : List String

variable (b : Card)
def deps (e : Item) (i : String) := i ∈ e.deps
def test (e : Item) (w : String) := allows e w = true
def guard {k : Nat} (g : Tag String k) (e : Item) :=
  e.deps.all fun i => (g i).isNone
theorem guard_iff {k : Nat} (g : Tag String k) (e : Item) :
    guard g e = true ↔ ¬Hit deps (Spec.mark g) e := by
  rw [guard,List.all_eq_true]
  constructor
  · rintro live ⟨i,c,a,m⟩
    have d := live i a
    rw [show g i = some c from m] at d
    contradiction
  · intro no i h
    cases t : g i with
    | none => rfl
    | some c => exact (no ⟨i,c,h,t⟩).elim

-- Add all mentioned endpoints and dependencies explicitly. The
-- external parser separately rejects undeclared input role names.
def mentioned := b.names ++ b.p.menu.flatMap Item.deps
def book : Book String Item (Tag String b.p.k) :=
  ⟨b.p.rows,b.spec.masks (mentioned b) b.p.k,guard,allows⟩
def survived (s : List Item) (w : String) :=
  b.spec.file.Possible b.p.k deps (· ∈ b.p.rows) test (chosen s) w

variable (s : List Item)
theorem correct (ok : b.spec.sane = true) (sub : s ⊆ b.p.menu) (w : String) :
    w ∈ (book b).live s ↔ survived b s w := by
  rw [Book.mem]
  constructor
  · rintro ⟨g,i,t,u⟩
    have hm : g ∈ b.spec.masks (mentioned b) b.p.k := t
    obtain ⟨_,m⟩ := List.mem_filter.mp hm
    rw [Bool.and_eq_true] at m
    refine ⟨i,b.spec.consistent.mp ok,Spec.mark g,b.spec.paint g m.1 m.2,?_⟩
    intro e l h
    exact Classical.byContradiction fun z => h (u e l ((guard_iff g e).mpr z))
  · rintro ⟨i,_,f,q,u⟩
    obtain ⟨g,v,c⟩ := b.spec.represent q (mentioned b)
    refine ⟨g,i,v,?_⟩
    intro e l x
    apply Classical.byContradiction
    intro n
    obtain ⟨j,k,d,o⟩ := u e l n
    have inU : j ∈ mentioned b :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,sub l,d⟩)
    exact (guard_iff g e).mp x ⟨j,k,d,(c j inU k).mpr o⟩

theorem againstGraphs (ok : b.spec.sane = true) (sub : s ⊆ b.p.menu) (w : String) :
    w ∈ (book b).live s ↔
      ((b.spec.file.allGraphs b.p.k deps).observe (· ∈ b.p.rows) test).May (chosen s) w :=
  (correct b s ok sub w).trans (b.spec.file.obstruction ..).symm

def verdict := if b.spec.sane then some ((book b).which b.p.menu b.p.bad.contains) else none
def support := if b.spec.sane then (book b).prepare b.p.menu Item.price b.p.bad.contains else none
def exactCost := if b.spec.sane then (book b).retain b.p.menu Item.price else none

theorem invalid : verdict b = none ↔ ¬∃ r, b.spec.file.Valid r := by
  rw [File.feasible,← b.spec.consistent]
  cases h : b.spec.sane <;> simp [verdict,h]

theorem holds :
    verdict b = some .holds ↔
      (∃ w, survived b b.p.menu w) ∧ ∀ w, survived b b.p.menu w → b.p.bad.contains w ≠ true := by
  by_cases ok : b.spec.sane = true
  · rw [verdict,ite_eq_left ok,Option.some.injEq,Book.holds_iff]
    have eq := fun w => ((book b).mem b.p.menu w).symm.trans
      (correct b b.p.menu ok (fun _ x => x) w)
    simp only [S5Trust.Model.Release,S5Trust.Model.Live,S5Trust.Model.Entails,eq]
  · have no : ¬∃ w, survived b b.p.menu w := fun ⟨_,h⟩ => ok (b.spec.consistent.mpr h.2.1)
    simp [verdict,ok,no]

theorem supported (a : support b = some s) :
    verdict b = some .holds ∧ (book b).best b.p.menu Item.price b.p.bad.contains s := by
  unfold support at a
  split at a
  · rename_i h
    rw [verdict,ite_eq_left h]
    exact ⟨congrArg _ ((Book.prepare_iff ..).mp ⟨_,a⟩),
      ((book b).release _ _ _ _ a).2.1⟩
  · contradiction

theorem faithful (a : exactCost b = some s) :
    s ⊆ b.p.menu ∧ (∀ w, survived b s w ↔ survived b b.p.menu w) ∧
    ∀ q : List Item, q ⊆ b.p.menu → (∀ w, survived b q w ↔ survived b b.p.menu w) →
      Pool52.total Item.price s ≤ Pool52.total Item.price q := by
  unfold exactCost at a
  split at a
  · rename_i h
    obtain ⟨_,u,f,v⟩ := (book b).preserve _ _ _ a
    have full := correct b b.p.menu h (fun _ x => x)
    refine ⟨u,?_,?_⟩
    · intro w
      exact (correct b s h u w).symm.trans ((f w).trans (full w))
    · intro q m l
      exact v q m (fun w => (correct b q h m w).trans ((l w).trans (full w).symm))
  · contradiction

def plans : List Item → List (List Item)
  | [] => [[]]
  | x :: xs => let q := plans xs; q ++ q.map (x :: ·)

def display : IO Unit := do
  let id := b.p.id
  let ys := if b.spec.sane then (book b).live b.p.menu else []
  let status := match verdict b with
    | none => "invalid_lineage"
    | some v => S5Panel.tag v
  IO.println (String.intercalate "\t" [id,status,String.intercalate "," ys,
    String.intercalate "," (ys.filter b.p.trigger.contains),
    S5Panel.priced (support b),S5Panel.priced (exactCost b)])
  for t in (plans b.p.menu) do
    let visible := if b.spec.sane then (book b).live t else []
    IO.println (String.intercalate "\t" ["S",id,String.intercalate "," (t.map Item.id),
      String.intercalate "," visible])
end S6.Engine
