import Checklist
/- Reduce a general finite weighted cover to the S4 sufficient-certificate
   engine. Opponents pair with a single reference. There is no call to an
   oracle for the legal output. One choice can defeat many opponents. -/
namespace S5Block
open S4Menu Pool52
variable {Z E : Type} (targets : List Z) (hit : Z → E → Bool)
  (price : E → Nat) (menu s : List E)

def hits := ∀ z ∈ targets, ∃ e ∈ s, hit z e = true
def minimum := s ⊆ menu ∧ hits targets hit s ∧
  ∀ t : List E, t ⊆ menu → hits targets hit t → total price s ≤ total price t
def tasks : List (Option Z) := none :: targets.map some
def signal : Option Z → E → Bool
  | none => fun _ => false
  | some z => hit z
def focus (z : Option Z) := z.isNone
def colour (z : Option Z) := z.isSome
def solve := select (signal hit) colour price menu (tasks targets) focus

theorem hit_iff :
    works (signal hit) colour (tasks targets) focus s ↔ hits targets hit s := by
  constructor
  · intro a z m
    have c := a none List.mem_cons_self rfl
    have h := (point_iff ..).mp c (some z)
      (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨z,m,rfl⟩))) (by simp [colour])
    obtain ⟨e,u,f⟩ := h
    exact ⟨e,u,by change false ≠ hit z e at f; cases g : hit z e <;> simp [g] at f ⊢⟩
  · intro a x i f
    cases x with
    | some x => contradiction
    | none =>
      apply (point_iff ..).mpr
      intro y h n
      cases y with
      | none => contradiction
      | some z =>
        have m : z ∈ targets := by simpa [tasks] using h
        obtain ⟨e,es,d⟩ := a z m
        exact ⟨e,es,by simp [signal,d]⟩

theorem best (e : solve targets hit price menu = some s) :
    minimum targets hit price menu s := by
  obtain ⟨sub,ok,l⟩ := select_minimum _ _ _ _ _ _ e
  exact ⟨sub,(hit_iff ..).mp ok,fun t m q => l t m ((hit_iff ..).mpr q)⟩

theorem no :
    solve targets hit price menu = none ↔ ¬hits targets hit menu := by
  rw [solve,select_none,← failed,hit_iff]

theorem cheaper (b : minimum targets hit price menu s) (t : List E)
    (sub : t ⊆ menu) (cost : total price t < total price s) :
    ∃ z ∈ targets, ∀ e ∈ t, hit z e = false := by
  have n : ¬hits targets hit t := fun v => Nat.not_le.mpr cost (b.2.2 t sub v)
  apply Classical.byContradiction
  intro u
  apply n
  intro z a
  apply Classical.byContradiction
  intro v
  exact u ⟨z,a,fun e i => by cases h : hit z e; exact rfl; exact (v ⟨e,i,h⟩).elim⟩

end S5Block
