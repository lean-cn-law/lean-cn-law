import Trust
import S4Master

namespace S5
open S5Trust
structure Book (W E H : Type) where
  rows : List W
  masks : List H
  intact : H → E → Bool
  allow : E → W → Bool

def chosen {E : Type} (s : List E) : E → Prop := fun e => e ∈ s
inductive Status where
  | empty | conflict | holds | fails | mixed
  deriving Repr, DecidableEq

namespace Book
variable {W E H : Type} (b : Book W E H) (s : List E)
def model : Model W E H :=
  ⟨(· ∈ b.rows), (· ∈ b.masks), fun h e => b.intact h e = true,
    fun e x => b.allow e x = true⟩
def test (x : W) (u : H) := s.all fun e => !b.intact u e || b.allow e x
def kept (x : W) := b.masks.any (b.test s x)
def live := b.rows.filter (b.kept s)
def which (bad : W → Bool) :=
  if b.rows.isEmpty then Status.empty
  else if (b.live s).isEmpty then .conflict
  else if (b.live s).any bad then
    if (b.live s).all bad then .fails else .mixed
  else .holds
def present (a : W → Bool) := (b.live s).any a

theorem test_iff (x : W) (u : H) :
    b.test s x u = true ↔ ∀ e ∈ s, b.intact u e = true → b.allow e x = true := by
  simp only [test,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro a e m i
    exact (a e m).resolve_left (by simp [i])
  · intro a e m
    cases t : b.intact u e with
    | false => exact .inl rfl
    | true => exact .inr (a e m t)

theorem mem (x : W) : x ∈ b.live s ↔ b.model.May (chosen s) x := by
  simp only [live,List.mem_filter,kept,List.any_eq_true,test_iff]
  constructor
  · rintro ⟨i,u,m,v⟩
    exact ⟨u,i,m,v⟩
  · rintro ⟨u,i,m,v⟩
    exact ⟨i,u,m,v⟩

theorem domain {x : W} (h : x ∈ b.live s) : x ∈ b.rows :=
  (List.mem_filter.mp h).1

theorem nonempty : b.live s ≠ [] ↔ b.model.Live (chosen s) := by
  rw [← List.length_pos_iff]
  constructor
  · intro l
    exact ⟨_,(b.mem s _).mp (List.getElem_mem l)⟩
  · rintro ⟨x,v⟩
    exact List.length_pos_of_mem ((b.mem s x).mpr v)

theorem present_iff (a : W → Bool) : b.present s a = true ↔
    b.model.Active (chosen s) (fun w => a w = true) := by
  simp only [present,List.any_eq_true,mem,Model.Active]

theorem empty_iff (bad : W → Bool) :
    b.which s bad = .empty ↔ b.rows = [] := by
  cases a : (b.live s).any bad <;> cases u : (b.live s).all bad <;>
    by_cases h : b.live s = [] <;> by_cases k : b.rows = [] <;>
    simp [which,k,h,a,u]

theorem conflict_iff (bad : W → Bool) :
    b.which s bad = .conflict ↔ b.rows ≠ [] ∧ ¬b.model.Live (chosen s) := by
  rw [← nonempty]
  cases a : (b.live s).any bad <;> cases u : (b.live s).all bad <;>
    by_cases h : b.live s = [] <;> by_cases k : b.rows = [] <;>
    simp [which,k,h,a,u]

theorem holds_iff (bad : W → Bool) :
    b.which s bad = .holds ↔
      b.model.Release (chosen s) (fun w => bad w ≠ true) := by
  have eq : b.model.Entails (chosen s) (fun w => bad w ≠ true) ↔
      ¬ (b.live s).any bad = true := by
    rw [List.any_eq_true]
    simp [Model.Entails,mem]
  rw [Model.Release,← nonempty, eq]
  by_cases k : b.rows = []
  · simp [which,k,live]
  by_cases v : b.live s = []
  · simp [which,k,v]
  cases a : (b.live s).any bad <;> cases u : (b.live s).all bad <;>
    simp [which,k,v,a,u]

theorem mixed_iff (bad : W → Bool) :
    b.which s bad = .mixed ↔
      b.present s bad = true ∧ b.present s (fun w => !bad w) = true := by
  have v : (b.live s).all bad = true ↔
      ¬ b.present s (fun w => !bad w) = true := by
    simp [present,List.all_eq_true,List.any_eq_true]
  by_cases n : b.rows = []
  · simp [which,present,live,n]
  by_cases k : b.live s = []
  · simp [which,present,k,n]
  simp only [which,List.isEmpty_iff,n,k,ite_false,v,← show
    b.present s bad = (b.live s).any bad from rfl]
  by_cases p : b.present s bad = true <;>
    by_cases q : b.present s (fun w => !bad w) = true <;> simp [p,q]

theorem fails_iff (bad : W → Bool) : b.which s bad = .fails ↔
    b.model.Release (chosen s) (fun w => bad w = true) := by
  rw [Model.Release,← nonempty]
  by_cases k : b.rows = []
  · simp [which,k,live]
  by_cases v : b.live s = []
  · simp [which,k,v]
  have z : (b.live s).all bad = true → (b.live s).any bad = true := by
    intro d
    obtain ⟨x,h⟩ := (b.nonempty s).mp v
    exact List.any_eq_true.mpr ⟨x,(b.mem s _).mpr h,(List.all_eq_true.mp d) x ((b.mem s _).mpr h)⟩
  have eq : b.model.Entails (chosen s) (fun w => bad w = true) ↔ (b.live s).all bad = true := by
    simp only [Model.Entails, List.all_eq_true, mem]
  by_cases f : (b.live s).all bad = true
  · simp [which,k,v,f,z f,eq]
  · simp [which,k,v,f,eq]; split <;> simp

end Book
end S5
