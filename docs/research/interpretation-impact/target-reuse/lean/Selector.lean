import TargetIndex

/- A small finite evaluator. Public arguments of decideAt are masks, permit
   and observations only. The answer-producing function is absent here. -/
namespace Selector
open Frontier TargetIndex

abbrev Row := List Nat
abbrev Data := List Row
def mask (m : Row) : Mask Nat := fun f => f ∈ m
def fam (xs : Data) := Rows (xs.map mask)
def sub (a b : Row) := a.all (fun f => b.contains f)
def keep (xs : Data) (m : Row) :=
  xs.all (fun r => !(sub r m) || sub m r)
def trim (xs : Data) := (xs.filter (keep xs)).eraseDups
def anyAt (xs : Data) (s : Row) :=
  xs.any fun m => s.all fun f => !(m.contains f)
def decideAt (live bad : Data) (permit : Bool) (s : Row) :=
  permit && anyAt live s && !anyAt bad s

theorem mem (xs : Data) (m : Mask Nat) : fam xs m ↔ ∃ r, r ∈ xs ∧ mask r = m := by
  simp [fam,Rows]

theorem sub_ok (a b : Row) : sub a b = true ↔ Sub (mask a) (mask b) := by
  simp [sub,Frontier.Sub,mask]

theorem keep_ok (xs : Data) (m : Row) :
    keep xs m = true ↔ ∀ q, fam xs q → Sub q (mask m) → Sub (mask m) q := by
  rw [keep,List.all_eq_true]
  constructor
  · intro h q hq k
    obtain ⟨r,hr,rfl⟩ := (mem xs q).mp hq
    have z := h r hr
    rw [(sub_ok r m).mpr k] at z
    exact (sub_ok m r).mp (by simpa using z)
  · intro h r hr
    cases e : sub r m with
    | false => simp
    | true =>
      have p := h (mask r) ((mem _ _).mpr ⟨r,hr,rfl⟩) ((sub_ok r m).mp e)
      simp [(sub_ok m r).mpr p]

theorem trim_ok (xs : Data) : fam (trim xs) = Min (fam xs) := by
  funext m
  apply propext
  rw [mem]
  constructor
  · rintro ⟨r,h,rfl⟩
    have k : r ∈ xs ∧ keep xs r = true := by simpa [trim] using h
    exact ⟨(mem _ _).mpr ⟨r,k.1,rfl⟩,(keep_ok xs r).mp k.2⟩
  · rintro ⟨h,k⟩
    obtain ⟨r,hr,rfl⟩ := (mem xs m).mp h
    exact ⟨r,by simp [trim,hr,(keep_ok xs r).mpr k],rfl⟩

theorem eval_ok (xs : Data) (s : Row) : anyAt xs s = true ↔ May (fam xs) (mask s) := by
  rw [anyAt,List.any_eq_true]
  constructor
  · rintro ⟨x,hx,a⟩
    exact ⟨_,(mem _ _).mpr ⟨x,hx,rfl⟩,by simpa [Alive,mask] using a⟩
  · rintro ⟨m,h,a⟩
    obtain ⟨x,hx,rfl⟩ := (mem xs m).mp h
    exact ⟨x,hx,by simpa [Alive,mask] using a⟩

theorem trimmed (xs : Data) (s : Row) : anyAt (trim xs) s = anyAt xs s := by
  apply Bool.eq_iff_iff.mpr
  rw [eval_ok,eval_ok,trim_ok]
  exact (finite_exact (xs.map mask) (mask s)).symm

variable {W I V : Type} (t : Safe46.Ticket W I V) (D : W → Prop) (ban : W → Mask Nat)
def asIndex (a : Data) (b : I → Data) : Index I Nat := ⟨fam a,fun i => fam (b i)⟩

theorem reflect (a : Data) (b : I → Data) (permit : I → Bool) (s : Row) (i : I) :
    decideAt (trim a) (trim (b i)) (permit i) s = true ↔
      Skip (asIndex a b) (fun j => permit j = true) (mask s) i := by
  rw [decideAt,trimmed,trimmed]
  simp only [Skip,asIndex,Bool.and_eq_true,Bool.not_eq_true',eval_ok]
  rw [show anyAt (b i) s = false ↔ ¬ May (fam (b i)) (mask s) by
    rw [← eval_ok]; simp]
  exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩

def reopen (a : Data) (b : I → Data) (p : I → Bool) (s : Row) : I → Prop :=
  fun i => ¬ decideAt (trim a) (trim (b i)) (p i) s = true

-- The two implications on the index are all the conservative mode needs.
theorem guarded {a : Data} {b : I → Data} {p : I → Bool}
    (h : Conservative t D ban (asIndex a b))
    (ok : ∀ i, p i = true → t.valid i) (s : Row) :
    Safe46.Correct t (Fibre D ban (mask s)) (reopen a b p s) := by
  apply (Safe46.correct_iff t _ _).mpr
  intro i n y
  exact n (sound t D ban h ok ((reflect _ _ _ _ _).mp y))

theorem optimum {a : Data} {b : I → Data} {p : I → Bool}
    (h : Faithful t D ban (asIndex a b)) (ok : ∀ i, p i = true ↔ t.valid i)
    (s : Row) :
    Safe46.Correct t (Fibre D ban (mask s)) (reopen a b p s) ∧
    ∀ q, Safe46.Correct t (Fibre D ban (mask s)) q →
      ∀ i, reopen a b p s i → q i := by
  refine ⟨guarded t D ban h.1 (fun i => (ok i).mp) s,?_⟩
  intro q hq i r
  apply (Safe46.correct_iff t _ _).mp hq i
  intro c
  have k := (accurate t D ban h (mask s) i).mpr c
  exact r ((reflect a b p s i).mpr ⟨k.1,(ok i).mpr k.2.1,k.2.2⟩)

-- This is intentionally a thunk. Deciding to copy the old cell need not call it.
def execute (copy : Bool) (old : V) (fresh : Unit → V) : V × Nat :=
  if copy then (old,0) else (fresh (),1)

theorem replay {a : Data} {b : I → Data} {p : I → Bool}
    (h : Conservative t D ban (asIndex a b)) (ok : ∀ i, p i = true → t.valid i)
    (s : Row) (i : I) (w : W) (hw : Fibre D ban (mask s) w) :
    execute (decideAt (trim a) (trim (b i)) (p i) s) (t.old i) (fun _ => t.fresh w i) =
      (t.fresh w i, if decideAt (trim a) (trim (b i)) (p i) s then 0 else 1) := by
  cases hcopy : decideAt (trim a) (trim (b i)) (p i) s with
  | false => rfl
  | true =>
    have c := sound t D ban h ok ((reflect a b p s i).mp hcopy)
    simp [execute,c.2.2 w hw]

end Selector
