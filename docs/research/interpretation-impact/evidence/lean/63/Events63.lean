import Std

/-! A trace is a completed factual scenario, not the physical audit log.
Pieces of reliable evidence concerning a single action may have been joined
beforehand. Distinct actions may never be stitched together. -/
namespace Events63
structure Event where
  customer : Bool
  product : Bool
  checkout : Bool
  time : Bool
  disclosedSubject : Bool
  deliberate : Bool
  via : Bool
  deriving DecidableEq, Repr

def valid (e : Event) :=
  e.customer && e.product && e.checkout && e.time && e.disclosedSubject && e.deliberate
def A (x : List Event) := x.any valid
def H (x : List Event) := x.any (fun e => valid e && e.via)
def someAct (e : Event) :=
  e.customer = true ∧ e.product = true ∧ e.checkout = true ∧ e.time = true ∧
  e.disclosedSubject = true ∧ e.deliberate = true

theorem single (x) : A x = true ↔ ∃ e ∈ x, someAct e := by
  simp [A,someAct,valid,List.any_eq_true,and_assoc]
theorem channel (x) : H x = true ↔ ∃ e ∈ x, someAct e ∧ e.via = true := by
  simp [H,someAct,valid,List.any_eq_true,and_assoc]
theorem linked (x) : H x = true → A x = true := by
  intro h
  obtain ⟨e,m,p,_⟩ := (channel x).mp h
  exact (single x).mpr ⟨e,m,p⟩

def good (via : Bool) : Event := ⟨true,true,true,true,true,true,via⟩
def defaultOnly : Event := {good true with deliberate:=false}
def alien : Event := {good true with customer:=false}
def other : Event := {good true with checkout:=false}
def pooled (x : List Event) :=
  x.any (·.customer) && x.any (·.product) && x.any (·.checkout) &&
    x.any (·.time) && x.any (·.disclosedSubject) && x.any (·.deliberate)

theorem mixing : pooled [alien,other] = true ∧ A [alien,other] = false ∧
    A [good false] = true ∧ H [good false] = false ∧
    A [defaultOnly] = false ∧ A [defaultOnly,good false] = true := by decide

theorem no_shorter (x) (h : pooled x = true) (b : A x = false) : 2 ≤ x.length := by
  cases x with
  | nil => contradiction
  | cons a t =>
    cases t with
    | nil =>
      have e : pooled [a] = A [a] := by simp [pooled,A,valid]
      exact False.elim (Bool.false_ne_true (b.symm.trans (e.symm.trans h)))
    | cons => simp

/- An interval of histories under inclusion, without multiplicity tests.
Correlations must be encoded by a narrower family if not every subtrace is feasible. -/
def Range (lo hi x : List Event) := lo ⊆ x ∧ x ⊆ hi
def AnyPair (lo hi : List Event) (a h : Bool) :=
  ∃ x, Range lo hi x ∧ A x = a ∧ H x = h
def admits (l h v : Bool) := (l = true → v = true) ∧ (v = true → h = true)
def outside (e : Event) := valid e && !e.via

theorem inclusion {x y : List Event} (m : x ⊆ y) (f : Event → Bool)
    (a : x.any f = true) : y.any f = true := by
  obtain ⟨e,u,v⟩ := List.any_eq_true.mp a
  exact List.any_eq_true.mpr ⟨e,m u,v⟩

theorem must {lo hi : List Event} (live : lo ⊆ hi) (f : Event → Bool) (b : Bool) :
    (∃ x, Range lo hi x ∧ x.any f = b) ↔ admits (lo.any f) (hi.any f) b := by
  constructor
  · rintro ⟨x,⟨u,v⟩,rfl⟩
    exact ⟨inclusion u f,inclusion v f⟩
  · rintro ⟨u,v⟩
    cases b with
    | false =>
      refine ⟨lo,⟨fun _ a => a,live⟩,?_⟩
      cases h : lo.any f with
      | false => rfl
      | true => exact (u h).symm
    | true => exact ⟨hi,⟨live,fun _ a => a⟩,v rfl⟩

theorem still_true {lo hi : List Event} (yes : A lo = true) :
    ∀ x, Range lo hi x → A x = true := fun _ h => inclusion h.1 _ yes

theorem unknown {lo hi : List Event} (live : lo ⊆ hi) :
    ((∃ x, Range lo hi x ∧ A x = false) ∧ (∃ x, Range lo hi x ∧ A x = true))
       ↔ (A lo = false ∧ A hi = true) := by
  unfold A
  rw [must live,must live]
  unfold admits
  cases lo.any valid <;> cases hi.any valid <;> decide

theorem outside_witness {x} (a : A x = true) (h : H x = false) :
    x.any outside = true := by
  obtain ⟨e,m,g⟩ := List.any_eq_true.mp a
  have n : e.via = false := by
    cases d : e.via with
    | false => rfl
    | true =>
      have y : H x = true := List.any_eq_true.mpr ⟨e,m,by simp [g,d]⟩
      exact Bool.false_ne_true (h.symm.trans y) |>.elim
  exact List.any_eq_true.mpr ⟨e,m,by simp [outside,g,n]⟩

theorem pairs {lo hi} (live : lo ⊆ hi) (a h : Bool) :
    AnyPair lo hi a h ↔
      admits (A lo) (A hi) a ∧ admits (H lo) (H hi) h ∧ (h = true → a = true) ∧
        (a = true → h = false → hi.any outside = true) := by
  constructor
  · rintro ⟨x,m,rfl,rfl⟩
    exact ⟨(must live valid _).mp ⟨x,m,rfl⟩,(must live _ _).mp ⟨x,m,rfl⟩,linked x,
      fun u v => inclusion m.2 _ (outside_witness u v)⟩
  · rintro ⟨⟨la,ha⟩,⟨lh,hh⟩,inc,otherWay⟩
    have z {b : Bool} (k : b = true → false = true) : b = false := by
      cases b
      · rfl
      · exact (k rfl).symm
    cases h with
    | true => exact ⟨hi,⟨live,fun _ a => a⟩,(ha (inc rfl)).trans (inc rfl).symm,hh rfl⟩
    | false =>
      cases a with
      | false => exact ⟨lo,⟨fun _ m => m,live⟩,z la,z lh⟩
      | true =>
        obtain ⟨e,m,g⟩ := List.any_eq_true.mp (otherWay rfl rfl)
        simp [outside] at g
        refine ⟨e::lo,⟨fun _ q => List.mem_cons_of_mem _ q,?_⟩,?_,?_⟩
        · intro w q
          rcases List.mem_cons.mp q with rfl|u
          · exact m
          · exact live u
        · simp [A,g.1]
        · have f := z lh
          unfold H at *
          simp [g.2,f]

/-- Every single projection is plausible; their conjunction is impossible. -/
theorem midpoint :
    admits (A []) (A [good true]) true ∧ admits (H []) (H [good true]) false ∧
    ¬AnyPair [] [good true] true false := by
  rw [pairs (by simp)]
  unfold admits
  decide
end Events63
