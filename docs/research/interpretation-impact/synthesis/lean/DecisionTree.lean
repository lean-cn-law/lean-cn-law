import BatchBridge

/- Complete, deterministic, zero-error binary trees with depth at most n.
   A redundant question pads an early leaf. Costs are per status bit. -/
namespace S3Tree
open S3Ask S3Batch S3Port

abbrev Domain := Status → Prop
def all : Domain := fun _ => True
def solves {Y : Type} (D : Domain) (f : Status → Y) : Nat → Prop
  | 0 => ∀ a b, D a → D b → f a = f b
  | n+1 => ∃ i, ∀ b : Bool, solves (fun v => D v ∧ v i = b) f n

-- Fix any list of answers to constants. Each coordinate of the simulation
-- uses only the corresponding input bit, so a query costs at most one.
theorem restrictTree {X Y : Type} (n : Nat) (D E : Domain)
    (f : Status → X) (g : Status → Y) (enc : Status → Status)
    (localBit : ∀ i, ∃ t : Bool → Bool, ∀ v, enc v i = t (v i))
    (inside : ∀ v, E v → D (enc v))
    (factor : ∀ u v, E u → E v → f (enc u) = f (enc v) → g u = g v)
    (t : solves D f n) : solves E g n := by
  induction n generalizing D E with
  | zero =>
    exact fun a b ha hb => factor a b ha hb (t (enc a) (enc b) (inside a ha) (inside b hb))
  | succ n ih =>
    obtain ⟨i,sub⟩ := t
    obtain ⟨step,eq⟩ := localBit i
    refine ⟨i,fun b => ih (fun v => D v ∧ v i = step b)
      (fun v => E v ∧ v i = b) ?_ ?_ (sub (step b))⟩
    · exact fun v h => ⟨inside v h.1,by rw [eq v,h.2]⟩
    · exact fun u v hu hv => factor u v hu.1 hv.1

theorem upper {X : Type} (D : Domain) (f : Status → X) (q : List Nat)
    (ok : ∀ a b, D a → D b → agree a b q → f a = f b) :
    solves D f q.length := by
  induction q generalizing D with
  | nil => exact fun a b ha hb => ok a b ha hb (fun _ z => by cases z)
  | cons i q ih =>
    refine ⟨i,fun b => ih (fun v => D v ∧ v i = b) ?_⟩
    intro x y hx hy eq
    refine ok x y hx.1 hy.1 ?_
    intro j h
    rcases List.mem_cons.mp h with e|tail
    · rw [e,hy.2,hx.2]
    · exact eq j tail

def pin (c : List Nat) (v u : Status) : Status :=
  fun i => if i ∈ c then v i else u i

theorem visible (c : List Nat) (v : Status) :
    ∀ i, ∃ t : Bool → Bool, ∀ u, pin c v u i = t (u i) :=
  fun i => ⟨fun b => if i ∈ c then v i else b,fun _ => rfl⟩

theorem matchPin (c : List Nat) (v u : Status) : agree v (pin c v u) c :=
  fun i m => by simp [pin,m]

theorem subproblem (p : Port) (v : Status) (c : List Nat)
    (pending : ¬settledYes p v c) (u : Status) :
    can p (pin c v u) = can (residual p v c) u := by
  apply propext
  rw [reduce p v _ c (matchPin c v u) pending]
  apply local_congr
  intro i hi
  have miss : i ∉ c := of_decide_eq_true (List.mem_filter.mp hi).2
  simp [pin,miss]

theorem pin_restrict (p : Port) (v : Status) (c : List Nat)
    (pending : ¬settledYes p v c) (n : Nat)
    (t : solves (fun u => agree v u c) (can p) n) :
    solves all (can (residual p v c)) n := by
  refine restrictTree n _ _ _ _ (pin c v) (visible c v)
    (fun u _ => matchPin c v u) ?_ t
  intro a b _ _ h
  rw [subproblem p v c pending a,subproblem p v c pending b] at h
  exact h

def everyone (p : Port) := ∀ j ∈ p.ids, p.nominated j = true

-- A normal form in which every supplier can be pivotal.
structure Hard (p : Port) : Prop where
  unique : p.ids.Nodup
  positive : 0 < p.k
  enough : p.k ≤ p.ids.length
  candidate : ∃ j ∈ p.ids, p.nominated j = true
  regular : 1 < p.k ∨ p.k = p.ids.length ∨ everyone p

theorem keep_all (xs : List Nat) : xs.filter (fun _ => true) = xs :=
  List.filter_eq_self.mpr fun _ _ => rfl

theorem genuine (p : Port) (h : Hard p) :
    can p (fun _ => true) ∧ ¬can p (fun _ => false) := by
  obtain ⟨x,hx,n⟩ := h.candidate
  refine ⟨⟨?_,x,List.mem_filter.mpr ⟨hx,n⟩,rfl⟩,?_⟩
  · simpa [alive,keep_all] using h.enough
  · simp [can]

theorem knownOne (p : Port) (d : p.ids.Nodup) (i : Nat) (hi : i ∈ p.ids) :
    knownList p [i] = [i] := by
  have form : ∀ xs : List Nat, xs.Nodup → i ∈ xs → xs.filter (fun j => decide (j = i)) = [i] := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro nd hit
      obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
      by_cases e : x = i
      · subst x
        have empty : xs.filter (fun j => decide (j = i)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y mem
          simp
          exact fun yEq => out (yEq ▸ mem)
        simp [empty]
      · have rest := (List.mem_cons.mp hit).resolve_left (Ne.symm e)
        simp [e,ih tail rest]
  simpa [knownList] using form p.ids d hi

theorem left_count (p : Port) (d : p.ids.Nodup) (i : Nat) (hi : i ∈ p.ids) :
    p.ids.length = 1 + (rest p [i]).length := by
  have e : (p.ids.filter (fun _ => true)).length =
      ((knownList p [i]).filter (fun _ => true)).length +
      ((rest p [i]).filter (fun _ => true)).length :=
    partition_count p.ids [i] _ _ (fun _ _ => rfl)
  simpa [knownOne p d i hi,keep_all] using e

theorem rest_iff (p : Port) (j i : Nat) :
    j ∈ rest p [i] ↔ j ∈ p.ids ∧ j ≠ i := by simp [rest]

-- If a nominee is still needed we keep one in reserve. If it is the
-- only nominee, an affirmative answer keeps the count threshold live.
theorem hard_step (p : Port) (h : Hard p) (many : 1 < p.ids.length)
    (i : Nat) (hi : i ∈ p.ids) :
    ∃ b : Bool, ¬settledYes p (fun _ => b) [i] ∧ Hard (residual p (fun _ => b) [i]) := by
  have size := left_count p h.unique i hi
  have first := knownOne p h.unique i hi
  have nd : (rest p [i]).Nodup := cut h.unique _
  have one : ∃ y, y ∈ rest p [i] := List.length_pos_iff_exists_mem.mp (by omega)
  have rem : ∀ x, p.nominated x = false → x = i →
      ∃ y ∈ rest p [i], p.nominated y = true := by
    rintro x no rfl
    obtain ⟨y,mem,ok⟩ := h.candidate
    exact ⟨y,(rest_iff ..).mpr ⟨mem,fun e => by rw [e,no] at ok; contradiction⟩,ok⟩
  have pos := h.positive
  have bound := h.enough
  by_cases k : p.k = 1
  · have every : everyone p := h.regular.resolve_left (by omega) |>.resolve_left (by omega)
    refine ⟨false,by simp [settledYes,ticket,first],nd,?_,?_,?_,?_⟩
    · simp [residual,k]
    · simp [residual,k]
      omega
    · obtain ⟨y,mem⟩ := one
      exact ⟨y,mem,by simp [residual,every y ((rest_iff ..).mp mem).1]⟩
    · refine .inr (.inr ?_)
      intro j hj
      simp [residual,every j ((rest_iff ..).mp hj).1]
  · have gt : 1 < p.k := by omega
    cases nominee : p.nominated i
    · obtain ⟨y,mem,ok⟩ := rem i nominee rfl
      by_cases full : p.k = p.ids.length
      · refine ⟨true,by simp [settledYes,ticket,first,nominee],nd,?_,?_,
          ⟨y,mem,by simp [residual,ok]⟩,.inr (.inl ?_)⟩ <;>
          simp [residual,credit,first] <;> omega
      · refine ⟨false,by simp [settledYes,ticket,first],nd,?_,?_,
          ⟨y,mem,by simp [residual,ok]⟩,.inl ?_⟩ <;>
          simp [residual,credit,first] <;> omega
    · obtain ⟨y,mem⟩ := one
      refine ⟨true,?_,nd,?_,?_,⟨y,mem,?_⟩,.inr (.inr ?_)⟩
      · simp [settledYes,credit,first]; omega
      · simp [residual,credit,first]; omega
      · simp [residual,credit,first]; omega
      · simp [residual,ticket,first,nominee]
      · intro j _
        simp [residual,ticket,first,nominee]

end S3Tree
