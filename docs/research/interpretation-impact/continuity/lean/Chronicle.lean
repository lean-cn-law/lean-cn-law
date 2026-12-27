import Carry
namespace Chronicle
variable {T R : Type}
-- The source is external. Stop is an independently authenticated EXCLUSIVE end
-- for the same scope as src, not a cursor read from the receiver's last row.
abbrev Event (R : Type) := (R → Prop) × (R → Prop)
def fetch (src : Nat → T) (start : Nat) : Nat → List (Nat × T)
  | 0 => []
  | n+1 => (start,src start) :: fetch src (start+1) n
def linked (src : Nat → T) (start stop : Nat) : List (Nat × T) → Prop
  | [] => start = stop
  | a::xs => a = (start,src start) ∧ linked src (start+1) stop xs

theorem span (src : Nat → T) (start stop : Nat) (xs : List (Nat × T)) :
    linked src start stop xs ↔ start + xs.length = stop ∧ xs = fetch src start xs.length := by
  induction xs generalizing start with
  | nil => simp [linked,fetch]
  | cons a xs ih =>
    rw [linked,ih,List.length_cons,fetch,List.cons.injEq]
    constructor
    · rintro ⟨eq,h,k⟩
      exact ⟨by omega,eq,k⟩
    · rintro ⟨h,eq,k⟩
      exact ⟨eq,by omega,k⟩

theorem anchored (src : Nat → T) (start n : Nat) (xs : List (Nat × T)) :
    linked src start (start+n) xs ↔ xs = fetch src start n := by
  rw [span]
  constructor
  · rintro ⟨h,r⟩
    rwa [← Nat.add_left_cancel h]
  · rintro rfl
    have size : (fetch src start n).length = n := by
      induction n generalizing start with
      | zero => rfl
      | succ _ ih => simp [fetch,ih]
    simp [size]

theorem supplied (src : Nat → T) (start n : Nat) (xs : List (Nat × T))
    (ok : linked src start (start+n) xs) (run : List T → R) :
    run (xs.map Prod.snd) = run ((fetch src start n).map Prod.snd) :=
  congrArg (fun z => run (z.map Prod.snd)) ((anchored src start n xs).mp ok)

def now (init : R → Prop) (es : List (Event R)) (r : R) :=
  Carry.replay r (init r) es
def retained (init : R → Prop) (es : List (Event R)) (r : R) :=
  init r ∧ ∀ a ∈ es, a.1 r
def issued (es : List (Event R)) (r : R) :=
  ∃ pre e post, es = pre ++ e :: post ∧ e.2 r ∧ ∀ a ∈ post, a.1 r

theorem replay (init : R → Prop) (es : List (Event R)) (r : R) :
    now init es r ↔ retained init es r ∨ issued es r := by
  induction es generalizing init with
  | nil => simp [now,Carry.replay,retained,issued]
  | cons a t ih =>
    change now (Carry.next init a.1 a.2) t r ↔ _
    rw [ih]
    constructor
    · rintro (⟨(fresh|⟨keep,h⟩),allK⟩|⟨pre,e,post,eq,f,k⟩)
      · exact .inr ⟨[],a,t,rfl,fresh,allK⟩
      · exact .inl ⟨h,by simpa using And.intro keep allK⟩
      · exact .inr ⟨a::pre,e,post,congrArg (List.cons a) eq,f,k⟩
    · rintro (⟨h,allK⟩|⟨pre,e,post,eq,f,k⟩)
      · exact .inl ⟨.inr ⟨allK a (by simp),h⟩,fun b hb => allK b (List.mem_cons_of_mem _ hb)⟩
      · cases pre with
        | nil =>
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          exact .inl ⟨.inl f,k⟩
        | cons b pre =>
          exact .inr ⟨pre,e,post,(List.cons.inj eq).2,f,k⟩

theorem lost {init : R → Prop} {es : List (Event R)} {r : R} {e : Event R}
    (mem : e ∈ es) (rev : ¬e.1 r) :
    ¬retained init es r ∧ (now init es r ↔ issued es r) := by
  have n : ¬retained init es r := fun t => rev (t.2 e mem)
  exact ⟨n,by rw [replay,or_iff_right n]⟩

theorem revocation_no_change_of_value :
    ∃ (init : Unit → Prop) (es : List (Event Unit)), init () ∧ now init es () ∧
        ¬ retained init es () := by
  let off := fun _ : Unit => False
  let on := fun _ : Unit => True
  exact ⟨on,[(off,off),(on,on)],trivial,Or.inl trivial,fun t =>
    t.2 (off,off) (by simp)⟩

theorem no_tail_oracle :
    ¬ ∃ classify : List (Nat × Event Unit) → Prop, ∀ n : Nat,
      classify [] ↔ now (fun _ => True) ((fetch (fun _ => ((fun _ => False),
        (fun _ => False)) : Nat → Event Unit) 0 n).map Prod.snd) () := by
  rintro ⟨_,h⟩
  have p := (h 1).mp ((h 0).mpr trivial)
  exact p.elim id fun z => z.1
end Chronicle
