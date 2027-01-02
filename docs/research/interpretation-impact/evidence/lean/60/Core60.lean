import Block60
namespace Core60
-- A conflict is represented by its primitive distinguishing coordinates.
-- A core can itself contain the empty signature (infeasibility).
variable {K : Type}
abbrev Sig (K : Type) := K → Prop
def sub (a b : Sig K) := ∀ k, a k → b k
def cover (source : Sig K → Prop) (xs : List (Sig K)) :=
  ∀ c, source c → ∃ d ∈ xs, sub d c
def essential (source : Sig K → Prop) (c : Sig K) :=
  source c ∧ ∀ d, source d → sub d c → sub c d
def enough (source : Sig K → Prop) (f : Sig K) :=
  ∀ c, source c → ∃ k, f k ∧ c k
theorem hitIff (source : Sig K → Prop) (xs : List (Sig K)) :
    cover source xs ↔
      ∀ f, enough (· ∈ xs) f → enough source f := by
  constructor
  · intro h f hit c hc
    obtain ⟨d,m,t⟩ := h c hc
    obtain ⟨k,i,g⟩ := hit d m
    exact ⟨k,i,t k g⟩
  · intro h c hc
    classical
    apply Classical.byContradiction
    intro bad
    have away : enough (· ∈ xs) (fun k => ¬ c k) := by
      intro d hd
      apply Classical.byContradiction
      intro no
      exact bad ⟨d,hd,fun k hk => Classical.byContradiction (fun n => no ⟨k,n,hk⟩)⟩
    obtain ⟨k,n,t⟩ := h _ away c hc
    exact n t
theorem unavoidable {source : Sig K → Prop} {xs : List (Sig K)} {c : Sig K}
    (inside : ∀ d ∈ xs, source d) (ok : cover source xs) (need : essential source c) :
    c ∈ xs := by
  obtain ⟨d,h,t⟩ := ok c need.1
  have back := need.2 d (inside d h) t
  have eq : d = c := funext fun k => propext ⟨t k,back k⟩
  exact eq ▸ h

theorem shortest {source : Sig K → Prop} {core : List (Sig K)}
    (nd : core.Nodup) (minimal : ∀ s ∈ core, essential source s)
    (ok : cover source core) :
    (∀ f, enough (· ∈ core) f ↔ enough source f) ∧
    ∀ x : List (Sig K), (∀ d ∈ x, source d) → cover source x →
      core ⊆ x ∧ core.length ≤ x.length := by
  constructor
  · exact fun f => ⟨(hitIff _ _).mp ok f,fun p c m => p c (minimal c m).1⟩
  · intro x inside cov
    have subx : core ⊆ x := fun {s} m => unavoidable inside cov (minimal s m)
    exact ⟨subx,List.Nodup.length_le_of_subset nd subx⟩
theorem unique {source : Sig K → Prop} {x y : List (Sig K)}
    (a : ∀ s ∈ x, essential source s) (b : ∀ s ∈ y, essential source s)
    (u : cover source x) (v : cover source y) : ∀ s, s ∈ x ↔ s ∈ y :=
  fun s => ⟨fun h => unavoidable (fun d m => (b d m).1) v (a s h),
             fun h => unavoidable (fun d m => (a d m).1) u (b s h)⟩

-- Effective extraction for a finite input; equal signatures are deduplicated beforehand.
def thin {T : Type} (le : T → T → Bool) (ts : List T) :=
  ts.filter (fun t => ts.all (fun s => !(le s t) || le t s))
theorem thinIff {T : Type} (le : T → T → Bool) (ts : List T) (t : T) :
    t ∈ thin le ts ↔ t ∈ ts ∧ ∀ s ∈ ts, le s t = true → le t s = true := by
  simp only [thin,List.mem_filter,List.all_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro q s m e
    simpa [e] using q s m
  · intro q s m
    cases off : le s t with
    | false => rfl
    | true => simp [q s m off]
theorem findBelow {T : Type} (le : T → T → Bool) (ts : List T)
    (reflex : ∀ x, le x x = true)
    (trans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (rank : T → Nat)
    (down : ∀ a b, le a b = true → le b a ≠ true → rank a < rank b) :
    ∀ t ∈ ts, ∃ d ∈ thin le ts, le d t = true := by
  intro t m
  let below := ts.filter (fun x => le x t)
  have ex : below ≠ [] := List.ne_nil_of_mem (show t ∈ below from List.mem_filter.mpr ⟨m,reflex t⟩)
  let d := below.minOn rank ex
  have mem : d ∈ below := List.minOn_mem
  obtain ⟨dm,edge⟩ := List.mem_filter.mp mem
  refine ⟨d,(thinIff _ _ _).mpr ⟨dm,?_⟩,edge⟩
  intro s sm sd
  have si : s ∈ below := List.mem_filter.mpr ⟨sm,trans _ _ _ sd edge⟩
  have small : rank d ≤ rank s := List.apply_minOn_le_of_mem si
  exact Classical.byContradiction (fun no => Nat.not_lt_of_ge small (down _ _ sd no))
end Core60

#print axioms Core60.hitIff
#print axioms Core60.unavoidable
#print axioms Core60.shortest
#print axioms Core60.unique
#print axioms Core60.thinIff
#print axioms Core60.findBelow
