import Grid49
namespace Lookup51
open Compact30 Limit49 Grid49
variable {H V : Type} [DecidableEq V]
variable (p : Nat → Stream → Bool) (g : Stream → H) (o : Nat → Stream → V)
  (t : Nat → V) (r : Nat → Nat)
def fits (n : Nat) (x : Stream) := p n x &&
  (List.range n).all fun i => decide (o i x = t i)
def visible (x : Stream) := actual (domain p) x ∧ ∀ i, o i x = t i
def image (a : H) := ∃ x, visible p o t x ∧ g x = a
def outer (n : Nat) := ((grid (r n)).filter (fits p o t n)).map g

theorem ok (n : Nat) (x : Stream) :
    fits p o t n x = true ↔ p n x = true ∧ ∀ i, i < n → o i x = t i := by
  simp [fits,List.all_eq_true]

theorem limit :
    actual (domain (fits p o t)) = visible p o t := by
  funext x
  apply propext
  constructor
  · intro h
    exact ⟨fun n => ((ok _ _ _ _ _).mp (h n)).1,
      fun i => ((ok _ _ _ _ _).mp (h (i+1))).2 i (by omega)⟩
  · rintro ⟨h,e⟩ n
    exact (ok _ _ _ _ _).mpr ⟨h n,fun i _ => e i⟩

theorem tighter (nest : nested (domain p)) : nested (domain (fits p o t)) := by
  intro i j le x u
  obtain ⟨px,e⟩ := (ok _ _ _ _ _).mp u
  exact (ok _ _ _ _ _).mpr ⟨nest i j le x px,
    fun k lt => e k (Nat.lt_of_lt_of_le lt le)⟩

theorem transport (wid : ∀ n, width p g o n (r n)) (n : Nat)
    (x y : Stream) (eq : matchTo (r n) x y) (hit : fits p o t n x = true) :
    fits p o t n y = true ∧ g x = g y := by
  obtain ⟨q,a,b⟩ := wid n x y eq
  obtain ⟨px,e⟩ := (ok _ _ _ _ _).mp hit
  exact ⟨(ok _ _ _ _ _).mpr ⟨q.symm.trans px,fun i h => (b _ h).symm.trans (e i h)⟩,a⟩

theorem stage (wid : ∀ n, width p g o n (r n)) (n : Nat) (a : H) :
    a ∈ outer p g o t r n ↔ ∃ x, domain (fits p o t) n x ∧ g x = a := by
  constructor
  · intro h
    obtain ⟨x,m,e⟩ := List.mem_map.mp h
    exact ⟨x,(List.mem_filter.mp m).2,e⟩
  · rintro ⟨x,f,rfl⟩
    obtain ⟨y,m,e⟩ := represent (r n) x
    obtain ⟨fy,eq⟩ := transport _ _ _ _ _ wid n _ _ e f
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨m,fy⟩,eq.symm⟩

theorem upper (wid : ∀ n, width p g o n (r n))
    (n : Nat) (a : H) (m : image p g o t a) : a ∈ outer p g o t r n := by
  obtain ⟨x,v,e⟩ := m
  rw [← limit] at v
  exact (stage _ _ _ _ _ wid n a).mpr ⟨x,v n,e⟩

theorem stabilizes (wid : ∀ n, width p g o n (r n)) (nest : nested (domain p)) :
    ∃ n, ∀ m, n ≤ m → ∀ a, a ∈ outer p g o t r m ↔ image p g o t a := by
  have cls : closed (domain (fits p o t)) := by
    intro i x no
    refine ⟨r i,?_⟩
    intro y e h
    exact no (transport p g o t r wid i y x (fun j l => (e j l).symm) h).1
  have f : fixed g := fun x => ⟨r 0,fun _ e => (wid _ _ _ e).2.1⟩
  obtain ⟨n,k⟩ := allImages _ _ (tighter _ _ _ nest) cls f
  refine ⟨n,?_⟩
  intro m le a
  rw [stage _ _ _ _ _ wid m a,k m le a,limit]
  exact Iff.rfl

theorem emptyIff (wid : ∀ n, width p g o n (r n)) (nest : nested (domain p)) :
    (¬∃ x, visible p o t x) ↔ ∃ n, outer p g o t r n = [] := by
  constructor
  · intro no
    obtain ⟨n,k⟩ := stabilizes p g o t r wid nest
    refine ⟨n,?_⟩
    cases e : outer p g o t r n with
    | nil => rfl
    | cons a xs =>
      obtain ⟨x,v,_⟩ := (k n (Nat.le_refl _) a).mp (by rw [e];exact List.mem_cons_self)
      exact (no ⟨x,v⟩).elim
  · rintro ⟨n,e⟩ ⟨x,f⟩
    have m := upper p g o t r wid n _ ⟨x,f,rfl⟩
    rw [e] at m
    cases m

variable (inner : Nat → List H)
def stop [DecidableEq H] (n : Nat) : Bool :=
  (outer p g o t r n).all fun a => decide (a ∈ inner n)

theorem tight [DecidableEq H] (wid : ∀ n, width p g o n (r n))
    (sound : ∀ n, ∀ a ∈ inner n, image p g o t a)
    (n : Nat) (pass : stop p g o t r inner n = true) :
    (∀ a, a ∈ outer p g o t r n ↔ image p g o t a) ∧
    ∀ a, a ∈ inner n ↔ image p g o t a := by
  have h : ∀ a ∈ outer p g o t r n, a ∈ inner n :=
    fun a x => of_decide_eq_true (List.all_eq_true.mp pass a x)
  exact ⟨fun a => ⟨fun v => sound n _ (h _ v),upper _ _ _ _ _ wid n a⟩,
    fun a => ⟨sound n a,fun v => h a (upper _ _ _ _ _ wid n a v)⟩⟩

omit [DecidableEq V] in
theorem uniformWitnesses (xs : List H) (okList : ∀ a ∈ xs, image p g o t a)
    (progress : ∀ a, image p g o t a → ∃ k, a ∈ inner k)
    (grow : ∀ i j, i ≤ j → ∀ a ∈ inner i, a ∈ inner j) :
    ∃ k, ∀ m, k ≤ m → ∀ a ∈ xs, a ∈ inner m := by
  induction xs with
  | nil => exact ⟨0,fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons a xs ih =>
    obtain ⟨i,u⟩ := progress a (okList a List.mem_cons_self)
    obtain ⟨j,v⟩ := ih (fun z hz => okList z (List.mem_cons_of_mem _ hz))
    refine ⟨max i j,?_⟩
    intro m le b hb
    rcases List.mem_cons.mp hb with rfl|e
    · exact grow i m (by omega) _ u
    · exact v m (by omega) b e

/-- Under the declared assumptions, eventual inner coverage is both
necessary and sufficient, even when the answer family has many members. -/
theorem stopIff [DecidableEq H] (wid : ∀ n, width p g o n (r n)) (nest : nested (domain p))
    (grow : ∀ i j, i ≤ j → ∀ a ∈ inner i, a ∈ inner j) :
    (∃ n, stop p g o t r inner n = true) ↔
      ∀ a, image p g o t a → ∃ k, a ∈ inner k := by
  constructor
  · rintro ⟨n,pass⟩ a v
    exact ⟨n,of_decide_eq_true (List.all_eq_true.mp pass a (upper _ _ _ _ _ wid n a v))⟩
  · intro h
    obtain ⟨n,e⟩ := stabilizes p g o t r wid nest
    obtain ⟨k,w⟩ := uniformWitnesses p g o t inner (outer p g o t r n)
      (fun a z => (e n (Nat.le_refl _) a).mp z) h grow
    let m := max n k
    have u : n ≤ m := Nat.le_max_left _ _
    have v : k ≤ m := Nat.le_max_right _ _
    exact ⟨m,List.all_eq_true.mpr (fun a ma => decide_eq_true
      (w m v a ((e n (Nat.le_refl _) a).mpr ((e m u a).mp ma))))⟩
end Lookup51

#print axioms Lookup51.ok
#print axioms Lookup51.limit
#print axioms Lookup51.tighter
#print axioms Lookup51.transport
#print axioms Lookup51.stage
#print axioms Lookup51.upper
#print axioms Lookup51.stabilizes
#print axioms Lookup51.emptyIff
#print axioms Lookup51.tight
#print axioms Lookup51.uniformWitnesses
#print axioms Lookup51.stopIff
