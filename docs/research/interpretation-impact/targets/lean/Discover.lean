import Std

/- Given a finite catalogue, generate observational sufficiency questions.
   The target is a separate argument, never inferred from agreement of tools. -/
namespace Discover
variable {W F K Y T : Type}

def menus : List F → List (List F)
  | [] => [[]]
  | f :: fs =>
    let tail := menus fs
    tail ++ tail.map (f :: ·)

theorem every_selection (fs : List F) (select : F → Bool) :
    fs.filter select ∈ menus fs := by
  induction fs with
  | nil => simp [menus]
  | cons f fs ih =>
    cases h : select f
    · simp [menus,h,ih]
    · simp [menus,h,ih]

theorem only_declared {fs s : List F} (hs : s ∈ menus fs) :
    ∀ f ∈ s, f ∈ fs := by
  induction fs generalizing s with
  | nil => simp [menus] at hs; simp [hs]
  | cons a fs ih =>
    simp only [menus,List.mem_append,List.mem_map] at hs
    rcases hs with old | ⟨t,ht,rfl⟩
    · exact fun f hf => List.mem_cons.mpr (.inr (ih old f hf))
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | m
      · simp
      · exact List.mem_cons.mpr (.inr (ih ht f m))

def sameOn (ws : List W) (key : W → K) (target : W → Y) : Prop :=
  ∀ x ∈ ws, ∀ y ∈ ws, key x = key y → target x = target y

def bad (key : W → K) (target : W → Y) (p : W × W) : Prop :=
  key p.1 = key p.2 ∧ target p.1 ≠ target p.2

def Valid (ws : List W) (key : W → K) (target : W → Y) (p : W × W) : Prop :=
  p.1 ∈ ws ∧ p.2 ∈ ws ∧ bad key target p

def pairs [DecidableEq K] [DecidableEq Y] (ws : List W) (key : W → K) (target : W → Y) :=
  (ws.flatMap fun x => ws.map fun y => (x,y)).filter
    (fun p => decide (key p.1 = key p.2 ∧ target p.1 ≠ target p.2))

theorem pairs_spec [DecidableEq K] [DecidableEq Y] (ws : List W)
    (key : W → K) (target : W → Y) (p : W × W) :
    p ∈ pairs ws key target ↔ Valid ws key target p := by
  rcases p with ⟨x,y⟩
  simp [pairs,Valid,bad,and_assoc]

def best (cost : T → Nat) : List T → Option T
  | [] => none
  | x :: xs =>
    match best cost xs with
    | none => some x
    | some y => if cost x ≤ cost y then some x else some y

theorem best_none (cost : T → Nat) (xs : List T) :
    best cost xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [best]
  | cons x xs =>
    cases h : best cost xs with
    | none => simp [best,h]
    | some y => by_cases a : cost x ≤ cost y <;> simp [best,h,a]

theorem best_min (cost : T → Nat) (xs : List T) (z : T)
    (found : best cost xs = some z) :
    z ∈ xs ∧ ∀ t ∈ xs, cost z ≤ cost t := by
  induction xs generalizing z with
  | nil => simp [best] at found
  | cons x xs ih =>
    cases h : best cost xs with
    | none =>
      have e := (best_none cost xs).mp h
      subst xs
      simp [best] at found
      subst z
      simp
    | some y =>
      have m := ih y h
      by_cases a : cost x ≤ cost y
      · simp [best,h,a] at found
        subst z
        refine ⟨by simp, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | e
        · exact Nat.le_refl _
        · exact Nat.le_trans a (m.2 t e)
      · simp [best,h,a] at found
        subst z
        refine ⟨List.mem_cons.mpr (.inr m.1), ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | e
        · exact Nat.le_of_lt (Nat.lt_of_not_ge a)
        · exact m.2 t e

section
variable [DecidableEq K] [DecidableEq Y] (ws : List W)
    (key : W → K) (target : W → Y) (cost : W × W → Nat)

def search := best cost (pairs ws key target)

theorem search_none :
    search ws key target cost = none ↔ sameOn ws key target := by
  rw [search,best_none]
  constructor
  · intro h x hx y hy k
    apply Classical.byContradiction
    intro ne
    have m := (pairs_spec ws key target (x,y)).mpr ⟨hx,hy,k,ne⟩
    simp [h] at m
  · intro h
    cases e : pairs ws key target with
    | nil => rfl
    | cons p ps =>
      have m := (pairs_spec ws key target p).mp (by simp [e])
      exact (m.2.2.2 (h _ m.1 _ m.2.1 m.2.2.1)).elim

theorem search_min (p : W × W) (h : search ws key target cost = some p) :
    Valid ws key target p ∧ ∀ t, Valid ws key target t → cost p ≤ cost t := by
  have b := best_min cost (pairs ws key target) p h
  exact ⟨(pairs_spec ws key target p).mp b.1,
    fun t ht => b.2 t ((pairs_spec ws key target t).mpr ht)⟩

theorem decoder_iff (fallback : Y) :
    search ws key target cost = none ↔ ∃ decode : K → Y, ∀ w ∈ ws, decode (key w) = target w := by
  rw [search_none]
  constructor
  · intro h
    classical
    let has := fun k => ∃ w ∈ ws, key w = k
    refine ⟨fun k => if hw : has k then target (Classical.choose hw) else fallback, ?_⟩
    intro w hw
    have yes : has (key w) := ⟨w,hw,rfl⟩
    simp only [dite_eq_left yes]
    exact h _ (Classical.choose_spec yes).1 _ hw (Classical.choose_spec yes).2
  · rintro ⟨f,h⟩ x hx y hy e
    rw [← h x hx, ← h y hy,e]

theorem shared_blind_spot (p : W × W) (hit : search ws key target cost = some p)
    (model proofClaim test : K → Y) (agree : ∀ k, model k = proofClaim k ∧ proofClaim k = test k) :
    ∃ x ∈ ws, model (key x) ≠ target x ∧ proofClaim (key x) ≠ target x ∧
      test (key x) ≠ target x := by
  have v := (search_min ws key target cost p hit).1
  have miss : ∃ x ∈ ws, model (key x) ≠ target x := by
    by_cases h : model (key p.1) = target p.1
    · refine ⟨p.2,v.2.1,fun hy => v.2.2.2 ?_⟩
      rw [← h, ← hy,v.2.2.1]
    · exact ⟨p.1,v.1,h⟩
  obtain ⟨x,hx,n⟩ := miss
  obtain ⟨a,b⟩ := agree (key x)
  exact ⟨x,hx,n,fun e => n (a.trans e),fun e => n (a.trans (b.trans e))⟩

end
end Discover

namespace Discover
variable {W F V Y : Type} [DecidableEq V] [DecidableEq Y]
    (ws : List W) (readField : W → F → V) (fields : List F)
    (target : W → Y) (cost : W × W → Nat)

def observe (s : List F) (x : W) := s.map (readField x)

def generate :=
  (menus fields).map fun s => (s, search ws (observe readField s) target cost)

theorem generated (select : F → Bool) :
    let s := fields.filter select
    (s, search ws (observe readField s) target cost) ∈ generate ws readField fields target cost := by
  exact List.mem_map.mpr ⟨_,every_selection fields select,rfl⟩

theorem generated_correct (s : List F) (a : Option (W × W))
    (h : (s,a) ∈ generate ws readField fields target cost) :
    (∀ i ∈ s, i ∈ fields) ∧
    (a = none ↔ sameOn ws (observe readField s) target) ∧
    (∀ p, a = some p → Valid ws (observe readField s) target p ∧
       ∀ t, Valid ws (observe readField s) target t → cost p ≤ cost t) := by
  obtain ⟨t,ht,e⟩ := List.mem_map.mp h
  change (t, search ws (observe readField t) target cost) = (s,a) at e
  cases e
  exact ⟨only_declared ht,search_none ..,fun p hp => search_min ws (observe readField s) target cost p hp⟩

-- A closed search is transferable to the intended domain only with coverage.
theorem transfer {K : Type} [DecidableEq K] (key : W → K) (legal : W → Prop)
    (cover : ∀ x, legal x → ∃ w ∈ ws, key w = key x ∧ target w = target x)
    (pass : search ws key target cost = none) :
    ∀ x y, legal x → legal y → key x = key y → target x = target y := by
  intro x y hx hy e
  obtain ⟨u,hu,ku,tu⟩ := cover x hx
  obtain ⟨v,hv,kv,tv⟩ := cover y hy
  exact tu.symm.trans ((((search_none ws key target cost).mp pass) u hu v hv
    (ku.trans (e.trans kv.symm))).trans tv)

-- Without independent information the same internal report is compatible with
-- both a deterministic external target and one that splits the observed class.
theorem undecidable_from_report {K : Type} (key : W → K)
    (x y : W) (hx : x ∈ ws) (hy : y ∈ ws) (same : key x = key y) (diff : x ≠ y) :
    ∃ good badTarget : W → Bool, sameOn ws key good ∧ ¬ sameOn ws key badTarget := by
  classical
  refine ⟨fun _ => false, fun w => decide (w = x), fun _ _ _ _ _ => rfl, ?_⟩
  intro h
  have contra := h x hx y hy same
  simp [Ne.symm diff] at contra
end Discover

#print axioms Discover.every_selection
#print axioms Discover.only_declared
#print axioms Discover.pairs_spec
#print axioms Discover.best_none
#print axioms Discover.best_min
#print axioms Discover.search_none
#print axioms Discover.search_min
#print axioms Discover.decoder_iff
#print axioms Discover.shared_blind_spot
#print axioms Discover.generated
#print axioms Discover.generated_correct
#print axioms Discover.transfer
#print axioms Discover.undecidable_from_report
