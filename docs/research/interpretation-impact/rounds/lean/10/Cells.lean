import Init
namespace Cells
variable {Y : Type}

def same (cuts : List Nat) (x y : Nat) : Prop :=
  ∀ c ∈ cuts, c ≤ x ↔ c ≤ y
def respects (r : Nat → Prop) (cuts : List Nat) (f : Nat → Y) : Prop :=
  ∀ x y, r x → r y → same cuts x y → f x = f y
def represents (r : Nat → Prop) (cuts tests : List Nat) : Prop :=
  (∀ t ∈ tests, r t) ∧ ∀ x, r x → ∃ t ∈ tests, same cuts x t

-- No order or density assumption on the cut list or on the feasible set.
def anchor : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, x => if c ≤ x then max c (anchor cs x) else anchor cs x

theorem anchorSpec (cs : List Nat) (x : Nat) :
    anchor cs x ∈ 0 :: cs ∧ anchor cs x ≤ x ∧
    ∀ c ∈ cs, c ≤ x → c ≤ anchor cs x := by
  induction cs with
  | nil => simp [anchor]
  | cons c cs ih =>
    obtain ⟨hit,bound,highest⟩ := ih
    simp only [List.mem_cons] at hit
    unfold anchor
    split
    · refine ⟨?_,by omega,?_⟩
      · simp only [List.mem_cons]
        rcases hit with z|s
        · exact .inr (.inl (by omega))
        · by_cases le : c ≤ anchor cs x
          · exact .inr (.inr (by rw [Nat.max_eq_right le]; exact s))
          · exact .inr (.inl (by omega))
      · intro k hk ok
        rcases List.mem_cons.mp hk with rfl|e
        · omega
        · have := highest k e ok; omega
    · refine ⟨?_,bound,?_⟩
      · simp only [List.mem_cons]
        exact hit.imp_right Or.inr
      · intro k hk ok
        rcases List.mem_cons.mp hk with rfl|e
        · omega
        · exact highest k e ok

def nextSpec (r : Nat → Prop) (pick : Nat → Option Nat) : Prop :=
  (∀ c t, pick c = some t → r t ∧ c ≤ t) ∧
  ∀ c x, r x → c ≤ x → ∃ t, pick c = some t ∧ t ≤ x

def sample (cs : List Nat) (pick : Nat → Option Nat) :=
  (0 :: cs).filterMap pick

theorem count (cs : List Nat) (pick : Nat → Option Nat) :
    (sample cs pick).length ≤ cs.length + 1 := by
  exact List.length_filterMap_le pick (0::cs)

theorem cover (r : Nat → Prop) (cs : List Nat) (pick : Nat → Option Nat)
    (ok : nextSpec r pick) : represents r cs (sample cs pick) := by
  constructor
  · intro t h
    obtain ⟨c,_,e⟩ := List.mem_filterMap.mp h
    exact (ok.1 c t e).1
  · intro x rx
    obtain ⟨mem,le,big⟩ := anchorSpec cs x
    obtain ⟨t,eq,tx⟩ := ok.2 _ _ rx le
    have low := (ok.1 _ _ eq).2
    exact ⟨t,List.mem_filterMap.mpr ⟨_,mem,eq⟩,
      fun k hk => ⟨fun h => Nat.le_trans (big _ hk h) low,fun h => Nat.le_trans h tx⟩⟩

-- Executable selector over an unordered, finite list of feasible coordinates.
def firstAt (c : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if c ≤ x then some (min x ((firstAt c xs).getD x)) else firstAt c xs

theorem firstCorrect (xs : List Nat) : nextSpec (fun x => x ∈ xs) (fun c => firstAt c xs) := by
  induction xs with
  | nil => simp [nextSpec,firstAt]
  | cons x xs ih =>
    constructor
    · intro c t e
      simp only [firstAt] at e
      split at e
      · cases q : firstAt c xs with
        | none =>
          simp [q] at e
          exact ⟨by simp [← e],by omega⟩
        | some z =>
          have ⟨w,hz⟩ := ih.1 c z q
          simp [q] at e
          change t ∈ x :: xs ∧ c ≤ t
          refine ⟨?_,by omega⟩
          rcases Nat.le_total x z with l|l
          · rw [← e,Nat.min_eq_left l]; simp
          · rw [← e,Nat.min_eq_right l]; exact List.mem_cons_of_mem _ w
      · have ⟨w,b⟩ := ih.1 c t e
        exact ⟨List.mem_cons_of_mem _ w,b⟩
    · intro c t m h
      simp only [firstAt]
      rcases List.mem_cons.mp m with e|w
      · subst t
        rw [ite_eq_left h]
        exact ⟨_,rfl,Nat.min_le_left _ _⟩
      · obtain ⟨z,q,b⟩ := ih.2 c t w h
        change firstAt c xs = some z at q
        rw [q]
        split
        · exact ⟨_,rfl,Nat.le_trans (Nat.min_le_right _ _) b⟩
        · exact ⟨_,rfl,b⟩

theorem image (r : Nat → Prop) (cs ts : List Nat) (f : Nat → Y)
    (h : represents r cs ts) (stable : respects r cs f) (y : Y) :
    (∃ x, r x ∧ f x = y) ↔ ∃ x ∈ ts, f x = y := by
  constructor
  · rintro ⟨x,rx,e⟩
    obtain ⟨z,hz,k⟩ := h.2 x rx
    exact ⟨z,hz,(stable x z rx (h.1 _ hz) k).symm.trans e⟩
  · rintro ⟨z,hz,e⟩
    exact ⟨z,h.1 _ hz,e⟩

-- This equivalence preserves empty domains; a positive verdict still needs a witness.
theorem universal (r : Nat → Prop) (cs ts : List Nat) (h : represents r cs ts)
    (f : Nat → Y) (stable : respects r cs f) (p : Y → Prop) :
    (∀ x, r x → p (f x)) ↔ ∀ z ∈ ts, p (f z) := by
  refine ⟨fun a z hz => a z (h.1 _ hz),?_⟩
  intro b x rx
  obtain ⟨z,hz,k⟩ := h.2 x rx
  rw [stable x z rx (h.1 _ hz) k]
  exact b z hz

-- Characterization for all predicates constant on signatures.
theorem necessary (r : Nat → Prop) (cs ts : List Nat) (valid : ∀ t ∈ ts, r t) :
    represents r cs ts ↔ ∀ p : Nat → Prop, respects r cs p →
      (∀ z ∈ ts, p z) → ∀ x, r x → p x := by
  constructor
  · intro h p e
    exact (universal r cs ts h p e id).mpr
  · intro all
    refine ⟨valid,all (fun x => ∃ z ∈ ts, same cs x z) ?_ ?_⟩
    · intro x y _ _ eq
      apply propext
      constructor
      · rintro ⟨z,hz,k⟩
        exact ⟨z,hz,fun c hc => (eq c hc).symm.trans (k c hc)⟩
      · rintro ⟨z,hz,k⟩
        exact ⟨z,hz,fun c hc => (eq c hc).trans (k c hc)⟩
    · exact fun z hz => ⟨z,hz,fun _ _ => Iff.rfl⟩

theorem sharp (n : Nat) (ts : List Nat)
    (h : represents (fun x => x ≤ n) ((List.range n).map Nat.succ) ts) :
    (∀ x, x ≤ n → x ∈ ts) ∧ n+1 ≤ ts.length := by
  have all (x : Nat) (bound : x ≤ n) : x ∈ ts := by
    obtain ⟨t,ht,eq⟩ := h.2 x bound
    have bt := h.1 t ht
    change t ≤ n at bt
    have test (u : Nat) (hu : u < n) := eq (u+1)
      (List.mem_map.mpr ⟨u,List.mem_range.mpr hu,rfl⟩)
    have e : x = t := by
      rcases Nat.lt_trichotomy x t with lt|same|gt
      · have bad := (test x (by omega)).mpr lt
        omega
      · exact same
      · have bad := (test t (by omega)).mp gt
        omega
    exact e.symm ▸ ht
  refine ⟨all,?_⟩
  have size (m : Nat) (xs : List Nat) (ok : ∀ i, i < m → i ∈ xs) :
      m ≤ xs.length := by
    induction m generalizing xs with
    | zero => omega
    | succ k ih =>
      have mem := ok k (Nat.lt_succ_self _)
      have e := List.length_erase_of_mem mem
      have pos : 0 < xs.length := List.length_pos_of_mem mem
      have b : k ≤ (xs.erase k).length := by
        apply ih
        intro i low
        exact (List.mem_erase_of_ne (by omega : i ≠ k)).mpr (ok i (by omega))
      omega
  exact size (n+1) ts (fun i h => all i (by omega))

theorem noBlackBox (ts : List Nat) :
    ∃ f g : Nat → Bool, (∀ t ∈ ts, f t = g t) ∧ ∃ x, f x ≠ g x := by
  let spike := ts.sum+1
  have le (t : Nat) (h : t ∈ ts) : t ≤ ts.sum := by
    induction ts with
    | nil => contradiction
    | cons a xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp h with e|w
      · omega
      · have := ih w; omega
  refine ⟨fun _ => false, fun x => decide (x = spike),?_,spike,by simp⟩
  intro t ht
  have ne : t ≠ spike := by have := le t ht; unfold spike; omega
  simp [ne]
end Cells

#print axioms Cells.anchorSpec
#print axioms Cells.count
#print axioms Cells.cover
#print axioms Cells.firstCorrect
#print axioms Cells.image
#print axioms Cells.universal
#print axioms Cells.necessary
#print axioms Cells.sharp
#print axioms Cells.noBlackBox
