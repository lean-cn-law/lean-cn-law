import Cover58
namespace Optimal58
open Windows58 Segment58 Cover58
variable {U : Type} {t : List U} {d : List (List U)} {s : Reading U} {i : Nat}

theorem lowerStart (p : Seg d i t s) {a : Window U} (h : s a) : i ≤ a.1 := by
  induction p with
  | empty => contradiction
  | word j w _ _ _ _ _ ih =>
    rcases h with rfl | m
    · exact Nat.le_refl j
    · have h := ih m
      omega

def through (a : Window U) (x : Nat) := a.1 ≤ x ∧ x < a.1+a.2.length

theorem single (p : Seg d i t s) (a b : Window U) (x : Nat)
    (ha : s a) (hb : s b) (la : through a x) (lb : through b x) : a = b := by
  induction p with
  | empty => contradiction
  | word j w _ _ _ _ sub ih =>
    rcases ha with rfl|a' <;> rcases hb with rfl|b'
    · rfl
    · have m := lowerStart sub b'
      exact False.elim (Nat.not_lt_of_le (Nat.le_trans m lb.1) la.2)
    · have m := lowerStart sub a'
      exact False.elim (Nat.not_lt_of_le (Nat.le_trans m la.1) lb.2)
    · exact ih a' b'

theorem laneCount (n : Nat) : (lanes n).length = (mid n+1)*(n-mid n) := by
  unfold lanes
  generalize he : List.range (mid n+1) = l
  have count : (l.flatMap (fun a =>
      (List.range (n-mid n)).map fun j => (a,mid n+1+j))).length = l.length*(n-mid n) := by
    clear he
    induction l with
    | nil => simp
    | cons h t ih => rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_range,
        List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [count,← he,List.length_range]

theorem formula (n : Nat) : (mid n+1)*(n-mid n) = ((n+1)*(n+1))/4 := by
  by_cases z : n = 0
  · subst n
    rfl
  · let k := mid n
    have eq : n = k+k+1 ∨ n = k+k+2 := by unfold k mid; omega
    change (k+1)*(n-k) = _
    rcases eq with e|e
    · rw [show n-k = k+1 by omega, e]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
    · rw [show n-k = k+2 by omega, e]
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_two,Nat.two_mul]
      omega

theorem laneNodup (n : Nat) : (lanes n).Nodup := by
  have build (ys : List Nat) (hy : ys.Nodup) :
      (ys.flatMap (fun a => (List.range (n-mid n)).map fun j => (a,mid n+1+j))).Nodup := by
    induction ys with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      have ⟨nm,nd⟩ := List.nodup_cons.mp hy
      rw [List.flatMap_cons,List.Nodup,List.pairwise_append]
      refine ⟨?_,ih nd,?_⟩
      · rw [List.pairwise_map]
        exact List.Pairwise.imp_of_mem (by
          intro i j _ _ ne eq
          exact ne (Nat.add_left_cancel (Prod.mk.inj eq).2)) List.nodup_range
      · intro x hx y hy eq
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hy
        obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
        exact nm ((Prod.mk.inj eq).1.symm ▸ hb)
  exact build _ List.nodup_range

theorem distinct {a b : Cut} (p : Seg d 0 t s)
    (ma : a ∈ lanes t.length) (mb : b ∈ lanes t.length)
    (ha : s (chip t a.1 a.2)) (hb : s (chip t b.1 b.2)) : a = b := by
  rcases a with ⟨l,r⟩
  rcases b with ⟨v,w⟩
  obtain ⟨hl,hr,br⟩ := laneIff.mp ma
  obtain ⟨hv,hw,bw⟩ := laneIff.mp mb
  have ca : through (chip t l r) (mid t.length) := by
    rw [through,chipLength t br]
    change l ≤ _ ∧ _ < l + _
    omega
  have cb : through (chip t v w) (mid t.length) := by
    rw [through,chipLength t bw]
    change v ≤ _ ∧ _ < v + _
    omega
  have e := single p _ _ _ ha hb ca cb
  have eq : l = v := congrArg Prod.fst e
  have z : (chip t l r).2.length = (chip t v w).2.length := congrArg (fun a => a.2.length) e
  rw [chipLength t br,chipLength t bw] at z
  exact Prod.ext eq (show r = w by omega)

theorem lower {ss : List (Reading U)} (valid : Genuine t d ss) (h : Covers t ss) :
    (lanes t.length).length ≤ ss.length := by
  classical
  let has := fun (q : Reading U) (z : Cut) => z ∈ lanes t.length ∧ q (chip t z.1 z.2)
  let choose := fun (q : Reading U) => if y : ∃ z, has q z then Classical.choose y else (0,0)
  have incl : lanes t.length ⊆ ss.map choose := by
    rintro ⟨a,b⟩ m
    obtain ⟨x,y,z⟩ := laneIff.mp m
    obtain ⟨q,mq,hq⟩ := h _ (chipMem (x:=a) t (Nat.lt_of_le_of_lt x y) z)
    have yes : ∃ j, has q j := ⟨(a,b),m,hq⟩
    refine List.mem_map.mpr ⟨q,mq,?_⟩
    simp only [choose,dite_eq_left yes]
    exact distinct (valid _ mq) (Classical.choose_spec yes).1 m (Classical.choose_spec yes).2 hq
  simpa using (laneNodup t.length).length_le_of_subset incl

-- Exact on position-tagged token occurrences. A token must cover a whole
-- nonempty interval. Overlapping windows are allowed across different readings.
theorem optimum (t : List U) :
    Genuine t (alphabet t) (catalog t) ∧ Covers t (catalog t) ∧
    (catalog t).length = ((t.length+1)*(t.length+1))/4 ∧
    ∀ d ss, Genuine t d ss → Covers t ss → (catalog t).length ≤ ss.length := by
  refine ⟨genuine t,covers t,?_,?_⟩
  · simp only [catalog,List.length_map,laneCount,formula]
  · intro l ss h g
    simpa [catalog] using lower h g
end Optimal58
#print axioms Optimal58.lowerStart
#print axioms Optimal58.single
#print axioms Optimal58.laneCount
#print axioms Optimal58.formula
#print axioms Optimal58.laneNodup
#print axioms Optimal58.distinct
#print axioms Optimal58.lower
#print axioms Optimal58.optimum
