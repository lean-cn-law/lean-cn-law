import Grouping60
namespace Isolation60
open Grouping60
variable {K : Type}
def mixed (v : K → Bool) := (∃ i, v i = false) ∧ (∃ i, v i = true)
-- For an arbitrary feasible v, the first reader requires all v-absent atoms
-- AND one further absent atom; the second accepts that same block alone as well.
def zeros (xs : List K) (v : K → Bool) := xs.filter (fun k => !(v k))
def strict (xs : List K) (v : K → Bool) : Group K :=
  xs :: (xs.filter v).map (fun i => i :: zeros xs v)
def weak (xs : List K) (v : K → Bool) : Group K := zeros xs v :: strict xs v
variable {xs : List K}
theorem zerosSpec (total : ∀ i, i ∈ xs) (v : K → Bool) (k : K) :
    k ∈ zeros xs v ↔ v k = false := by simp [zeros,total]
theorem admissible (total : ∀ i, i ∈ xs) (v : K → Bool) (m : mixed v) :
    covers xs (strict xs v) ∧ covers xs (weak xs v) := by
  obtain ⟨i,f⟩ := m.1
  have zh : zeros xs v ≠ [] := List.ne_nil_of_mem ((zerosSpec total v _).mpr f)
  have non : xs ≠ [] := List.ne_nil_of_mem (total i)
  have valid : covers xs (strict xs v) := by
    constructor
    · intro a h
      rcases List.mem_cons.mp h with e|e
      · exact e.symm ▸ non
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp e
        simp
    · exact fun k => ⟨fun h => ⟨xs,List.mem_cons_self,h⟩,fun _ => total k⟩
  refine ⟨valid,?_,fun k => ⟨fun h => ⟨xs,List.mem_cons_of_mem _ List.mem_cons_self,h⟩,fun _ => total k⟩⟩
  intro a h
  rcases List.mem_cons.mp h with e|e
  · exact e.symm ▸ zh
  · exact valid.1 a e

theorem atPoint (total : ∀ i, i ∈ xs) (v : K → Bool) (m : mixed v) :
    view (strict xs v) v = false ∧ view (weak xs v) v = true := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨b,h,g⟩ := (whenTrue _ _).mp e
    rcases List.mem_cons.mp h with eq|hit
    · obtain ⟨k,hk⟩ := m.2
      have n := g k (eq.symm ▸ total k)
      exact Bool.false_ne_true (n.symm.trans hk)
    · obtain ⟨i,u,rfl⟩ := List.mem_map.mp hit
      exact Bool.false_ne_true ((g i List.mem_cons_self).symm.trans (List.mem_filter.mp u).2)
  · exact (whenTrue _ _).mpr ⟨zeros xs v,List.mem_cons_self,fun k mk => (zerosSpec total v k).mp mk⟩

theorem onlyAt (total : ∀ i, i ∈ xs) (v w : K → Bool)
    (diff : view (strict xs v) w ≠ view (weak xs v) w) : w = v := by
  have new : ∀ k ∈ zeros xs v, w k = false := by
    have a : (zeros xs v).all (fun k => !(w k)) = true := by
      cases h : (zeros xs v).all (fun k => !(w k)) with
      | false => exact (diff (by simp [view,weak,h])).elim
      | true => rfl
    simpa [List.all_eq_true] using a
  have absent : view (strict xs v) w ≠ true := by
    intro h
    exact diff (by unfold weak view; simp [show (strict xs v).any (fun b => b.all fun k => !(w k)) = true from h])
  funext k
  cases h : v k with
  | false => exact new k ((zerosSpec total v k).mpr h)
  | true =>
    cases kw : w k with
    | true => rfl
    | false =>
      apply False.elim
      apply absent
      refine (whenTrue _ _).mpr ⟨k :: zeros xs v,List.mem_cons_of_mem _ ?_,?_⟩
      · exact List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨total k,h⟩,rfl⟩
      · intro j hj
        rcases List.mem_cons.mp hj with eq|mem
        · exact eq.symm ▸ kw
        · exact new j mem

theorem constant (a b : Group K) (ca : covers xs a) (cb : covers xs b)
    (v : K → Bool) (d : view a v ≠ view b v) : mixed v := by
  have one (g h : Group K) (cg : covers xs g) (ch : covers xs h)
      (u : view g v = true) (t : view h v = false) : mixed v := by
    obtain ⟨r,m,f⟩ := (whenTrue _ _).mp u
    obtain ⟨i,im⟩ := List.exists_mem_of_ne_nil r (cg.1 _ m)
    refine ⟨⟨i,f _ im⟩,?_⟩
    obtain ⟨z,k,_⟩ := (ch.2 i).mp ((cg.2 i).mpr ⟨r,m,im⟩)
    apply Classical.byContradiction
    intro none
    apply Bool.false_ne_true
    rw [← t]
    exact (whenTrue _ _).mpr ⟨z,k,fun j _ => Bool.eq_false_iff.mpr fun p => none ⟨j,p⟩⟩
  cases p : view a v <;> cases q : view b v
  · exact (d (p.trans q.symm)).elim
  · exact one b a cb ca q p
  · exact one a b ca cb p q
  · exact (d (p.trans q.symm)).elim

def determines (xs : List K) (feasible seen : (K → Bool) → Prop) :=
  ∀ a b, covers xs a → covers xs b →
    (∀ v, seen v → view a v = view b v) → ∀ v, feasible v → view a v = view b v

-- For the rich overlapping class every mixed feasible row is necessary, endpoints are free.
theorem exactTests (total : ∀ i, i ∈ xs) (feasible seen : (K → Bool) → Prop) :
    determines xs feasible seen ↔ ∀ v, feasible v → mixed v → seen v := by
  constructor
  · intro h v f m
    apply Classical.byContradiction
    intro skipped
    obtain ⟨ca,cb⟩ := admissible total v m
    have eq := h _ _ ca cb (fun w hw => Classical.byContradiction
      (fun bad => skipped ((onlyAt total v w bad) ▸ hw))) v f
    obtain ⟨p,q⟩ := atPoint total v m
    exact Bool.false_ne_true (p.symm.trans (eq.trans q))
  · intro all a b ca cb e v f
    exact Classical.byContradiction fun d => d (e v (all v f (constant _ _ ca cb v d)))
end Isolation60

#print axioms Isolation60.zerosSpec
#print axioms Isolation60.admissible
#print axioms Isolation60.atPoint
#print axioms Isolation60.onlyAt
#print axioms Isolation60.constant
#print axioms Isolation60.exactTests
