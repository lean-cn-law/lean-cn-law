import DecisionTree

namespace S3Tree
open S3Ask S3Batch S3Port

theorem hard_lower (p : Port) (h : Hard p) (n : Nat) (t : solves all (can p) n) :
    p.ids.length ≤ n := by
  induction n generalizing p with
  | zero =>
    obtain ⟨yes,no⟩ := genuine p h
    have eq := t (fun _ => true) (fun _ => false) trivial trivial
    exact (no (eq ▸ yes)).elim
  | succ n ih =>
    by_cases many : 1 < p.ids.length
    · obtain ⟨i,sub⟩ := t
      by_cases inside : i ∈ p.ids
      · obtain ⟨b,openQ,hard⟩ := hard_step p h many i inside
        have reduced := pin_restrict p (fun _ => b) [i] openQ n (by
          refine restrictTree n _ _ _ _ id
            (fun _ => ⟨id,fun _ => rfl⟩) ?_ (fun _ _ _ _ e => e) (sub b)
          intro v hv
          exact ⟨trivial,hv i (by simp)⟩)
        have smaller := ih _ hard reduced
        change (rest p [i]).length ≤ n at smaller
        have cut := left_count p h.unique i inside
        omega
      · have independent : ∀ a, can p (pin [i] (fun _ => false) a) = can p a := by
          intro a
          apply propext
          apply local_congr
          intro j hj
          have ne : j ≠ i := fun e => inside (e ▸ hj)
          simp [pin,ne]
        have shorter : solves all (can p) n := by
          refine restrictTree n _ _ _ _ (pin [i] (fun _ => false))
            (visible [i] _) ?_ ?_ (sub false)
          · exact fun _ _ => ⟨trivial,by simp [pin]⟩
          · intro a b _ _ eq
            rwa [independent a,independent b] at eq
        exact Nat.le_succ_of_le (ih p h shorter)
    · omega

def onlyNominated (p : Port) : Port := ⟨candidates p,1,fun _ => true⟩

theorem lower_plan (p : Port) (nd : p.ids.Nodup) (pos : 0 < p.k)
    (n : Nat) (t : solves all (can p) n) : (plan p).length ≤ n := by
  unfold plan
  split
  · simp
  next ok =>
    have enough : p.k ≤ p.ids.length := Nat.le_of_not_gt (fun e => ok (.inl e))
    have valid : candidates p ≠ [] := fun e => ok (.inr e)
    have has : ∃ i, i ∈ candidates p := List.length_pos_iff_exists_mem.mp
      (List.length_pos_iff.mpr valid)
    obtain ⟨i,hi⟩ := has
    split
    next k =>
      have same : can p = can (onlyNominated p) := by
        funext u
        apply propext
        rw [one p u k,one (onlyNominated p) u rfl]
        have e : candidates (onlyNominated p) = candidates p := by
          exact keep_all _
        rw [e]
      have h : Hard (onlyNominated p) := ⟨cut nd _,Nat.zero_lt_one,
        List.length_pos_of_mem hi,⟨i,hi,rfl⟩,.inr (.inr (fun _ _ => rfl))⟩
      exact hard_lower (onlyNominated p) h n (same ▸ t)
    next notOne =>
      have w := List.mem_filter.mp hi
      exact hard_lower p ⟨nd,pos,enough,⟨i,w⟩,.inl (by omega)⟩ n t

theorem lower_extra (p : Port) (nd : p.ids.Nodup) (v : Status) (c : List Nat)
    (n : Nat) (t : solves (fun u => agree v u c) (can p) n) :
    (extraPlan p v c).length ≤ n := by
  unfold extraPlan
  split
  · simp
  next no =>
    have pend : ¬settledYes p v c := by simpa [settledYes] using no
    apply lower_plan _ (cut nd _) _ n (pin_restrict p v c pend n t)
    change 0 < max 1 (p.k - credit p v c)
    omega

-- Exact worst-case depth for the upstream complaint result. This says
-- nothing about average depth, errors, or multiple suppliers per query.
theorem adaptive_minimum (x : Input) (v : Status) (c : List Nat) (pos : 0 < x.roster.threshold) :
    solves (fun u => agree v u c) (run x) (advance x v c).length ∧
    ∀ n, solves (fun u => agree v u c) (run x) n → (advance x v c).length ≤ n := by
  refine ⟨upper _ _ _ (batch_minimum x v c pos).1,?_⟩
  intro n tree
  unfold advance
  split
  next yes =>
    obtain ⟨e,s,p,i⟩ := (isActive_iff x).mp yes
    refine lower_extra _ (roster_unique _) v c n ?_
    refine restrictTree n _ _ _ _ id (fun _ => ⟨id,fun _ => rfl⟩)
      (fun _ h => h) ?_ tree
    intro a b _ _ eq
    exact propext ((complaint _ _ _ _ _ _ pos e s p i a b).mp eq)
  · simp

end S3Tree
