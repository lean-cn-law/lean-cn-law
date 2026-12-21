import Master

/- The shortest certificate for one completed input may depend on the
   answers. Here a batch must be chosen BEFORE seeing those answers. -/
namespace S3Batch
open S3Ask S3Port RuleGauge.Contest

def batch (p : Port) (q : List Nat) := ∀ v, fixes p v q
def sensitive (p : Port) (i : Nat) :=
  p.k ≤ p.ids.length ∧ (∃ x, x ∈ candidates p) ∧
  i ∈ p.ids ∧ (1 < p.k ∨ p.nominated i = true)

theorem choose_pair (p : Port) (i : Nat) (d : p.ids.Nodup) (pos : 0 < p.k)
    (s : sensitive p i) :
    ∃ ys : List Nat, ys ⊆ p.ids ∧ i ∈ ys ∧ ys.Nodup ∧ ys.length = p.k ∧
      ∃ x ∈ candidates p, x ∈ ys := by
  obtain ⟨len,⟨y,hy⟩,mem,either⟩ := s
  by_cases hit : p.nominated i = true
  · obtain ⟨ys,sub,there,nd,sz⟩ := choose_with d mem pos len
    exact ⟨ys,sub,there,nd,sz,i,List.mem_filter.mpr ⟨mem,hit⟩,there⟩
  · have gt := either.resolve_right hit
    have ne : y ≠ i := fun same => hit (same ▸ (List.mem_filter.mp hy).2)
    have yy := (List.mem_erase_of_ne ne).mpr (List.mem_filter.mp hy).1
    have enough : p.k - 1 ≤ (p.ids.erase i).length := by
      rw [List.length_erase_of_mem mem]; omega
    obtain ⟨zs,sub,there,nd,sz⟩ :=
      choose_with (List.Nodup.erase i d) yy (by omega : 0 < p.k-1) enough
    refine ⟨i :: zs,?_,by simp,
      List.nodup_cons.mpr ⟨fun h => d.not_mem_erase (sub h),nd⟩,
      by simp only [List.length_cons]; omega,y,hy,List.mem_cons_of_mem _ there⟩
    intro x h
    rcases List.mem_cons.mp h with e|tail
    · exact e.symm ▸ mem
    · exact List.erase_subset (sub tail)

def sees (ys : List Nat) : Status := fun i => decide (i ∈ ys)

theorem pivotal (p : Port) (i : Nat) (d : p.ids.Nodup) (pos : 0 < p.k)
    (s : sensitive p i) :
    ∃ v u, can p v ∧ ¬can p u ∧ ∀ j, j ≠ i → u j = v j := by
  obtain ⟨ys,sub,mem,nd,sz,x,nom,hx⟩ := choose_pair p i d pos s
  refine ⟨sees ys,sees (ys.erase i),⟨?_,x,nom,by simp [sees,hx]⟩,?_,?_⟩
  · rw [← sz]
    apply length_bound nd
    exact fun j h => List.mem_filter.mpr ⟨sub h,by simp [sees,h]⟩
  · intro yes
    have lim : (alive p (sees (ys.erase i))).length ≤ (ys.erase i).length := by
      apply length_bound (cut d _)
      intro j h
      exact of_decide_eq_true (List.mem_filter.mp h).2
    rw [List.length_erase_of_mem mem,sz] at lim
    have := yes.1
    omega
  · intro j ne
    simp [sees,List.mem_erase_of_ne ne]

theorem one (p : Port) (v : Status) (h : p.k = 1) :
    can p v ↔ ∃ x ∈ candidates p, v x = true := by
  refine ⟨fun t => t.2,?_⟩
  rintro ⟨i,hi,ok⟩
  refine ⟨?_,i,hi,ok⟩
  rw [h]
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨(List.mem_filter.mp hi).1,ok⟩)

theorem necessary (p : Port) (q : List Nat) (d : p.ids.Nodup) (pos : 0 < p.k)
    (ok : batch p q) : ∀ i, sensitive p i → i ∈ q := by
  intro i s
  obtain ⟨v,u,yes,no,matchOther⟩ := pivotal p i d pos s
  exact Classical.byContradiction fun miss =>
    no ((ok v u (fun j hj => matchOther j (fun e => miss (e ▸ hj)))).mpr yes)

theorem sufficient (p : Port) (q : List Nat) (pos : 0 < p.k)
    (all : ∀ i, sensitive p i → i ∈ q) : batch p q := by
  intro v u h
  have move : ∀ a b, agree b a q → can p a → can p b := by
    intro a b same yes
    have cnt := Nat.le_trans yes.1 (List.length_filter_le _ _)
    obtain ⟨x,nom,hx⟩ := yes.2
    by_cases small : p.k = 1
    · have nom' := List.mem_filter.mp nom
      have inside := all x ⟨cnt,⟨x,nom⟩,nom'.1,.inr nom'.2⟩
      exact (one p b small).mpr ⟨x,nom,(same x inside).symm.trans hx⟩
    · have eq : ∀ i ∈ p.ids, a i = b i :=
        fun i hi => same i (all i ⟨cnt,⟨x,nom⟩,hi,.inl (by omega)⟩)
      exact (local_congr p a b eq).mp yes
  exact ⟨move u v h,move v u (fun i hi => (h i hi).symm)⟩

theorem batch_exact (p : Port) (q : List Nat) (d : p.ids.Nodup) (pos : 0 < p.k) :
    batch p q ↔ ∀ i, sensitive p i → i ∈ q :=
  ⟨necessary p q d pos,sufficient p q pos⟩

def plan (p : Port) :=
  if p.ids.length < p.k ∨ candidates p = [] then []
  else if p.k = 1 then candidates p else p.ids

theorem listed (p : Port) (pos : 0 < p.k) (i : Nat) :
    i ∈ plan p ↔ sensitive p i := by
  have nonempty : (∃ x, x ∈ candidates p) ↔ candidates p ≠ [] := by
    cases candidates p <;> simp
  unfold plan sensitive
  rw [nonempty]
  split
  next miss =>
    rcases miss with low|empty
    · simp [Nat.not_le.mpr low]
    · simp [empty]
  next ok =>
    have enough : p.k ≤ p.ids.length := Nat.le_of_not_gt (fun e => ok (.inl e))
    have valid : candidates p ≠ [] := fun e => ok (.inr e)
    split
    next eq =>
      simp only [enough,true_and]
      simp [candidates,eq]
      exact fun h k => ⟨i,h,k⟩
    next notEq => simp [enough,valid,show 1 < p.k by omega]

theorem least_batch (p : Port) (d : p.ids.Nodup) (pos : 0 < p.k) :
    batch p (plan p) ∧ ∀ q, batch p q → plan p ⊆ q ∧ (plan p).length ≤ q.length := by
  have nd : (plan p).Nodup := by
    unfold plan
    split
    · simp
    · split
      · exact cut d _
      · exact d
  refine ⟨sufficient p _ pos (fun i hi => (listed p pos i).mpr hi),?_⟩
  intro q h
  have sub : plan p ⊆ q := fun i hi => necessary p q d pos h i ((listed p pos i).mp hi)
  exact ⟨sub,length_bound nd sub⟩

def uniform (p : Port) (v : Status) (c q : List Nat) :=
  ∀ a b, agree v a c → agree v b c → agree a b q → (can p a ↔ can p b)

theorem residual_batch (p : Port) (v : Status) (c q : List Nat) (pending : ¬settledYes p v c) :
    uniform p v c q ↔ batch (residual p v c) q := by
  constructor
  · intro h a b ab
    let mask : Status → Status := fun u i => if i ∈ c then v i else u i
    have seen : ∀ u, agree v (mask u) c := fun u i hi => by simp [mask,hi]
    have eq : ∀ u, can (residual p v c) u ↔ can p (mask u) := by
      intro u
      rw [reduce p v (mask u) c (seen u) pending]
      apply local_congr
      intro i hi
      have miss : i ∉ c := of_decide_eq_true (List.mem_filter.mp hi).2
      simp [mask,miss]
    rw [eq,eq]
    exact h _ _ (seen b) (seen a) (fun i hi => by simp [mask,ab i hi])
  · intro test a b sa sb ab
    rw [reduce p v a c sa pending,reduce p v b c sb pending]
    exact (test a b ab).symm

def extraPlan (p : Port) (v : Status) (c : List Nat) :=
  if decide (p.k ≤ credit p v c) && ticket p v c then [] else plan (residual p v c)

theorem remaining_batch (p : Port) (v : Status) (c : List Nat) (d : p.ids.Nodup) :
    uniform p v c (extraPlan p v c) ∧
    ∀ q, uniform p v c q → extraPlan p v c ⊆ q ∧ (extraPlan p v c).length ≤ q.length := by
  unfold extraPlan
  split
  next yes =>
    have done : settledYes p v c := by simpa [settledYes] using yes
    exact ⟨fun a b sa sb _ => iff_of_true (settled _ _ _ _ sa done) (settled _ _ _ _ sb done),
      fun _ _ => ⟨List.nil_subset _,Nat.zero_le _⟩⟩
  next no =>
    have pend : ¬settledYes p v c := by simpa [settledYes] using no
    have best := least_batch (residual p v c) (cut d _) (by
      change 0 < max 1 (p.k - credit p v c); omega)
    exact ⟨(residual_batch p v c _ pend).mpr best.1,
      fun q ok => best.2 q ((residual_batch p v c q pend).mp ok)⟩

end S3Batch
