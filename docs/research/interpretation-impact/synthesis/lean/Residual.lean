import Minimum

/- Count only new supplier checks. A previously verified ID is free exactly
   when external evidence authorises using its old status at this instant. -/
namespace S3Ask
open RuleGauge.Contest S2Route

theorem distinct_loop (xs known : List Nat) (d : known.Nodup) :
    (List.eraseDupsBy.loop (fun a b : Nat => a == b) xs known).Nodup := by
  induction xs generalizing known with
  | nil =>
    rw [List.eraseDupsBy.loop.eq_1,List.Nodup,List.pairwise_reverse]
    exact d.imp (fun h => Ne.symm h)
  | cons x xs ih =>
    rw [List.eraseDupsBy.loop.eq_2]
    cases h : known.any (fun n => x == n)
    · apply ih
      apply List.nodup_cons.mpr
      exact ⟨fun hit => by
        have impossible := List.any_eq_false.mp h x hit
        exact impossible (by simp),d⟩
    · exact ih known d

theorem roster_unique (a : Alternatives) : (fromAlt a).ids.Nodup := by
  apply cut
  exact distinct_loop a.qualified [] (by simp)

def knownList (p : Port) (c : List Nat) := p.ids.filter fun i => decide (i ∈ c)
def rest (p : Port) (c : List Nat) := p.ids.filter fun i => decide (i ∉ c)
def credit (p : Port) (v : Status) (c : List Nat) := ((knownList p c).filter v).length
def ticket (p : Port) (v : Status) (c : List Nat) :=
  (knownList p c).any (fun x => p.nominated x && v x)
def settledYes (p : Port) (v : Status) (c : List Nat) :=
  p.k ≤ credit p v c ∧ ticket p v c = true
def residual (p : Port) (v : Status) (c : List Nat) : Port :=
  ⟨rest p c, max 1 (p.k - credit p v c), fun x => ticket p v c || p.nominated x⟩

theorem partition_count (ids c : List Nat) (v u : Status) (h : agree v u c) :
    (ids.filter u).length =
       ((ids.filter (fun i => decide (i ∈ c))).filter v).length +
       ((ids.filter (fun i => decide (i ∉ c))).filter u).length := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    simp at ih
    by_cases inC : i ∈ c
    · have eq := h i inC
      cases w : v i <;> simp [inC,eq,w] <;> omega
    · cases w : u i <;> simp [inC,w] <;> omega

theorem split_ticket (p : Port) (v u : Status) (c : List Nat) (h : agree v u c) :
    (∃ i ∈ candidates p, u i = true) ↔
      ticket p v c = true ∨ (∃ i ∈ rest p c, p.nominated i = true ∧ u i = true) := by
  simp only [candidates,rest,ticket,knownList,List.any_eq_true,List.mem_filter,
    decide_eq_true_eq,Bool.and_eq_true]
  constructor
  · rintro ⟨i,⟨hi,nom⟩,ok⟩
    by_cases a : i ∈ c
    · exact .inl ⟨i,⟨hi,a⟩,nom,(h i a).symm.trans ok⟩
    · exact .inr ⟨i,⟨hi,a⟩,nom,ok⟩
  · rintro (⟨i,⟨hi,a⟩,nom,ok⟩|⟨i,⟨hi,_⟩,nom,ok⟩)
    · exact ⟨i,⟨hi,nom⟩,(h i a).trans ok⟩
    · exact ⟨i,⟨hi,nom⟩,ok⟩

theorem settled (p : Port) (v u : Status) (c : List Nat) (h : agree v u c)
    (yes : settledYes p v c) : can p u := by
  refine ⟨?_,(split_ticket p v u c h).mpr (.inl yes.2)⟩
  rw [alive,partition_count p.ids c v u h]
  exact Nat.le_add_right_of_le yes.1

theorem reduce (p : Port) (v u : Status) (c : List Nat) (h : agree v u c)
    (openQ : ¬settledYes p v c) :
    can p u ↔ can (residual p v c) u := by
  have count : (alive p u).length = credit p v c + ((rest p c).filter u).length :=
    partition_count p.ids c v u h
  have tag : (∃ x ∈ candidates (residual p v c), u x = true) ↔
      ∃ x ∈ rest p c, (ticket p v c = true ∨ p.nominated x = true) ∧ u x = true := by
    simp [candidates,residual,and_assoc]
  unfold can
  rw [count, split_ticket p v u c h,tag]
  change _ ↔ max 1 (p.k - credit p v c) ≤ ((rest p c).filter u).length ∧ _
  constructor
  · rintro ⟨cnt,t|⟨x,hx,nom,ok⟩⟩
    · have gap : ¬ p.k ≤ credit p v c := fun le => openQ ⟨le,t⟩
      have nz : 0 < ((rest p c).filter u).length := by omega
      obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp nz
      obtain ⟨hx,live⟩ := List.mem_filter.mp hx
      exact ⟨by omega,x,hx,.inl t,live⟩
    · have nz : 0 < ((rest p c).filter u).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,ok⟩ : x ∈ (rest p c).filter u)
      exact ⟨by omega,x,hx,.inr nom,ok⟩
  · rintro ⟨cnt,x,hx,t|nom,ok⟩
    · exact ⟨by omega,.inl t⟩
    · exact ⟨by omega,.inr ⟨x,hx,nom,ok⟩⟩

theorem local_congr (p : Port) (u v : Status) (eq : ∀ i ∈ p.ids, u i = v i) :
    can p u ↔ can p v := by
  unfold can alive
  rw [List.filter_congr eq]
  apply and_congr_right
  intro _
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  rw [eq i (List.mem_filter.mp hi).1]

theorem reduce_checks (p : Port) (v : Status) (c q : List Nat)
    (openQ : ¬settledYes p v c) :
    fixes p v (c ++ q) ↔ fixes (residual p v c) v q := by
  have base := reduce p v v c (fun _ _ => rfl) openQ
  constructor
  · intro test u h
    let patched : Status := fun i => if i ∈ c then v i else u i
    have hc : agree v patched c := fun i hi => by simp [patched,hi]
    have both : agree v patched (c ++ q) := by
      intro i hi
      by_cases a : i ∈ c
      · exact hc i a
      · simp [patched,a,h i ((List.mem_append.mp hi).resolve_left a)]
    have eq : ∀ i ∈ (residual p v c).ids, u i = patched i := by
      intro i hit
      have miss : i ∉ c := of_decide_eq_true (List.mem_filter.mp hit).2
      simp [patched,miss]
    exact (local_congr _ u patched eq).trans
      ((reduce p v patched c hc openQ).symm.trans ((test _ both).trans base))
  · intro test u h
    have hc : agree v u c := fun i hi => h i (List.mem_append.mpr (.inl hi))
    have hq : agree v u q := fun i hi => h i (List.mem_append.mpr (.inr hi))
    exact (reduce p v u c hc openQ).trans ((test u hq).trans base.symm)

def goodBit (p : Port) (v : Status) := decide (p.k ≤ (alive p v).length) &&
  (candidates p).any v
def price (p : Port) (v : Status) :=
  if goodBit p v then p.k else noCost p v
def extra (p : Port) (v : Status) (c : List Nat) :=
  if decide (p.k ≤ credit p v c) && ticket p v c then 0 else price (residual p v c) v

theorem bit_iff (p : Port) (v : Status) : goodBit p v = true ↔ can p v := by
  simp [goodBit,can,List.any_eq_true]

theorem best (p : Port) (v : Status) (nd : p.ids.Nodup) (pos : 0 < p.k) :
    optimum p v (price p v) := by
  by_cases b : goodBit p v = true
  · simpa [price,b] using yes_cost p v nd pos ((bit_iff ..).mp b)
  · simpa [price,b] using no_cost p v nd (mt (bit_iff p v).mpr b)

theorem incremental_optimum (p : Port) (v : Status) (c : List Nat) (nd : p.ids.Nodup) :
    (∃ q, fixes p v (c ++ q) ∧ q.length = extra p v c) ∧
    ∀ q, fixes p v (c ++ q) → extra p v c ≤ q.length := by
  have eq : extra p v c = if decide (p.k ≤ credit p v c) && ticket p v c then 0
      else price (residual p v c) v := rfl
  rw [eq]
  split
  next h =>
    have ready : settledYes p v c := by simpa [settledYes] using h
    have test : fixes p v c := fun u a =>
      iff_of_true (settled p v u c a ready) (settled p v v c (fun _ _ => rfl) ready)
    exact ⟨⟨[],by simpa using test,rfl⟩,fun _ _ => Nat.zero_le _⟩
  next h =>
    have pending : ¬settledYes p v c := by simpa [settledYes] using h
    have ans := best (residual p v c) v (cut nd _) (by change 0 < max 1 (p.k - credit p v c); omega)
    obtain ⟨q,hq,len⟩ := ans.1
    exact ⟨⟨q,(reduce_checks p v c q pending).mpr hq,len⟩,
      fun x ok => ans.2 x ((reduce_checks p v c x pending).mp ok)⟩

end S3Ask
