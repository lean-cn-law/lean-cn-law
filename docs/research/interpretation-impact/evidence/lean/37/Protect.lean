namespace Protect37
open Family36 Noise37
variable {T Q : Type}
def allOf (ts : List T) (x : T) := x ∈ ts
def deleted (ts : List T) (t x : T) := x ∈ ts ∧ x ≠ t

theorem single (ts : List T) (m : Q → T → Prop) (q : Q) (t : T) (ht : t ∈ ts) :
    answer m (allOf ts) q ≠ answer m (deleted ts t) q ↔ Private ts m q t := by
  constructor
  · intro diff
    have pos : Yes m (allOf ts) q := by
      apply Classical.byContradiction
      intro bad
      apply diff
      apply Bool.eq_iff_iff.mpr
      rw [reflects,reflects]
      exact ⟨fun p => False.elim (bad p),fun ⟨u,h,k⟩ => ⟨u,h.1,k⟩⟩
    have no : ¬ Yes m (deleted ts t) q := fun p =>
      diff (((reflects _ _ _).mpr pos).trans ((reflects _ _ _).mpr p).symm)
    have unique : ∀ u ∈ ts, m q u → u = t :=
      fun u hu e => Classical.byContradiction fun ne => no ⟨u,⟨hu,ne⟩,e⟩
    obtain ⟨v,hv,mv⟩ := pos
    exact ⟨unique v hv mv ▸ mv,unique⟩
  · rintro ⟨good,only⟩ e
    have yes := (reflects m (allOf ts) q).mpr ⟨t,ht,good⟩
    rw [e,reflects] at yes
    obtain ⟨u,hu,mu⟩ := yes
    exact hu.2 (only u hu.1 mu)

theorem privateBit (ts : List T) (m : Q → T → Prop) (q : Q) (t : T)
    (pr : Private ts m q t) (s : T → Prop) (w : World ts s) :
    answer m s q = true ↔ s t := by
  rw [reflects]
  exact ⟨fun ⟨u,h,mu⟩ => pr.2 u (w _ h) mu ▸ h,fun h => ⟨t,h,pr.1⟩⟩

theorem governs (ts : List T) (m : Q → T → Prop) (t : T) (ht : t ∈ ts)
    (s u : T → Prop) (a : World ts s) (b : World ts u)
    (diff : ¬(s t ↔ u t)) (qs : List Q) :
    dist (answer m) (allOf ts) (deleted ts t) qs ≤ dist (answer m) s u qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    rw [dist,dist]
    apply Nat.add_le_add _ ih
    by_cases h : answer m (allOf ts) q = answer m (deleted ts t) q
    · simp [loss,h]
    · have p := (single ts m q t ht).mp h
      have ne : answer m s q ≠ answer m u q := by
        intro e
        apply diff
        rw [←privateBit ts m q t p s a,←privateBit ts m q t p u b,e]
      simp [loss,h,ne]

theorem exactFamily (ts : List T) (m : Q → T → Prop) (qs : List Q) (b e : Nat) :
    Safe (World ts) id (answer m) qs b e ↔
    ∀ t ∈ ts, 2*b+e < dist (answer m) (allOf ts) (deleted ts t) qs := by
  rw [exactDistance]
  constructor
  · intro h t ht
    apply h _ _ (fun _ x => x) (fun _ x => x.1)
    intro eq
    have a : allOf ts t := ht
    change allOf ts = deleted ts t at eq
    rw [eq] at a
    exact a.2 rfl
  · intro h s u l r ne
    have disagreement : ∃ t ∈ ts, ¬(s t ↔ u t) := by
      apply Classical.byContradiction
      intro no
      apply ne
      apply funext
      intro t
      apply propext
      by_cases mem : t ∈ ts
      · exact Classical.byContradiction fun bad => no ⟨t,mem,bad⟩
      · exact ⟨fun a => False.elim (mem (l _ a)),fun a => False.elim (mem (r _ a))⟩
    obtain ⟨t,ht,k⟩ := disagreement
    exact Nat.lt_of_lt_of_le (h t ht) (governs ts m t ht s u l r k qs)

noncomputable def count (ts : List T) (m : Q → T → Prop) (t : T) (qs : List Q) :=
  dist (answer m) (allOf ts) (deleted ts t) qs

theorem reserve (ts : List T) (m : Q → T → Prop) (t : T) (ht : t ∈ ts)
    (qs : List Q) :
    ∃ tail : List Q, (count ts m t qs) + tail.length = qs.length ∧
      ∀ u ∈ ts, u ≠ t → count ts m u qs = count ts m u tail := by
  unfold count
  induction qs with
  | nil => exact ⟨[],rfl,fun _ _ _ => rfl⟩
  | cons q qs ih =>
    obtain ⟨tail,len,save⟩ := ih
    by_cases eq : answer m (allOf ts) q = answer m (deleted ts t) q
    · refine ⟨q::tail,?_,?_⟩
      · simp [dist,loss,eq]
        <;> omega
      · intro u hu ne
        rw [dist,dist,save u hu ne]
    · refine ⟨tail,?_,?_⟩
      · simp [dist,loss,eq]
        omega
      · intro u hu ne
        have p := (single ts m q t ht).mp eq
        have same : answer m (allOf ts) q = answer m (deleted ts u) q := by
          apply Classical.byContradiction
          intro bad
          exact ne (p.2 _ hu ((single ts m q u hu).mp bad).1)
        simp [dist,loss,same,save u hu ne]

theorem packing (ts : List T) (m : Q → T → Prop) (ys : List T) (qs : List Q)
    (k : Nat) (nd : ys.Nodup) (sub : ys ⊆ ts)
    (enough : ∀ t ∈ ys, k ≤ count ts m t qs) : ys.length*k ≤ qs.length := by
  induction ys generalizing qs with
  | nil => simp
  | cons t ys ih =>
    obtain ⟨out,nodup⟩ := List.nodup_cons.mp nd
    obtain ⟨tail,len,save⟩ := reserve ts m t (sub List.mem_cons_self) qs
    have lower := enough t List.mem_cons_self
    have rest : ys.length*k ≤ tail.length := by
      apply ih tail nodup (fun {_} a => sub (List.mem_cons_of_mem _ a))
      intro u hu
      have neq : u ≠ t := fun eq => out (eq ▸ hu)
      rw [←save u (sub (List.mem_cons_of_mem _ hu)) neq]
      exact enough u (List.mem_cons_of_mem _ hu)
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem necessary (ts : List T) (m : Q → T → Prop) (qs : List Q) (b e : Nat)
    (nd : ts.Nodup) (ok : Safe (World ts) id (answer m) qs b e) :
    ts.length*(2*b+e+1) ≤ qs.length :=
  packing ts m ts qs _ nd (fun {_} x => x) ((exactFamily ..).mp ok)

theorem block (ts : List T) (m : Q → T → Prop) (t : T) (ht : t ∈ ts) (qs : List Q)
    (own : ∀ q ∈ qs, Private ts m q t) :
    dist (answer m) (allOf ts) (deleted ts t) qs = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have diff := (single ts m q t ht).mpr (own q List.mem_cons_self)
    have rest := ih (fun z hz => own z (List.mem_cons_of_mem q hz))
    rw [dist,rest]
    simp [loss,diff,Nat.add_comm]

/-- Supply actual response slots for each target, with no promise that a copied
document creates such a slot. The budget counts independent corruptible slots. -/
theorem supply (ts : List T) (m : Q → T → Prop) (b e : Nat) (pack : T → List Q)
    (size : ∀ t ∈ ts, (pack t).length = 2*b+e+1)
    (own : ∀ t ∈ ts, ∀ q ∈ pack t, Private ts m q t) :
    (ts.flatMap pack).length = ts.length*(2*b+e+1) ∧
    Safe (World ts) id (answer m) (ts.flatMap pack) b e := by
  have aux (ys : List T) (sub : ys ⊆ ts) :
      (ys.flatMap pack).length = ys.length*(2*b+e+1) ∧
      ∀ t ∈ ys, 2*b+e < dist (answer m) (allOf ts) (deleted ts t) (ys.flatMap pack) := by
    induction ys with
    | nil => simp
    | cons t ys ih =>
      have mem := sub (a:=t) List.mem_cons_self
      obtain ⟨len,rest⟩ := ih (fun {_} x => sub (List.mem_cons_of_mem _ x))
      rw [List.flatMap_cons]
      constructor
      · rw [List.length_append,size t mem,len,List.length_cons,Nat.succ_mul ys.length,Nat.add_comm]
      · intro u hu
        rw [appendDistance]
        rcases List.mem_cons.mp hu with rfl|a
        · rw [block _ _ _ mem _ (own _ mem),size _ mem]
          omega
        · have atTail := rest u a
          omega
  obtain ⟨length,ok⟩ := aux ts (fun {_} x => x)
  exact ⟨length,(exactFamily ..).mpr ok⟩
end Protect37

#print axioms Protect37.single
#print axioms Protect37.privateBit
#print axioms Protect37.governs
#print axioms Protect37.exactFamily
#print axioms Protect37.reserve
#print axioms Protect37.packing
#print axioms Protect37.necessary
#print axioms Protect37.block
#print axioms Protect37.supply
