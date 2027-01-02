namespace Family36
open Inquiry36
variable {T Q : Type}

/-- Is there a single accepted row satisfying the question? -/
def Yes (m : Q → T → Prop) (s : T → Prop) (q : Q) := ∃ x, s x ∧ m q x
noncomputable def answer (m : Q → T → Prop) (s : T → Prop) (q : Q) : Bool := by
  classical
  exact decide (Yes m s q)
def reply (m : Q → T → Prop) (s : T → Prop) (q : Q) (b : Bool) := answer m s q = b
def World (xs : List T) (s : T → Prop) := ∀ t, s t → t ∈ xs
def Private (xs : List T) (m : Q → T → Prop) (q : Q) (t : T) :=
  m q t ∧ ∀ u ∈ xs, m q u → u = t

theorem truthful (m : Q → T → Prop) : Total (reply m) := fun _ _ => ⟨_,rfl⟩

theorem reflects (m : Q → T → Prop) (s : T → Prop) (q : Q) :
    answer m s q = true ↔ Yes m s q := by
  classical
  simp [answer]

/-- Every successful adaptive protocol has a target-dependent distinguishing path. -/
theorem path (m : Q → T → Prop) (n : Nat) (s : (T → Prop) → Prop)
    (win : Can (reply m) id n s) (t : T → Prop) (ht : s t) :
    ∃ qs : List Q, qs.length ≤ n ∧ ∀ u, s u →
      (∀ q ∈ qs, answer m t q = answer m u q) → t = u := by
  induction n generalizing s with
  | zero => exact ⟨[],Nat.le_refl _,fun u hu _ => win t ht u hu⟩
  | succ n ih =>
    rcases win with stop|⟨q,f⟩
    · exact ⟨[],Nat.zero_le _,fun u hu _ => stop t ht u hu⟩
    · obtain ⟨qs,b,ok⟩ := ih _ (f (answer m t q)) ⟨ht,rfl⟩
      refine ⟨q::qs,Nat.succ_le_succ b,?_⟩
      intro u hu eq
      exact ok u ⟨hu,(eq q (by simp)).symm⟩ (fun z hz => eq z (List.mem_cons_of_mem _ hz))

theorem baseline (m : Q → T → Prop) (qs : List Q)
    (s : (T → Prop) → Prop)
    (ok : ∀ t, s t → ∀ u, s u → (∀ q ∈ qs, answer m t q = answer m u q) → t = u) :
    Can (reply m) id qs.length s := by
  induction qs generalizing s with
  | nil => exact fun t ht u hu => ok t ht u hu (by simp)
  | cons q qs ih =>
    refine Or.inr ⟨q,fun a => ih _ ?_⟩
    intro t ht u hu eq
    apply ok t ht.1 u hu.1
    intro z hz
    rcases List.mem_cons.mp hz with rfl|e
    · exact ht.2.trans hu.2.symm
    · exact eq z e

/-- On the full world the learner must rule out every single-deletion world. -/
theorem privatePath (xs : List T) (m : Q → T → Prop) (n : Nat)
    (w : Can (reply m) id n (World xs)) :
    ∃ qs : List Q, qs.length ≤ n ∧ ∀ t ∈ xs, ∃ q ∈ qs, Private xs m q t := by
  obtain ⟨qs,b,ok⟩ := path m n _ w (fun x => x ∈ xs) (fun _ hx => hx)
  refine ⟨qs,b,?_⟩
  intro t ht
  apply Classical.byContradiction
  intro fail
  have eq := ok (fun x => x ∈ xs ∧ x ≠ t) (fun _ hx => hx.1) (by
    intro q hq
    apply Bool.eq_iff_iff.mpr
    rw [reflects,reflects]
    constructor
    · rintro ⟨x,hx,mx⟩
      apply Classical.byContradiction
      intro no
      have ex : x = t := Classical.byContradiction fun ne => no ⟨x,⟨hx,ne⟩,mx⟩
      exact fail ⟨q,hq,ex ▸ mx,fun u hu mu =>
        Classical.byContradiction fun ne => no ⟨u,⟨hu,ne⟩,mu⟩⟩
    · rintro ⟨x,hx,mx⟩
      exact ⟨x,hx.1,mx⟩)
  have impossible : t ∈ xs ∧ t ≠ t := (congrFun eq t) ▸ ht
  exact impossible.2 rfl

theorem enough (xs : List T) (m : Q → T → Prop)
    (p : ∀ t ∈ xs, ∃ q, Private xs m q t) :
    Can (reply m) id xs.length (World xs) := by
  classical
  have get : ∃ qs : List Q, qs.length = xs.length ∧ ∀ t ∈ xs, ∃ q ∈ qs, Private xs m q t := by
    suffices ∀ ys : List T, (∀ t ∈ ys, t ∈ xs) →
      ∃ qs : List Q, qs.length = ys.length ∧ ∀ t ∈ ys, ∃ q ∈ qs, Private xs m q t from
      this xs (fun _ h => h)
    intro ys
    induction ys with
    | nil => exact fun _ => ⟨[],rfl,by simp⟩
    | cons t ys ih =>
      intro sub
      obtain ⟨q,hq⟩ := p _ (sub t (by simp))
      obtain ⟨qs,b,k⟩ := ih (fun x hx => sub x (List.mem_cons_of_mem _ hx))
      refine ⟨q::qs,congrArg Nat.succ b,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · exact ⟨q,by simp,hq⟩
      · obtain ⟨z,hz,h⟩ := k x mem
        exact ⟨z,List.mem_cons_of_mem _ hz,h⟩
  obtain ⟨qs,b,all⟩ := get
  rw [← b]
  apply baseline
  intro s hs u hu e
  have mono : ∀ f g, World xs f → World xs g →
      (∀ q ∈ qs, answer m f q = answer m g q) → ∀ x, f x → g x := by
    intro f g hf hg eq x hx
    obtain ⟨q,hq,mx,unique⟩ := all x (hf x hx)
    have yes := (reflects m f q).mpr ⟨x,hx,mx⟩
    rw [eq q hq,reflects] at yes
    obtain ⟨y,hy,my⟩ := yes
    exact unique y (hg _ hy) my ▸ hy
  exact funext fun x => propext ⟨mono _ _ hs hu e x,mono _ _ hu hs (fun q h => (e q h).symm) x⟩

theorem minimum (xs : List T) (m : Q → T → Prop) (n : Nat) (nd : xs.Nodup)
    (w : Can (reply m) id n (World xs)) : xs.length ≤ n := by
  classical
  obtain ⟨qs,b,p⟩ := privatePath xs m n w
  let pick (q : Q) : Option T := if e : ∃ t ∈ xs, m q t then some e.choose else none
  have sub : xs.map some ⊆ qs.map pick := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    obtain ⟨q,hq,mq,unique⟩ := p t ht
    refine List.mem_map.mpr ⟨q,hq,?_⟩
    have e : ∃ u ∈ xs, m q u := ⟨t,ht,mq⟩
    simp only [pick,dite_eq_left e]
    exact congrArg some (unique _ e.choose_spec.1 e.choose_spec.2)
  have mapped : (xs.map some).Nodup :=
    List.Pairwise.map (fun x : T => some x) (fun _ _ h e => h (Option.some.inj e)) nd
  have length := mapped.length_le_of_subset sub
  simp only [List.length_map] at length
  exact Nat.le_trans length b

theorem criterion (xs : List T) (m : Q → T → Prop) :
    (∃ n, Can (reply m) id n (World xs)) ↔ ∀ t ∈ xs, ∃ q, Private xs m q t := by
  constructor
  · rintro ⟨n,h⟩ t ht
    obtain ⟨qs,_,all⟩ := privatePath xs m n h
    obtain ⟨q,_,good⟩ := all t ht
    exact ⟨q,good⟩
  · exact fun p => ⟨_,enough xs m p⟩
end Family36

#print axioms Family36.truthful
#print axioms Family36.reflects
#print axioms Family36.path
#print axioms Family36.baseline
#print axioms Family36.privatePath
#print axioms Family36.enough
#print axioms Family36.minimum
#print axioms Family36.criterion
