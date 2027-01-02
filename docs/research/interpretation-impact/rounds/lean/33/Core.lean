namespace Core33
variable {I W : Type}
def Meet (E : (I → Prop) → Prop) (s : I → Prop) :=
  ∀ e, E e → ∃ i, e i ∧ s i

theorem doubleBlocker (E : (I → Prop) → Prop) (s : I → Prop) :
    Meet (Meet E) s ↔ ∃ e, E e ∧ ∀ i, e i → s i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have hc : Meet E (fun i => ¬s i) := by
      intro e he
      apply Classical.byContradiction
      intro a
      exact no ⟨e,he,fun i hi => Classical.byContradiction fun n => a ⟨i,hi,n⟩⟩
    obtain ⟨_,hn,hp⟩ := h _ hc
    exact hn hp
  · rintro ⟨e,he,le⟩ t ht
    obtain ⟨i,hi,h'⟩ := ht e he
    exact ⟨i,h',le i hi⟩

def Possible (D : W → Prop) (R : W → I → Prop) (xs : List I) :=
  ∃ w, D w ∧ ∀ i ∈ xs, R w i
def Bad (D : W → Prop) (R : W → I → Prop) (xs : List I) := ¬Possible D R xs
def Diff (D : W → Prop) (R : W → I → Prop) (e : I → Prop) :=
  ∃ w, D w ∧ ∀ i, e i ↔ ¬R w i
theorem hit (D : W → Prop) (R : W → I → Prop) (xs : List I) :
    Bad D R xs ↔ Meet (Diff D R) (fun i => i ∈ xs) := by
  constructor
  · rintro h e ⟨w,hw,eq⟩
    apply Classical.byContradiction
    intro a
    exact h ⟨w,hw,fun i hi => Classical.byContradiction fun n => a ⟨i,(eq i).mpr n,hi⟩⟩
  · rintro h ⟨w,hw,k⟩
    obtain ⟨i,n,m⟩ := h (fun i => ¬R w i) ⟨w,hw,fun _ => Iff.rfl⟩
    exact n (k i m)
theorem shrink {A B : W → Prop} (inc : ∀ w, A w → B w)
    (R : W → I → Prop) (s : List I) : Bad B R s → Bad A R s :=
  fun nb ⟨w,a,h⟩ => nb ⟨w,inc w a,h⟩
theorem more {D : W → Prop} {R : W → I → Prop} {s t : List I}
    (st : ∀ i ∈ s, i ∈ t) (h : Bad D R s) : Bad D R t :=
  fun ⟨w,d,k⟩ => h ⟨w,d,fun i m => k i (st i m)⟩
theorem bounds {L D U : W → Prop} (lo : ∀ w, L w → D w) (hi : ∀ w, D w → U w)
    (R : W → I → Prop) (s : List I) :
    (Bad U R s → Bad D R s) ∧ (Bad D R s → Bad L R s) :=
  ⟨shrink hi R s,shrink lo R s⟩
theorem tight (L U : W → Prop) (inc : ∀ w, L w → U w)
    (R : W → I → Prop) (s : List I) (a : Bad L R s) (b : Possible U R s) :
    ∃ D E : W → Prop, (∀ w, L w → D w) ∧ (∀ w, D w → U w) ∧
      (∀ w, L w → E w) ∧ (∀ w, E w → U w) ∧ Bad D R s ∧ Possible E R s :=
  ⟨L,U,fun _ h => h,inc,inc,fun _ h => h,a,b⟩
theorem separated (D : W → Prop) (R : W → I → Prop) (s : List I) (P : W → Prop) :
    (Possible D R s ∧ Bad (fun w => D w ∧ P w) R s) ↔
      (Possible D R s ∧ ∀ w, D w → (∀ i ∈ s, R w i) → ¬P w) :=
  ⟨fun ⟨p,h⟩ => ⟨p,fun w d k a => h ⟨w,⟨d,a⟩,k⟩⟩,
   fun ⟨p,h⟩ => ⟨p,fun ⟨w,⟨d,a⟩,k⟩ => h w d k a⟩⟩

def subs : List I → List (List I)
  | [] => [[]]
  | a :: xs => subs xs ++ (subs xs).map (a :: ·)
theorem sub_exact (s t : List I) : s ∈ subs t ↔ s.Sublist t := by
  constructor
  · induction t generalizing s with
    | nil => simp [subs]
    | cons a xs ih =>
      rw [subs,List.mem_append,List.mem_map]
      rintro (h|⟨u,h,rfl⟩)
      · exact (ih s h).cons a
      · exact (ih u h).cons_cons a
  · intro h
    induction h with
    | slnil => simp [subs]
    | cons a _ h => exact List.mem_append_left _ h
    | cons_cons a _ h => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)
def Prime (D : W → Prop) (R : W → I → Prop) (s : List I) :=
  Bad D R s ∧ ∀ t : List I, t.Sublist s → t.length < s.length → Possible D R t
def generate (oracle : List I → Bool) (t : List I) :=
  (subs t).filter fun s => oracle s && (subs s).all fun u => !(decide (u.length < s.length) && oracle u)
theorem generated (D : W → Prop) (R : W → I → Prop) (oracle : List I → Bool)
    (ok : ∀ xs, oracle xs = true ↔ Bad D R xs) (s t : List I) :
    s ∈ generate oracle t ↔ s.Sublist t ∧ Prime D R s := by
  simp only [generate,List.mem_filter,sub_exact,Bool.and_eq_true,ok,List.all_eq_true,
    Bool.not_eq_true', Prime]
  constructor
  · rintro ⟨h,b,k⟩
    refine ⟨h,b,?_⟩
    intro u m lt
    apply Classical.byContradiction
    intro bad
    have v := k u m
    simp [lt,(ok u).mpr bad] at v
  · rintro ⟨h,b,k⟩
    refine ⟨h,b,?_⟩
    intro u m
    by_cases lt : u.length < s.length
    · have hno : oracle u ≠ true := fun a => ((ok u).mp a) (k u m lt)
      simp [lt,hno]
    · simp [lt]

theorem primeExists (D : W → Prop) (R : W → I → Prop) (s : List I)
    (h : Bad D R s) : ∃ t, t.Sublist s ∧ Prime D R t := by
  by_cases a : ∀ t : List I, t.Sublist s → t.length < s.length → Possible D R t
  · exact ⟨s,List.Sublist.refl _,h,a⟩
  · obtain ⟨u,x⟩ := Classical.not_forall.mp a
    have sub : u.Sublist s := Classical.byContradiction fun n => x fun m => (n m).elim
    have lt : u.length < s.length := Classical.byContradiction fun n => x fun _ e => (n e).elim
    obtain ⟨t,m,k⟩ := primeExists D R u (fun p => x fun _ _ => p)
    exact ⟨t,m.trans sub,k⟩
termination_by s.length
theorem exactCover (D : W → Prop) (R : W → I → Prop) (oracle : List I → Bool)
    (ok : ∀ xs, oracle xs = true ↔ Bad D R xs) (pool s : List I) (mem : s.Sublist pool) :
    Bad D R s ↔ ∃ t ∈ generate oracle pool, t.Sublist s := by
  constructor
  · intro bad
    obtain ⟨t,m,k⟩ := primeExists D R s bad
    exact ⟨t,(generated D R oracle ok t pool).mpr ⟨m.trans mem,k⟩,m⟩
  · rintro ⟨t,mt,sub⟩
    exact more (fun _ m => sub.subset m) ((generated D R oracle ok t pool).mp mt).2.1
def check (worlds : List W) (fits : W → I → Bool) (s : List I) :=
  !(worlds.any fun w => s.all (fits w))
theorem checkExact (worlds : List W) (fits : W → I → Bool) (s : List I) :
    check worlds fits s = true ↔ Bad (fun w => w ∈ worlds) (fun w i => fits w i = true) s := by
  simp [check,Bad,Possible]
end Core33

#print axioms Core33.doubleBlocker
#print axioms Core33.hit
#print axioms Core33.shrink
#print axioms Core33.more
#print axioms Core33.bounds
#print axioms Core33.tight
#print axioms Core33.separated
#print axioms Core33.sub_exact
#print axioms Core33.generated
#print axioms Core33.primeExists
#print axioms Core33.exactCover
#print axioms Core33.checkExact
