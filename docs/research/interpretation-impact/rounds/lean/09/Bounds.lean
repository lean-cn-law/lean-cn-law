namespace Bracket
variable {X Y : Type}
def sub (p q : X → Prop) := ∀ x, p x → q x
def between (lo hi r : X → Prop) := sub lo r ∧ sub r hi
def seen (f : X → Y) (r : X → Prop) (y : Y) := ∃ x, r x ∧ f x = y
def exact (f : X → Y) (lo hi : X → Prop) :=
  ∀ y, seen f hi y → seen f lo y
def certain (f : X → Y) (r : X → Prop) (b : Y) :=
  (∃ x, r x) ∧ ∀ x, r x → f x = b

theorem imageMono {p q : X → Prop} (pq : sub p q) (f : X → Y) (y : Y) :
    seen f p y → seen f q y := by
  rintro ⟨x,h,e⟩
  exact ⟨x,pq x h,e⟩

-- A complete test for the information actually supplied by two bounds.
theorem allCompletions (f : X → Y) (lo hi : X → Prop) (h : sub lo hi) :
    exact f lo hi ↔
      ∀ p q, between lo hi p → between lo hi q → ∀ y, seen f p y ↔ seen f q y := by
  constructor
  · intro done p q hp hq y
    exact ⟨fun v => imageMono hq.1 _ _ (done _ (imageMono hp.2 _ _ v)),
           fun v => imageMono hp.1 _ _ (done _ (imageMono hq.2 _ _ v))⟩
  · intro unique y
    exact (unique hi lo ⟨h,fun _ e => e⟩ ⟨fun _ e => e,h⟩ y).mp

theorem certificate (f : X → Y) (lo hi : X → Prop) (h : sub lo hi) (b : Y) :
    (∀ p, between lo hi p → certain f p b) ↔
    (∃ x, lo x) ∧ ∀ x, hi x → f x = b := by
  constructor
  · intro all
    exact ⟨(all lo ⟨fun _ e => e,h⟩).1,(all hi ⟨h,fun _ e => e⟩).2⟩
  · rintro ⟨⟨x,hx⟩,ok⟩ p hp
    exact ⟨⟨x,hp.1 _ hx⟩,fun i hi => ok i (hp.2 _ hi)⟩

theorem refine (f : X → Y) {l h l' h' : X → Prop} (done : exact f l h)
    (a : sub l l') (b : sub h' h) : exact f l' h' :=
  fun y v => imageMono a f y (done y (imageMono b f y v))

theorem unresolved (f : X → Y) {l h : X → Prop} (a : sub l h)
    (x : X) (hx : h x) (new : ¬seen f l (f x)) :
    ∃ r, between l h r ∧ seen f r (f x) ∧ ¬seen f l (f x) := by
  exact ⟨fun t => l t ∨ t = x,⟨fun _ ht => .inl ht,fun t ht =>
    ht.elim (a t) (fun e => e.symm ▸ hx)⟩,⟨x,.inr rfl,rfl⟩,new⟩

-- One possible evaluation order. Only those still undecided cost a call.
def pass (tested : List X) (x : X) := x ∈ tested
def lower (r : X → Prop) (tested : List X) (x : X) := pass tested x ∧ r x
def upper (scope r : X → Prop) (tested : List X) (x : X) :=
  scope x ∧ (pass tested x → r x)
theorem invariant (r scope : X → Prop) (ok : sub r scope) (xs : List X) :
    between (lower r xs) (upper scope r xs) r :=
  ⟨fun _ h => h.2,fun _ h => ⟨ok _ h,fun _ => h⟩⟩
theorem finiteBudget (r scope : X → Prop) (xs : List X)
    (covers : ∀ x, scope x → x ∈ xs) (f : X → Y) :
    exact f (lower r xs) (upper scope r xs) := by
  rintro y ⟨x,⟨h,checked⟩,e⟩
  have v := covers x h
  exact ⟨x,⟨v,checked v⟩,e⟩

-- A sound algorithm observing membership only cannot generally beat this
-- bound: every untested point might be the sole witness for a different label.
theorem pivotal (scope : X → Prop) (xs : List X) (x a : X)
    (hx : scope x) (ha : scope a) (untested : x ∉ xs)
    (f : X → Y) (ne : f a ≠ f x) :
    ∃ r s, sub r scope ∧ sub s scope ∧
      (∀ z ∈ xs, r z ↔ s z) ∧ certain f r (f a) ∧ ¬certain f s (f a) := by
  refine ⟨fun z => z = a,fun z => z = a ∨ z = x,
    fun z e => e.symm ▸ ha,?_,?_,⟨⟨a,rfl⟩,fun z e => congrArg f e⟩,
    fun c => ne (c.2 x (.inr rfl)).symm⟩
  · rintro z (e|e)
    · exact e.symm ▸ ha
    · exact e.symm ▸ hx
  · intro z hz
    exact ⟨.inl,fun h => h.elim id (fun e => False.elim (untested (e ▸ hz)))⟩

-- Uniform stabilization can be obtained on a finite output alphabet even
-- for an infinite fact domain, provided absent output classes disappear.
def shrinking (l h : Nat → X → Prop) :=
  ∀ m n, m ≤ n → sub (l m) (l n) ∧ sub (h n) (h m)
def settles (f : X → Y) (l h : Nat → X → Prop) (y : Y) :=
  ∃ n, seen f (h n) y → seen f (l n) y
theorem uniform (f : X → Y) (l h : Nat → X → Prop) (mono : shrinking l h)
    (ys : List Y) (fin : ∀ y, y ∈ ys) :
    (∃ n, ∀ m, n ≤ m → exact f (l m) (h m)) ↔ ∀ y, settles f l h y := by
  constructor
  · rintro ⟨n,ok⟩ y
    exact ⟨n,ok n (Nat.le_refl _) y⟩
  · intro localOK
    have stages (zs : List Y) :
        ∃ n, ∀ m, n ≤ m → ∀ y ∈ zs, seen f (h m) y → seen f (l m) y := by
      induction zs with
      | nil => exact ⟨0,fun _ _ _ a => False.elim (List.not_mem_nil a)⟩
      | cons z zs ih =>
        obtain ⟨i,hi⟩ := localOK z
        obtain ⟨j,hj⟩ := ih
        refine ⟨max i j,?_⟩
        intro m le y hy v
        rcases List.mem_cons.mp hy with e|tail
        · subst y
          obtain ⟨inc,dec⟩ := mono i m (by omega)
          exact imageMono inc _ _ (hi (imageMono dec _ _ v))
        · exact hj m (by omega) y tail v
    obtain ⟨n,hn⟩ := stages ys
    exact ⟨n,fun m le y => hn m le y (fin y)⟩

theorem convergenceTest (f : X → Y) (l h : Nat → X → Prop) (r : X → Prop)
    (sound : ∀ n, between (l n) (h n) r) (y : Y) :
    settles f l h y ↔
      (seen f r y → ∃ n, seen f (l n) y) ∧
      (¬seen f r y → ∃ n, ¬seen f (h n) y) := by
  constructor
  · rintro ⟨n,q⟩
    exact ⟨fun w => ⟨n,q (imageMono (sound n).2 _ _ w)⟩,
      fun v => ⟨n,fun w => v (imageMono (sound n).1 _ _ (q w))⟩⟩
  · rintro ⟨pos,neg⟩
    by_cases v : seen f r y
    · obtain ⟨n,q⟩ := pos v
      exact ⟨n,fun _ => q⟩
    · obtain ⟨n,q⟩ := neg v
      exact ⟨n,fun w => False.elim (q w)⟩

def tailBound (n x : Nat) := x = 0 ∨ n < x
theorem noUniformByPoint :
    shrinking (fun _ x : Nat => x = 0) tailBound ∧
    (∀ x, (∀ n, tailBound n x) ↔ x = 0) ∧
    (∀ n, ¬exact (fun x => decide (x = 0)) (fun x => x = 0) (tailBound n)) := by
  refine ⟨?_,?_,?_⟩
  · intro i j le
    exact ⟨fun _ h => h,fun x hx => hx.imp_right (fun k => by omega)⟩
  · exact fun x => ⟨fun h => (h x).resolve_right (Nat.lt_irrefl _),fun e _ => .inl e⟩
  · intro n ready
    obtain ⟨x,hx,he⟩ := ready false ⟨n+1,.inr (by omega),by simp⟩
    simp [hx] at he

-- The two marginal output sets alone do not tell us which outcomes pair.
def bit (p : Bool × Bool) := p.1 == p.2
theorem pairing :
    let a : Bool × Bool → Prop := fun p => p.1 = p.2
    let b : Bool × Bool → Prop := fun p => p.1 ≠ p.2
    (∀ v, seen Prod.fst a v ∧ seen Prod.fst b v ∧ seen Prod.snd a v ∧ seen Prod.snd b v) ∧
    certain bit a true ∧ certain bit b false := by
  refine ⟨?_,⟨⟨(false,false),rfl⟩,?_⟩,⟨⟨(false,true),by decide⟩,?_⟩⟩
  · intro v
    exact ⟨⟨(v,v),rfl,rfl⟩,⟨(v,!v),by cases v <;> decide,rfl⟩,
      ⟨(v,v),rfl,rfl⟩,⟨(!v,v),by cases v <;> decide,rfl⟩⟩
  · intro p e
    simp [bit,e]
  · intro p e
    exact beq_eq_false_iff_ne.mpr e

theorem multiStillOpen :
    exact (fun b : Bool => b) (fun _ => True) (fun _ => True) ∧
    ¬∃ b, certain (fun t : Bool => t) (fun _ => True) b := by
  refine ⟨fun _ h => h,?_⟩
  rintro ⟨b,_,h⟩
  exact Bool.false_ne_true ((h false trivial).trans (h true trivial).symm)

theorem impossible (l h : X → Prop) (ok : sub l h) :
    (∀ p, between l h p → ¬∃ x, p x) ↔ ¬∃ x, h x := by
  exact ⟨fun v => v h ⟨ok,fun _ a => a⟩,
    fun v _ b ⟨x,hx⟩ => v ⟨x,b.2 _ hx⟩⟩

theorem noWitnessYet (l h : X → Prop) (ok : sub l h)
    (miss : ¬∃ x, l x) (could : ∃ x, h x) :
    (∃ p, between l h p ∧ ¬∃ x, p x) ∧ (∃ q, between l h q ∧ ∃ x, q x) := by
  exact ⟨⟨l,⟨fun _ e => e,ok⟩,miss⟩,⟨h,⟨ok,fun _ e => e⟩,could⟩⟩

-- A joint candidate includes both endpoints on the same admissible fact.
-- The old and new interfaces can use different types before projection.
def reuse {A B : Type} (r : X → Prop) (a : X → A) (b : X → B)
    (f : A → Y) (g : B → Y) := (∃ x, r x) ∧ ∀ x, r x → f (a x) = g (b x)

theorem fields {A B O T U : Type} (r : X → Prop) (a : X → A) (b : X → B)
    (i : A → O) (j : B → O) (k : A → T) (m : B → T) (v : A → U) (w : B → U) :
    reuse r a b (fun x => (i x,k x,v x)) (fun y => (j y,m y,w y)) ↔
      reuse r a b i j ∧ reuse r a b k m ∧ reuse r a b v w := by
  constructor
  · rintro ⟨non,h⟩
    exact ⟨⟨non,fun x hx => congrArg Prod.fst (h x hx)⟩,
      ⟨non,fun x hx => congrArg (fun z => z.2.1) (h x hx)⟩,
      ⟨non,fun x hx => congrArg (fun z => z.2.2) (h x hx)⟩⟩
  · rintro ⟨⟨non,f⟩,⟨_,g⟩,⟨_,q⟩⟩
    exact ⟨non,fun x hx => Prod.ext (f x hx) (Prod.ext (g x hx) (q x hx))⟩
end Bracket

#print axioms Bracket.imageMono
#print axioms Bracket.allCompletions
#print axioms Bracket.certificate
#print axioms Bracket.refine
#print axioms Bracket.unresolved
#print axioms Bracket.invariant
#print axioms Bracket.finiteBudget
#print axioms Bracket.pivotal
#print axioms Bracket.uniform
#print axioms Bracket.convergenceTest
#print axioms Bracket.noUniformByPoint
#print axioms Bracket.pairing
#print axioms Bracket.multiStillOpen
#print axioms Bracket.impossible
#print axioms Bracket.noWitnessYet
#print axioms Bracket.fields
