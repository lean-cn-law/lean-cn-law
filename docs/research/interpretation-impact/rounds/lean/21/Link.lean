namespace Link21
variable {X Y K : Type}
def join (L : X → Prop) (R : Y → Prop) (C : X → Y → Prop) :=
  ∃ x y, L x ∧ R y ∧ C x y

-- Equality of one global yes/no for all possible tables forces exact pair identification.
theorem allTables (D : X → Prop) (E : Y → Prop) (C B : X → Y → Prop) :
    (∀ L R, (∀ x, L x → D x) → (∀ y, R y → E y) → (join L R C ↔ join L R B)) ↔
      ∀ x y, D x → E y → (C x y ↔ B x y) := by
  constructor
  · intro h x y d e
    have q := h (fun u => u = x) (fun v => v = y)
      (by intro u p; exact p.symm ▸ d) (by intro v p; exact p.symm ▸ e)
    simpa [join] using q
  · intro h L R d e
    exact ⟨fun ⟨x,y,l,r,c⟩ => ⟨x,y,l,r,(h x y (d x l) (e y r)).mp c⟩,
      fun ⟨x,y,l,r,b⟩ => ⟨x,y,l,r,(h x y (d x l) (e y r)).mpr b⟩⟩

theorem projection (D : X → Prop) (v : X → K) :
    (∀ L R, (∀ x, L x → D x) → (∀ y, R y → D y) →
      (join L R Eq ↔ join L R (fun x y => v x = v y))) ↔
    ∀ x y, D x → D y → v x = v y → x = y := by
  rw [allTables]
  exact ⟨fun h x y d e => (h x y d e).mpr,
    fun h x y d e => ⟨congrArg v,h x y d e⟩⟩

-- A join can agree globally and still pair the wrong records.
theorem hidden :
    let l := fun x : Bool => x = true
    let r := fun _ : Bool => True
    join l r Eq ∧ join l r (fun _ _ => True) ∧
      ∃ x y, l x ∧ r y ∧ x ≠ y :=
  ⟨⟨true,true,rfl,trivial,rfl⟩,⟨true,true,rfl,trivial,trivial⟩,
    ⟨true,false,rfl,trivial,by decide⟩⟩

-- Uniform renaming preserves the join when the renaming reflects identity.
theorem rename {P Q : Type} (f : P → Q) (inj : Function.Injective f)
    (s t : P) : f s = f t ↔ s = t :=
  ⟨@inj s t,congrArg f⟩

structure Key (Party Event : Type) where
  holder : Party
  other : Party
  event : Event

structure Record (Party Event : Type) where
  key : Key Party Event
  doneAt : Nat

variable {P E : Type}

def linked (q : Key P E) (whenAt : Nat) (r : Record P E) :=
  r.key = q ∧ r.doneAt < whenAt

theorem after (q : Key P E) (n : Nat) :
    ¬ linked q n ⟨q,n⟩ ∧ linked q (n+1) ⟨q,n⟩ :=
  ⟨fun h => Nat.lt_irrefl n h.2,rfl,Nat.lt_succ_self n⟩

theorem swapped (q : Key P E) (ne : q.holder ≠ q.other) (n t : Nat) :
    ¬ linked q t ⟨⟨q.other,q.holder,q.event⟩,n⟩ := by
  intro h
  exact ne (congrArg Key.holder h.1).symm

theorem incident (q : Key P E) (e : E) (ne : q.event ≠ e) (n t : Nat) :
    ¬ linked q t ⟨⟨q.holder,q.other,e⟩,n⟩ := by
  intro h
  exact ne (congrArg Key.event h.1).symm

theorem earlier (q : Key P E) (r : Record P E) (t u : Nat)
    (le : t ≤ u) (h : linked q t r) : linked q u r :=
  ⟨h.1,Nat.lt_of_lt_of_le h.2 le⟩

-- Only coordinate-preserving mappings can be freely substituted at a lookup.
theorem allEvidence (a b : X → K) :
    (∀ tests : K → Prop, ∀ x, tests (a x) ↔ tests (b x)) ↔ a = b := by
  constructor
  · intro h
    funext x
    exact (h (fun k => a x = k) x).mp rfl
  · rintro rfl _ _
    exact Iff.rfl
end Link21

#print axioms Link21.allTables
#print axioms Link21.projection
#print axioms Link21.hidden
#print axioms Link21.rename
#print axioms Link21.after
#print axioms Link21.swapped
#print axioms Link21.incident
#print axioms Link21.earlier
#print axioms Link21.allEvidence
