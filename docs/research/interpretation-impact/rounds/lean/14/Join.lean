namespace Join
variable {A I B Q X : Type}
def Sol (o : A → I → Prop) (r : I → B → Prop) (a : A) (i : I) (b : B) :=
  o a i ∧ r i b
def Live (o : A → I → Prop) (p : I → B → Prop) (a : A) (i : I) :=
  o a i ∧ ∃ b, p i b
def Image (o : A → I → Prop) (r : I → B → Prop) (obs : A → I → B → Q) (q : Q) :=
  ∃ a i b, Sol o r a i b ∧ obs a i b = q

theorem boundaryIff (o c : A → I → Prop) (r : I → B → Prop) :
    (∀ a i b, Sol c r a i b ↔ Sol o r a i b) ↔
      ∀ a i, (∃ b, r i b) → (c a i ↔ o a i) := by
  constructor
  · intro h a i t
    obtain ⟨b,hb⟩ := t
    exact ⟨fun x => ((h a i b).mp ⟨x,hb⟩).1,fun x => ((h a i b).mpr ⟨x,hb⟩).1⟩
  · intro h a i b
    exact ⟨fun z => ⟨(h a i ⟨b,z.2⟩).mp z.1,z.2⟩,fun z => ⟨(h a i ⟨b,z.2⟩).mpr z.1,z.2⟩⟩
theorem liveIff (o : A → I → Prop) (p r : I → B → Prop) :
    (∀ a i b, Sol (Live o p) r a i b ↔ Sol o r a i b) ↔
      ∀ i, (∃ a, o a i) → (∃ b, r i b) → ∃ b, p i b := by
  rw [boundaryIff]
  constructor
  · rintro h i ⟨a,ok⟩ nr
    exact ((h a i nr).mpr ok).2
  · intro h a i nr
    exact ⟨fun z => z.1,fun z => ⟨z,h i ⟨a,z⟩ nr⟩⟩

-- The smallest exact subcache for a family of permitted replacements.
def Need (o : A → I → Prop) (r : X → I → B → Prop) (a : A) (i : I) :=
  o a i ∧ ∃ x b, r x i b
theorem familyMinimum (o c : A → I → Prop) (r : X → I → B → Prop)
    (auth : ∀ a i, c a i → o a i) :
    (∀ x a i b, Sol c (r x) a i b ↔ Sol o (r x) a i b) ↔
      ∀ a i, Need o r a i → c a i := by
  constructor
  · rintro h a i ⟨ok,x,b,hb⟩
    exact ((h x a i b).mpr ⟨ok,hb⟩).1
  · intro k x a i b
    exact ⟨fun z => ⟨auth a i z.1,z.2⟩,fun z => ⟨k a i ⟨z.1,x,b,z.2⟩,z.2⟩⟩
theorem familySufficient (o : A → I → Prop) (r : X → I → B → Prop) :
    ∀ x a i b, Sol (Need o r) (r x) a i b ↔ Sol o (r x) a i b :=
  (familyMinimum o _ r (fun _ _ z => z.1)).mpr (fun _ _ t => t)

theorem obsIff (o c : A → I → Prop) (r : I → B → Prop) (obs : A → I → B → Q)
    (auth : ∀ a i, c a i → o a i) :
    (∀ q, Image c r obs q ↔ Image o r obs q) ↔
      ∀ a i b, Sol o r a i b → Image c r obs (obs a i b) := by
  constructor
  · exact fun h a i b sol => (h _).mpr ⟨a,i,b,sol,rfl⟩
  · intro h q
    constructor
    · rintro ⟨a,i,b,m,e⟩
      exact ⟨a,i,b,⟨auth a i m.1,m.2⟩,e⟩
    · rintro ⟨a,i,b,m,rfl⟩
      exact h a i b m

-- Derive the join from equations with two-way interfaces.
variable {U V : Type}
def outer (f : A → V → A) (u : A → U) (a : A) (i : U × V) :=
  f a i.2 = a ∧ u a = i.1
def inner (g : U → B → B) (v : B → V) (i : U × V) (b : B) :=
  g i.1 b = b ∧ v b = i.2
theorem factor (f : A → V → A) (g : U → B → B) (u : A → U) (v : B → V) (a : A) (b : B) :
    (f a (v b) = a ∧ g (u a) b = b) ↔
      ∃ i, Sol (outer f u) (inner g v) a i b := by
  constructor
  · intro h
    exact ⟨(u a,v b),⟨h.1,rfl⟩,h.2,rfl⟩
  · rintro ⟨⟨s,t⟩,⟨hf,hu⟩,hg,hv⟩
    change u a = s at hu
    change v b = t at hv
    subst s
    subst t
    exact ⟨hf,hg⟩

-- Editing the outside also requires justification for the reused cache.
theorem guardedJoin (o o' : A → I → Prop) (p r : I → B → Prop)
    (matchOut : ∀ a i, (∃ b, r i b) → (o a i ↔ o' a i))
    (cover : ∀ i, (∃ a, o a i) → (∃ b, r i b) → ∃ b, p i b) :
    ∀ a i b, Sol (Live o p) r a i b ↔ Sol o' r a i b :=
  fun a i b => ((liveIff o p r).mpr cover a i b).trans
    ((boundaryIff o' o r).mpr matchOut a i b)

def eqOut (a i : Bool) := a = i
def oldR (i b : Bool) := i = b ∧ b = false
def newR (i b : Bool) := i = b
theorem newWitness : Sol eqOut newR true true true ∧
    ¬Sol (Live eqOut oldR) newR true true true := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  rintro ⟨⟨_,b,e,h⟩,_⟩
  cases e.trans h
theorem flatView : ∀ q : Unit,
    Image (Live eqOut oldR) newR (fun _ _ _ => ()) q ↔ Image eqOut newR (fun _ _ _ => ()) q := by
  intro q
  cases q
  exact ⟨fun _ => ⟨false,false,false,⟨rfl,rfl⟩,rfl⟩,
    fun _ => ⟨false,false,false,⟨⟨rfl,false,rfl,rfl⟩,rfl⟩,rfl⟩⟩
end Join

#print axioms Join.boundaryIff
#print axioms Join.liveIff
#print axioms Join.familyMinimum
#print axioms Join.familySufficient
#print axioms Join.obsIff
#print axioms Join.factor
#print axioms Join.guardedJoin
#print axioms Join.newWitness
#print axioms Join.flatView
