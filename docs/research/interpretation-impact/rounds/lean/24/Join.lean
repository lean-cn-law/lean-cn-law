namespace Join24
variable {K A B : Type}
-- K is the preserved key. A is the skipped vector. B is the new reviewed vector.
def cached (p : K → A → B → Prop) (k : K) (a : A) := ∃ b, p k a b
def checked (p : K → A → B → Prop) (k : K) (b : B) := ∃ a, p k a b
def join (p q : K → A → B → Prop) (k : K) (a : A) (b : B) :=
  cached p k a ∧ checked q k b
def compatible (p q : K → A → B → Prop) :=
  ∀ k, (∃ b, checked q k b) → ∀ a, cached p k a ↔ cached q k a
def closed (q : K → A → B → Prop) :=
  ∀ k a c b d, q k a b → q k c d → q k a d

theorem full (p q : K → A → B → Prop) :
    (∀ k a b, q k a b → join p q k a b) ↔
      ∀ k a, cached q k a → cached p k a := by
  constructor
  · rintro h k a ⟨b,v⟩
    exact (h k a b v).1
  · exact fun h k a b v => ⟨h k a ⟨b,v⟩,a,v⟩

theorem exactJoin (p q : K → A → B → Prop) :
    (∀ k a b, join p q k a b ↔ q k a b) ↔ compatible p q ∧ closed q := by
  constructor
  · intro h
    constructor
    · rintro k ⟨b,s⟩ a
      constructor
      · intro w
        exact ⟨b,(h k a b).mp ⟨w,s⟩⟩
      · rintro ⟨d,w⟩
        exact ((h k a d).mpr w).1
    · intro k a c b d x y
      exact (h k a d).mp ⟨((h k a b).mpr x).1,c,y⟩
  · rintro ⟨t,z⟩ k a b
    constructor
    · rintro ⟨l,c,w⟩
      obtain ⟨d,h⟩ := (t k ⟨b,c,w⟩ a).mp l
      exact z k a c d b h w
    · intro w
      exact ⟨(t k ⟨b,a,w⟩ a).mpr ⟨b,w⟩,a,w⟩

theorem functionKey (q : K → A → B → Prop)
    (key : ∀ k a c b d, q k a b → q k c d → a = c) : closed q := by
  intro k a c b d x y
  rw [key k a c b d x y]
  exact y

def diag (_ : Unit) (a b : Bool) := a = b
theorem unchangedCanFail :
    compatible diag diag ∧ join diag diag () false true ∧ ¬ diag () false true := by
  exact ⟨fun _ _ _ => Iff.rfl,⟨⟨false,rfl⟩,⟨true,rfl⟩⟩,by unfold diag; decide⟩
def keyed (k a b : Bool) := a = k ∧ b = k
theorem restore (k a b : Bool) : join keyed keyed k a b ↔ keyed k a b := by
  apply (exactJoin keyed keyed).mpr _ k a b
  exact ⟨fun _ _ _ => Iff.rfl,functionKey _ (fun _ _ _ _ _ x y => x.1.trans y.1.symm)⟩

-- A lost key is invisible to assembly, but remains an issue for the audit ledger.
theorem retired (p q : K → A → B → Prop) (k : K)
    (dead : ∀ b, ¬ checked q k b) : ∀ a b, ¬ join p q k a b :=
  fun _ b w => dead b w.2
end Join24

#print axioms Join24.full
#print axioms Join24.exactJoin
#print axioms Join24.functionKey
#print axioms Join24.unchangedCanFail
#print axioms Join24.restore
#print axioms Join24.retired
