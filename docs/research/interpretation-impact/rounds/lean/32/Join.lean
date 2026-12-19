namespace Join32
variable {K A B : Type}
def project (d : K → A → B → Prop) (k : K) (a : A) (b : B) :=
  (∃ x, d k a x) ∧ (∃ y, d k y b)
def rectangular (d : K → A → B → Prop) :=
  ∀ k a x y b, d k a x → d k y b → d k a b
theorem lossless (d : K → A → B → Prop) :
    (∀ k a b, project d k a b ↔ d k a b) ↔ rectangular d := by
  constructor
  · intro h k a x y b p r
    exact (h k a b).mp ⟨⟨x,p⟩,⟨y,r⟩⟩
  · intro h k a b
    exact ⟨fun ⟨⟨x,u⟩,⟨y,v⟩⟩ => h k a x y b u v,fun u => ⟨⟨_,u⟩,⟨_,u⟩⟩⟩

theorem exactExternal {s d : K → A → B → Prop} (clean : ∀ k a b, s k a b → d k a b)
    (rect : rectangular d) :
    (∀ k a b, project s k a b ↔ d k a b) ↔
      (∀ k a x, d k a x → ∃ b, s k a b) ∧ (∀ k y b, d k y b → ∃ a, s k a b) := by
  constructor
  · intro h
    exact ⟨fun k a x p => ((h k a x).mpr p).1,fun k y b p => ((h k y b).mpr p).2⟩
  · rintro ⟨l,r⟩ k a b
    exact ⟨fun ⟨⟨x,u⟩,⟨y,v⟩⟩ => rect k a x y b (clean k a x u) (clean k y b v),
      fun u => ⟨l k a b u,r k a b u⟩⟩

def cube (i j : Bool) := i = false ∨ j = false
theorem missingCell :
    (∀ i j, project (fun _ : Unit => cube) () i j) ∧ ¬cube true true :=
  ⟨fun _ _ => ⟨⟨false,Or.inr rfl⟩,⟨false,Or.inl rfl⟩⟩,by simp [cube]⟩

-- A finite fragment of positive evidence cannot pick between a missing and a permitted cell.
theorem noPositiveGuarantee (S : A → Prop) (missing : A) (h : ¬S missing)
    (guess : (A → Prop) → A → Prop) :
    ∃ D : A → Prop, (∀ a, S a → D a) ∧ ¬(guess S missing ↔ D missing) := by
  by_cases a : guess S missing
  · exact ⟨S,fun _ e => e,fun p => h (p.mp a)⟩
  · exact ⟨fun x => S x ∨ x = missing,fun _ e => Or.inl e,fun p => a (p.mpr (Or.inr rfl))⟩

-- No row can identify a legal basis if evidence for the two alternatives is identical.
theorem impossible {W I V Q : Type} (D : W → Prop) (v : W → I → V)
    (q : W → Q) (x y : W) (u : D x) (t : D y) (e : ∀ i,v x i = v y i)
    (n : q x ≠ q y) (f : (I → V) → Q) :
    ∃ z, D z ∧ f (v z) ≠ q z := by
  have eq := congrArg f (funext e)
  by_cases a : f (v x) = q x
  · exact ⟨y,t,fun b => n (a.symm.trans (eq.trans b))⟩
  · exact ⟨x,u,a⟩
end Join32

#print axioms Join32.lossless
#print axioms Join32.exactExternal
#print axioms Join32.missingCell
#print axioms Join32.noPositiveGuarantee
#print axioms Join32.impossible
