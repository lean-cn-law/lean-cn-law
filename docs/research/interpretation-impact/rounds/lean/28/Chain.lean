namespace Chain28
variable {A B : Type}
def legal (op : A → B → A) (s : A) : List B → List A → A → Prop
  | [], [], z => z = s
  | a::xs, t::ts, z => t = op s a ∧ legal op t xs ts z
  | _,_,_ => False

def trace (op : A → B → A) (s : A) : List B → List A
  | [] => []
  | a::xs => op s a :: trace op (op s a) xs

theorem factor (op : A → B → A) (s : A) (xs : List B) (ts : List A) (z : A) :
    legal op s xs ts z ↔ ts = trace op s xs ∧ z = xs.foldl op s := by
  induction xs generalizing s ts with
  | nil => cases ts <;> simp [legal,trace]
  | cons a xs ih =>
    cases ts with
    | nil => simp [legal,trace]
    | cons t ts =>
      constructor
      · rintro ⟨rfl,p⟩
        obtain ⟨a,b⟩ := (ih _ _).mp p
        exact ⟨congrArg (_ :: ·) a,b⟩
      · rintro ⟨h,e⟩
        obtain ⟨q,r⟩ := List.cons.inj h
        subst t
        exact ⟨rfl,(ih _ _).mpr ⟨r,e⟩⟩

theorem eliminate (op : A → B → A) (s : A) (xs : List B) (z : A) :
    (∃ ts, legal op s xs ts z) ↔ z = xs.foldl op s := by
  exact ⟨fun ⟨_,h⟩ => ((factor _ _ _ _ _).mp h).2,
         fun h => ⟨_,(factor _ _ _ _ _).mpr ⟨rfl,h⟩⟩⟩
theorem unique (op : A → B → A) (s : A) (xs : List B) (ts us : List A) (z u : A)
    (h : legal op s xs ts z) (v : legal op s xs us u) : ts = us ∧ z = u := by
  obtain ⟨a,b⟩ := (factor _ _ _ _ _).mp h
  obtain ⟨c,d⟩ := (factor _ _ _ _ _).mp v
  exact ⟨a.trans c.symm,b.trans d.symm⟩

theorem allTrue (xs : List Bool) (a : Bool) :
    xs.foldl Bool.and a = true ↔ a = true ∧ ∀ x ∈ xs, x = true := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [ih,and_assoc]

theorem unshared :
    (∃ u v : Bool, u = (true && true) ∧ false = (v && true)) ∧
    ¬ ∃ t : Bool, t = (true && true) ∧ false = (t && true) := by
  decide
end Chain28

#print axioms Chain28.factor
#print axioms Chain28.eliminate
#print axioms Chain28.unique
#print axioms Chain28.allTrue
#print axioms Chain28.unshared
