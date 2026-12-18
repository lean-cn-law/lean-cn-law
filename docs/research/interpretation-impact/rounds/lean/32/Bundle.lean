namespace Bundle32
open Source32 Induce32
variable {W K V A : Type}
def union (P : W → Prop) (g : W → A → Prop) (a : A) :=
  ∃ w, P w ∧ g w a
def together (P : W → Prop) (g : W → A → Prop) :=
  ∀ x y, P x → P y → ∃ z, P z ∧ ∀ a, g x a ∨ g y a → g z a
def amalgam (P : W → Prop) (g : W → A → Prop) :=
  ∀ xs : List A, (∀ a ∈ xs, union P g a) → ∃ w, P w ∧ ∀ a ∈ xs, g w a
theorem finiteJoin (P : W → Prop) (g : W → A → Prop)
    (live : ∃ w,P w) (up : together P g) : amalgam P g := by
  intro xs
  induction xs with
  | nil =>
    obtain ⟨w,e⟩ := live
    exact fun _ => ⟨w,e,by simp⟩
  | cons a xs ih =>
    intro h
    obtain ⟨x,p,t⟩ := h a List.mem_cons_self
    obtain ⟨y,q,u⟩ := ih (fun i m => h i (List.mem_cons_of_mem _ m))
    obtain ⟨z,r,v⟩ := up x y p q
    refine ⟨z,r,fun i m => v i ?_⟩
    rcases List.mem_cons.mp m with e|e
    · exact Or.inl (e.symm ▸ t)
    · exact Or.inr (u i e)
theorem finiteTheory {P : W → Prop} {g : W → A → Prop}
    (small : ∀ x, P x → ∃ xs : List A, ∀ a, g x a ↔ a ∈ xs) :
    amalgam P g ↔ (∃ w, P w) ∧ together P g := by
  constructor
  · intro h
    obtain ⟨w,p,_⟩ := h [] (by simp)
    refine ⟨⟨w,p⟩,fun x y a b => ?_⟩
    obtain ⟨l,u⟩ := small x a
    obtain ⟨r,v⟩ := small y b
    obtain ⟨z,c,d⟩ := h (l++r) (by
      intro i e
      rcases List.mem_append.mp e with m|m
      · exact ⟨x,a,(u i).mpr m⟩
      · exact ⟨y,b,(v i).mpr m⟩)
    exact ⟨z,c,fun i t => d i (List.mem_append.mpr (t.imp (u i).mp (v i).mp))⟩
  · exact fun ⟨l,u⟩ => finiteJoin P g l u

def deliver (g : Rule K V → Prop) (adm : Tree K V → Prop) :=
  ∃ t, adm t ∧ run g t
theorem upper (P : W → Prop) (g : W → Rule K V → Prop) (adm : Tree K V → Prop)
    (h : amalgam P g) :
    deliver (union P g) adm ↔ ∃ w, P w ∧ deliver (g w) adm := by
  constructor
  · rintro ⟨t,a,u⟩
    obtain ⟨w,p,v⟩ := h ((pieces t).map top) (by
      intro r m
      obtain ⟨b,e,rfl⟩ := List.mem_map.mp m
      exact u b e)
    exact ⟨w,p,t,a,fun b e => v _ (List.mem_map.mpr ⟨b,e,rfl⟩)⟩
  · rintro ⟨w,p,t,a,u⟩
    exact ⟨t,a,fun b e => ⟨w,p,u b e⟩⟩

def alternative (b : Bool) : Rule Unit Bool → Prop
  | .lex _ v => v = b
  | .join _ _ _ => True
theorem manufactured : deliver (union (fun _ => True) alternative)
      (fun t => t = exampleTree false true) ∧
    ¬∃ w, deliver (alternative w) (fun t => t = exampleTree false true) := by
  constructor
  · refine ⟨_,rfl,?_⟩
    simp [run,exampleTree,pieces,union,top,alternative]
  · rintro ⟨w,_,rfl,h⟩
    simp [run,exampleTree,pieces,top,alternative] at h

theorem lower (P : W → Prop) (g : W → Rule K V → Prop) (adm : Tree K V → Prop) :
    deliver (must P g) adm → ∀ w, P w → deliver (g w) adm := by
  rintro ⟨t,a,u⟩ w p
  exact ⟨t,a,fun b e => (u b e).2 w p⟩

theorem differentProof :
    (∀ w, deliver (alternative w) (fun t => ∃ v, t = .leaf () v)) ∧
    ¬deliver (must (fun _ => True) alternative) (fun t => ∃ v, t = .leaf () v) := by
  constructor
  · exact fun w => ⟨_,⟨w,rfl⟩,by simp [run,pieces,top,alternative]⟩
  · rintro ⟨_,⟨v,rfl⟩,h⟩
    have d := (h _ (self _)).2
    have a : v = false := d false True.intro
    have b : v = true := d true True.intro
    exact Bool.false_ne_true (a.symm.trans b)
end Bundle32

#print axioms Bundle32.finiteJoin
#print axioms Bundle32.finiteTheory
#print axioms Bundle32.upper
#print axioms Bundle32.manufactured
#print axioms Bundle32.lower
#print axioms Bundle32.differentProof
