namespace Repair37
variable {H E G : Type}
def Le (a b : E → Prop) := ∀ i, a i → b i
theorem refl (a : E → Prop) : Le a a := fun _ h => h
theorem trans {a b c : E → Prop} (x : Le a b) (y : Le b c) : Le a c :=
  fun i z => y i (x i z)
def Cons (s : H → Prop) (ev : H → E → Prop) (p : E → Prop) :=
  ∃ h, s h ∧ Le p (ev h)
def Maximal (s : H → Prop) (ev : H → E → Prop) (p : E → Prop) :=
  Cons s ev p ∧ ∀ u, Cons s ev u → Le p u → Le u p
def Front (s : H → Prop) (ev : H → E → Prop) (h : H) :=
  s h ∧ ∀ u, s u → Le (ev h) (ev u) → Le (ev u) (ev h)

/-- Every branch compatible with a maximal subset, with no arbitrary tie break. -/
theorem branches (s : H → Prop) (ev : H → E → Prop) (h : H) :
    Front s ev h ↔ s h ∧ ∃ p, Maximal s ev p ∧ Le p (ev h) := by
  constructor
  · rintro ⟨m,top⟩
    refine ⟨m,ev h,⟨⟨h,m,refl _⟩,?_⟩,refl _⟩
    rintro u ⟨v,hv,sub⟩ grow
    exact trans sub (top v hv (trans grow sub))
  · rintro ⟨m,p,⟨_,best⟩,sub⟩
    exact ⟨m,fun u hu grow => trans (best (ev u) ⟨u,hu,refl _⟩ (trans sub grow)) sub⟩

theorem finiteExtension (xs : List H) (ev : H → E → Prop) (t : H) (ht : t ∈ xs) :
    ∃ h, Front (fun x => x ∈ xs) ev h ∧ Le (ev t) (ev h) := by
  classical
  induction xs generalizing t with
  | nil => simp at ht
  | cons a xs ih =>
    by_cases stop : ∀ u ∈ xs, Le (ev a) (ev u) → Le (ev u) (ev a)
    · by_cases ta : Le (ev t) (ev a)
      · refine ⟨a,⟨List.mem_cons_self,?_⟩,ta⟩
        intro u hu sub
        rcases List.mem_cons.mp hu with rfl|m
        · exact refl _
        · exact stop u m sub
      · have tail : t ∈ xs := (List.mem_cons.mp ht).resolve_left (by
          rintro rfl; exact ta (refl _))
        obtain ⟨h,⟨mem,max⟩,th⟩ := ih t tail
        refine ⟨h,⟨List.mem_cons_of_mem a mem,?_⟩,th⟩
        intro u hu sub
        rcases List.mem_cons.mp hu with rfl|m
        · exact False.elim (ta (trans th sub))
        · exact max u m sub
    · have witness : ∃ v ∈ xs, Le (ev a) (ev v) ∧ ¬Le (ev v) (ev a) := by
        apply Classical.byContradiction
        intro bad
        exact stop (fun v m sub => Classical.byContradiction fun no => bad ⟨v,m,sub,no⟩)
      obtain ⟨v,m,av,va⟩ := witness
      have seed : ∃ u ∈ xs, Le (ev t) (ev u) := by
        rcases List.mem_cons.mp ht with rfl|b
        · exact ⟨v,m,av⟩
        · exact ⟨t,b,refl _⟩
      obtain ⟨u,b,tu⟩ := seed
      obtain ⟨h,⟨mem,max⟩,uh⟩ := ih u b
      refine ⟨h,⟨List.mem_cons_of_mem a mem,?_⟩,trans tu uh⟩
      intro z hz hzsub
      rcases List.mem_cons.mp hz with rfl|mz
      · exact False.elim (va (trans (max v m (trans hzsub av)) hzsub))
      · exact max z mz hzsub

theorem extendPartial (xs : List H) (ev : H → E → Prop) (p : E → Prop)
    (ok : Cons (fun x => x ∈ xs) ev p) :
    ∃ q, Maximal (fun x => x ∈ xs) ev q ∧ Le p q := by
  obtain ⟨t,m,pt⟩ := ok
  obtain ⟨h,best,th⟩ := finiteExtension xs ev t m
  have v := (branches _ _ _).mp best
  obtain ⟨q,mq,qh⟩ := v.2
  exact ⟨q,mq,trans (trans pt th) (mq.2 (ev h) ⟨h,v.1,refl _⟩ qh)⟩

theorem faithful (s : H → Prop) (ev : H → E → Prop) (h : H)
    (hard : s h) (all : ∀ i, ev h i) : Front s ev h :=
  ⟨hard,fun _ _ _ i _ => all i⟩

theorem refines (s : H → Prop) (ev : H → E → Prop) (t : H)
    (full : s t) (all : ∀ i, ev t i) (h : H) :
    Front s ev h ↔ s h ∧ ∀ i, ev h i := by
  exact ⟨fun z => ⟨z.1,fun i => z.2 t full (fun j _ => all j) i (all i)⟩,
    fun z => faithful _ _ _ z.1 z.2⟩

/-- Duplicate records carry no new inclusion information if all originals remain. -/
theorem copyInvariant {D : Type} (s : H → Prop) (ev : H → E → Prop)
    (copy : D → E) (onto : ∀ i, ∃ d, copy d = i) (h : H) :
    Front s (fun t d => ev t (copy d)) h ↔ Front s ev h := by
  have eq (a b : H) : Le (fun d => ev a (copy d)) (fun d => ev b (copy d)) ↔ Le (ev a) (ev b) := by
    constructor
    · intro p i ai
      obtain ⟨d,rfl⟩ := onto i
      exact p d ai
    · exact fun p d => p (copy d)
  simp only [Front,eq]

theorem coexist (s : H → Prop) (ev : H → E → Prop) (h u : H)
    (hh : Front s ev h) (hu : Front s ev u) (g : H → G) (d : g h ≠ g u) :
    (∃ x, Front s ev x ∧ g x = g h) ∧ (∃ x, Front s ev x ∧ g x = g u) ∧
    ¬∃ x, Front s ev x ∧ g x = g h ∧ g x = g u := by
  exact ⟨⟨h,hh,rfl⟩,⟨u,hu,rfl⟩,fun ⟨_,_,a,b⟩ => d (a.symm.trans b)⟩

/-- The prior frontier cannot replace the original hard domain on update. -/
def before (h : Bool) (_ : Unit) := h = true
def after (h i : Bool) := h = i
theorem reentry :
    ¬Front (fun _ => True) before false ∧
    (∀ h, Front (fun _ => True) after h) ∧
    (∀ h, before h () ↔ after h true) := by
  refine ⟨?_,?_,fun _ => Iff.rfl⟩
  · intro step
    exact Bool.false_ne_true (step.2 true trivial (fun _ _ => rfl) () rfl)
  · intro h
    refine ⟨trivial,?_⟩
    intro t _ sub
    have e : t = h := sub h rfl
    subst t
    exact refl _
end Repair37

#print axioms Repair37.refl
#print axioms Repair37.trans
#print axioms Repair37.branches
#print axioms Repair37.finiteExtension
#print axioms Repair37.extendPartial
#print axioms Repair37.faithful
#print axioms Repair37.refines
#print axioms Repair37.copyInvariant
#print axioms Repair37.coexist
#print axioms Repair37.reentry
