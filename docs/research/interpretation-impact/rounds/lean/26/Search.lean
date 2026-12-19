namespace Search26
open Cover26
variable {K X : Type}
def choices : List K → List (List K)
  | [] => [[]]
  | i::is => choices is ++ (choices is).map (i :: ·)
def sel (s : List K) := fun i => i ∈ s
def gen (pool : List K) (pass : List K → Bool) := (choices pool).filter pass

theorem bounded (pool s : List K) (m : s ∈ choices pool) : sub (sel s) (sel pool) := by
  induction pool generalizing s with
  | nil => simp [choices] at m; subst s; exact fun _ h => h
  | cons i l ih =>
    rw [choices,List.mem_append] at m
    rcases m with u|v
    · exact fun j h => List.mem_cons.mpr (.inr (ih s u j h))
    · obtain ⟨t,w,rfl⟩ := List.mem_map.mp v
      intro j h
      rcases List.mem_cons.mp h with e|q
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons.mpr (.inr (ih t w j q))

theorem allSelections (pool : List K) (s : K → Prop) (h : sub s (sel pool)) :
    ∃ t ∈ choices pool, sel t = s := by
  classical
  have build : ∀ l : List K, l.filter (fun x => decide (s x)) ∈ choices l := by
    intro l
    induction l with
    | nil => simp [choices]
    | cons i l ih =>
      rw [choices,List.mem_append]
      by_cases it : s i
      · right
        exact List.mem_map.mpr ⟨_,ih,by simp [it]⟩
      · left; simpa [List.filter_cons,it] using ih
  refine ⟨_,build pool,?_⟩
  funext x
  apply propext
  simp only [sel,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun a => ⟨h x a,a⟩⟩

theorem generation (pool : List K) (pass : List K → Bool) (target : (K → Prop) → Prop)
    (cert : ∀ t, sub (sel t) (sel pool) → (pass t = true ↔ target (sel t))) (s : K → Prop) :
    (∃ t ∈ gen pool pass, sel t = s) ↔ sub s (sel pool) ∧ target s := by
  constructor
  · rintro ⟨t,m,rfl⟩
    obtain ⟨i,u⟩ := List.mem_filter.mp m
    exact ⟨bounded _ _ i,(cert t (bounded _ _ i)).mp u⟩
  · rintro ⟨h,r⟩
    obtain ⟨t,i,q⟩ := allSelections pool s h
    exact ⟨t,List.mem_filter.mpr ⟨i,(cert t (bounded _ _ i)).mpr (q.symm ▸ r)⟩,q⟩

def sameCell (a : X → Prop) (b : K → X → Prop) (pool : List K) (x y : X) :=
  (a x ↔ a y) ∧ ∀ k ∈ pool, b k x ↔ b k y
def representative (a : X → Prop) (b : K → X → Prop) (pool : List K) (panel : List X) :=
  ∀ x, ∃ y ∈ panel, sameCell a b pool x y
def sample (a : X → Prop) (b : K → X → Prop) (s : K → Prop) (panel : List X) :=
  (∃ x ∈ panel, a x) ∧ (∀ x ∈ panel, a x ↔ unionOf b s x) ∧
  ∀ i, s i → ∃ x ∈ panel, a x ∧ b i x ∧ ∀ j, s j → b j x → j = i

theorem liftPanel (a : X → Prop) (b : K → X → Prop) (ok : (K → Prop) → Prop)
    (pool : List K) (panel : List X) (rep : representative a b pool panel)
    (s : K → Prop) (h : sub s (sel pool)) :
    link a b ok s ↔ ok s ∧ sample a b s panel := by
  rw [link,privateIff]
  constructor
  · rintro ⟨⟨x,q⟩,v,e,p⟩
    obtain ⟨y,m,r,_⟩ := rep x
    refine ⟨v,⟨y,m,r.mp q⟩,fun z _ => e z,?_⟩
    intro i u
    obtain ⟨z,l,w,g⟩ := p i u
    obtain ⟨f,n,j,k⟩ := rep z
    exact ⟨f,n,j.mp l,(k i (h i u)).mp w,fun t d c => g t d ((k t (h t d)).mpr c)⟩
  · rintro ⟨v,⟨x,_,u⟩,e,p⟩
    refine ⟨⟨x,u⟩,v,?_,?_⟩
    · intro z
      obtain ⟨y,m,t,k⟩ := rep z
      rw [t,e y m]
      exact ⟨fun ⟨i,d,c⟩ => ⟨i,d,(k i (h i d)).mpr c⟩,
             fun ⟨i,d,c⟩ => ⟨i,d,(k i (h i d)).mp c⟩⟩
    · intro i d
      obtain ⟨z,_,j,k,r⟩ := p i d
      exact ⟨z,j,k,r⟩

variable [DecidableEq K]
def runCheck (a : X → Bool) (b : K → X → Bool) (auth : List K → Bool)
    (panel : List X) (t : List K) : Bool :=
  auth t && (panel.any a && ((panel.all fun x => decide (a x = t.any (fun i => b i x))) &&
    t.all fun i => panel.any fun x => a x && (b i x &&
      t.all fun j => !b j x || decide (j = i))))

theorem check (a : X → Bool) (b : K → X → Bool) (auth : List K → Bool)
    (panel : List X) (t : List K) :
    runCheck a b auth panel t = true ↔ auth t = true ∧
    sample (fun x => a x = true) (fun i x => b i x = true) (sel t) panel := by
  have eq (x y : Bool) : x = y ↔ (x = true ↔ y = true) := by cases x <;> cases y <;> decide
  have imp (x : Bool) (i j : K) :
      (!x || decide (j = i)) = true ↔ (x = true → j = i) := by cases x <;> simp
  unfold runCheck sample unionOf sel
  simp only [Bool.and_eq_true,List.any_eq_true,List.all_eq_true,imp,decide_eq_true_eq]
  simp only [eq (a _) (List.any _ _),List.any_eq_true]

theorem complete (pool : List K) (panel : List X) (a : X → Bool) (b : K → X → Bool)
    (auth : List K → Bool) (ok : (K → Prop) → Prop)
    (authOK : ∀ t, auth t = true ↔ ok (sel t))
    (rep : representative (fun x => a x = true) (fun i x => b i x = true) pool panel)
    (s : K → Prop) :
    (∃ t ∈ gen pool (runCheck a b auth panel), sel t = s) ↔ sub s (sel pool) ∧
      link (fun x => a x = true) (fun i x => b i x = true) ok s := by
  apply generation
  intro t h
  rw [check,authOK,liftPanel _ _ _ _ _ rep _ h]
end Search26

#print axioms Search26.bounded
#print axioms Search26.allSelections
#print axioms Search26.generation
#print axioms Search26.liftPanel
#print axioms Search26.check
#print axioms Search26.complete
