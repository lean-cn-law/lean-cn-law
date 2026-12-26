namespace Compile33
open Atom28 Core33
variable {K : Type}
abbrev Cube (K : Type) := List (K × Bool)
abbrev Family (K : Type) := List (Cube K)
def fits (x : K → Bool) (v : K × Bool) := x v.1 == v.2
def matchesAll (x : K → Bool) (s : Cube K) := ∀ v ∈ s, fits x v = true
def accepts (x : K → Bool) (A : Family K) := ∃ s ∈ A, matchesAll x s
def combine (A B : Family K) := A.flatMap fun s => B.map fun t => s ++ t
theorem either (x : K → Bool) (A B : Family K) :
    accepts x (A ++ B) ↔ accepts x A ∨ accepts x B := by
  constructor
  · rintro ⟨s,m,k⟩
    exact (List.mem_append.mp m).elim (fun h => .inl ⟨s,h,k⟩) (fun h => .inr ⟨s,h,k⟩)
  · rintro (⟨s,m,k⟩|⟨s,m,k⟩)
    · exact ⟨s,List.mem_append_left _ m,k⟩
    · exact ⟨s,List.mem_append_right _ m,k⟩
theorem joint (x : K → Bool) (A B : Family K) :
    accepts x (combine A B) ↔ accepts x A ∧ accepts x B := by
  constructor
  · rintro ⟨u,m,h⟩
    obtain ⟨s,p,k⟩ := List.mem_flatMap.mp m
    obtain ⟨t,q,rfl⟩ := List.mem_map.mp k
    exact ⟨⟨s,p,fun v mv => h v (List.mem_append_left _ mv)⟩,
      ⟨t,q,fun v mv => h v (List.mem_append_right _ mv)⟩⟩
  · rintro ⟨⟨s,p,h⟩,⟨t,q,k⟩⟩
    exact ⟨s++t,List.mem_flatMap.mpr ⟨s,p,List.mem_map.mpr ⟨t,q,rfl⟩⟩,
      fun i m => (List.mem_append.mp m).elim (h i) (k i)⟩

def emit : Expr K → Bool → Family K
  | .atom k,b => [[(k,b)]]
  | .neg e,b => emit e (!b)
  | .conj l r,true => combine (emit l true) (emit r true)
  | .conj l r,false => emit l false ++ emit r false
  | .alt l r,true => emit l true ++ emit r true
  | .alt l r,false => combine (emit l false) (emit r false)
theorem exact (x : K → Bool) (e : Expr K) (b : Bool) :
    accepts x (emit e b) ↔ eval x e = b := by
  induction e generalizing b with
  | atom k =>
    rw [emit,eval]
    constructor
    · rintro ⟨s,m,k'⟩
      cases List.mem_singleton.mp m
      exact beq_iff_eq.mp (k' _ (List.mem_singleton_self _))
    · intro h
      refine ⟨_,List.mem_singleton_self _,?_⟩
      intro i m
      rw [List.mem_singleton.mp m]
      exact beq_iff_eq.mpr h
  | neg a ih =>
    rw [emit,ih,eval]
    cases eval x a <;> cases b <;> decide
  | conj l r il ir =>
    cases b
    · rw [emit,either,il,ir,eval]
      cases eval x l <;> cases eval x r <;> decide
    · rw [emit,joint,il,ir,eval]
      cases eval x l <;> cases eval x r <;> decide
  | alt l r il ir =>
    cases b
    · rw [emit,joint,il,ir,eval]
      cases eval x l <;> cases eval x r <;> decide
    · rw [emit,either,il,ir,eval]
      cases eval x l <;> cases eval x r <;> decide
def bans (rules : List (Expr K)) := rules.flatMap fun r => emit r false
theorem bansExact (x : K → Bool) (rules : List (Expr K)) :
    accepts x (bans rules) ↔ ¬∀ e ∈ rules, eval x e = true := by
  constructor
  · rintro ⟨s,m,h⟩ a
    obtain ⟨e,k,l⟩ := List.mem_flatMap.mp m
    have t := (exact x e false).mp ⟨s,l,h⟩
    exact Bool.noConfusion (t.symm.trans (a e k))
  · intro no
    obtain ⟨e,w⟩ := Classical.not_forall.mp no
    have m : e ∈ rules := Classical.byContradiction fun n => w fun h => (n h).elim
    have k : eval x e = false := Bool.eq_false_iff.mpr (fun p => w fun _ => p)
    obtain ⟨s,p,q⟩ := (exact x e false).mpr k
    exact ⟨s,List.mem_flatMap.mpr ⟨e,m,p⟩,q⟩

def worlds (U : List (K → Bool)) (rules : List (Expr K)) :=
  U.filter fun x => rules.all fun e => eval x e
theorem visible (U : List (K → Bool)) (rules : List (Expr K)) (x : K → Bool) :
    x ∈ worlds U rules ↔ x ∈ U ∧ ¬ accepts x (bans rules) := by
  simp [worlds,bansExact]
def compatible (U : List (K → Bool)) (rs : List (Expr K)) (s : Cube K) :=
  ∃ x ∈ U, (∀ e ∈ rs, eval x e = true) ∧ matchesAll x s
theorem closedLoop (U : List (K → Bool)) (rs : List (Expr K)) (pool s : Cube K)
    (sub : s.Sublist pool) :
    (¬compatible U rs s) ↔
      ∃ t ∈ generate (check (worlds U rs) fits) pool, t.Sublist s := by
  rw [← exactCover _ _ _ (checkExact (worlds U rs) fits) _ _ sub]
  simp [Bad,Possible,worlds,compatible,matchesAll,and_assoc]
theorem external (U : List (K → Bool)) (rs : List (Expr K)) (pool s : Cube K)
    (sub : s.Sublist pool) (E : (K → Bool) → Prop)
    (sound : ∀ x, E x → x ∈ U ∧ ∀ e ∈ rs, eval x e = true)
    (complete : ∀ x ∈ U, (∀ e ∈ rs, eval x e = true) → E x) :
    (¬∃ x, E x ∧ matchesAll x s) ↔
      ∃ t ∈ generate (check (worlds U rs) fits) pool, t.Sublist s := by
  rw [←closedLoop _ _ _ _ sub]
  exact ⟨fun no ⟨x,m,k,a⟩ => no ⟨x,complete x m k,a⟩,
    fun no ⟨x,e,a⟩ => no ⟨x,(sound x e).1,(sound x e).2,a⟩⟩
def testRules : List (Expr Bool) :=
  [.alt (.neg (.atom false)) (.atom true),.alt (.atom false) (.atom true)]
theorem hiddenReject : (¬∃ x : Bool → Bool, (∀ e ∈ testRules, eval x e = true) ∧ x true = false) ∧
    (∀ s ∈ bans testRules, ¬s.Sublist [(true,false)]) := by
  constructor
  · rintro ⟨x,h,t⟩
    have p := h (.alt (.neg (.atom false)) (.atom true)) (by simp [testRules])
    have q := h (.alt (.atom false) (.atom true)) (by simp [testRules])
    cases a : x false <;> simp [eval,a,t] at p q
  · intro s m inc
    have le := inc.length_le
    simp [bans,testRules,emit,combine] at m
    rcases m with rfl|rfl <;> simp at le

theorem envelopeSafe (U : List (K → Bool)) (rs : List (Expr K)) (pool s : Cube K)
    (sub : s.Sublist pool) (E : (K → Bool) → Prop)
    (covers : ∀ x, E x → x ∈ U ∧ ∀ e ∈ rs, eval x e = true)
    (cert : ∃ t ∈ generate (check (worlds U rs) fits) pool, t.Sublist s) :
    ¬∃ x, E x ∧ matchesAll x s :=
  fun ⟨x,e,a⟩ => (closedLoop U rs pool s sub).mpr cert ⟨x,(covers x e).1,(covers x e).2,a⟩
end Compile33

#print axioms Compile33.either
#print axioms Compile33.joint
#print axioms Compile33.exact
#print axioms Compile33.bansExact
#print axioms Compile33.visible
#print axioms Compile33.closedLoop
#print axioms Compile33.external
#print axioms Compile33.hiddenReject
#print axioms Compile33.envelopeSafe
