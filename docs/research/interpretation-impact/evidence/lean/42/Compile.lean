import Envelope
namespace Source42
open Env41
inductive F (X : Type) where
  | atom (x : X)
  | neg (p : F X)
  | either (p q : F X)
  deriving Repr, DecidableEq
variable {X : Type}
def both (a b : F X) : F X := .neg (.either (.neg a) (.neg b))
def entails (a b : F X) : F X := .either (.neg a) b
def equal (a b : F X) := both (entails a b) (entails b a)
def except (a b : F X) := both a (.neg b)
def eval (t : X → Bool) : F X → Bool
  | .atom x => t x
  | .neg a => !(eval t a)
  | .either a b => eval t a || eval t b

theorem conjunction (t : X → Bool) (a b : F X) :
    eval t (both a b) = (eval t a && eval t b) := by
  simp only [both,eval]
  cases eval t a <;> cases eval t b <;> rfl
theorem biconditional (t : X → Bool) (a b : F X) :
    eval t (equal a b) = true ↔ eval t a = eval t b := by
  simp only [equal,conjunction,entails,eval]
  cases eval t a <;> cases eval t b <;> decide

abbrev Lit (X : Type) := X × Bool
abbrev Term (X : Type) := List (Lit X)
def product (u v : List (Term X)) := u.flatMap fun p => v.map fun q => p ++ q
def cubes : F X → Bool → List (Term X)
  | .atom x, b => [[(x,b)]]
  | .neg p, b => cubes p (!b)
  | .either p q, true => cubes p true ++ cubes q true
  | .either p q, false => product (cubes p false) (cubes q false)
def hit (t : X → Bool) (ss : List (Term X)) :=
  ∃ p ∈ ss, ∀ l ∈ p, t l.1 = l.2

theorem productSpec (t : X → Bool) (u v : List (Term X)) :
    hit t (product u v) ↔ hit t u ∧ hit t v := by
  unfold hit product
  constructor
  · rintro ⟨pq,m,h⟩
    obtain ⟨p,hp,k⟩ := List.mem_flatMap.mp m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp k
    exact ⟨⟨p,hp,fun l a => h l (List.mem_append.mpr (.inl a))⟩,
      ⟨q,hq,fun l a => h l (List.mem_append.mpr (.inr a))⟩⟩
  · rintro ⟨⟨p,hp,g⟩,q,hq,f⟩
    exact ⟨p++q,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,
      fun l a => (List.mem_append.mp a).elim (g l) (f l)⟩
theorem sumSpec (t : X → Bool) (u v : List (Term X)) :
    hit t (u ++ v) ↔ hit t u ∨ hit t v := by
  constructor
  · rintro ⟨x,m,h⟩
    exact (List.mem_append.mp m).elim (fun k => .inl ⟨x,k,h⟩) (fun k => .inr ⟨x,k,h⟩)
  · rintro (⟨x,m,h⟩|⟨x,m,h⟩)
    · exact ⟨x,List.mem_append.mpr (.inl m),h⟩
    · exact ⟨x,List.mem_append.mpr (.inr m),h⟩
theorem generate (t : X → Bool) (a : F X) (v : Bool) :
    hit t (cubes a v) ↔ eval t a = v := by
  induction a generalizing v with
  | atom x =>
    simp only [cubes, hit, List.mem_singleton, exists_eq_left, forall_eq, eval]
  | neg p ih =>
    rw [cubes,ih,eval]
    cases eval t p <;> cases v <;> decide
  | either p q lp lq =>
    cases v
    · rw [cubes,productSpec,lp,lq,eval]
      cases eval t p <;> cases eval t q <;> decide
    · rw [cubes,sumSpec,lp,lq,eval]
      cases eval t p <;> cases eval t q <;> decide

abbrev Node (X : Type) := Option (Lit X)
def forbidden (f : F X) (p : Node X → Prop) :=
  (∃ x, p (some (x,true)) ∧ p (some (x,false))) ∨
    ∃ c ∈ cubes f false, ∀ l ∈ c, p (some l)
def book (f : F X) : Book (Node X) X :=
  ⟨fun _ => False,fun p n => n = none ∧ forbidden f p,
    fun n => n ≠ none,fun x n => ∃ b, n = some (x,b)⟩
def lift (t : X → Bool) : Node X → Prop
  | none => False
  | some (x,b) => t x = b

theorem sound (f : F X) (t : X → Bool) (ok : eval t f = true) :
    fits (book f) (lift t) := by
  refine ⟨fun _ h => h.elim,?_,?_,fun x => ⟨some (x,t x),⟨_,rfl⟩,rfl⟩⟩
  · rintro p z ⟨rfl,h⟩ inc
    rcases h with ⟨x,a,b⟩|⟨c,m,h⟩
    · have h1 : t x = true := inc _ a
      have h2 : t x = false := inc _ b
      exact Bool.false_ne_true (h2.symm.trans h1)
    · have no := (generate t f false).mp ⟨c,m,fun l hl => inc _ (h l hl)⟩
      exact Bool.false_ne_true (no.symm.trans ok)
  · rintro (_|l) h
    · exact h.elim
    · exact nofun

theorem reflect (f : F X) (s : Node X → Prop) (m : fits (book f) s) :
    ∃ t, eval t f = true ∧ ∀ n, s n ↔ lift t n := by
  have ban : ¬s none := fun h => m.2.2.1 _ h rfl
  have uniq (x : X) (a b : Bool) (u : s (some (x,a))) (v : s (some (x,b))) : a = b := by
    cases a <;> cases b
    · rfl
    · exact (ban (m.2.1 s none ⟨rfl,.inl ⟨x,v,u⟩⟩ (fun _ i => i))).elim
    · exact (ban (m.2.1 s none ⟨rfl,.inl ⟨x,u,v⟩⟩ (fun _ i => i))).elim
    · rfl
  have pick (x : X) : ∃ v, s (some (x,v)) := by
    obtain ⟨_,⟨v,rfl⟩,h⟩ := m.2.2.2 x
    exact ⟨v,h⟩
  let t := fun x => Classical.choose (pick x)
  have chosen (x : X) : s (some (x,t x)) := Classical.choose_spec (pick x)
  have same (n) : s n ↔ lift t n := by
    cases n with
    | none => exact ⟨fun h => ban h,fun h => h.elim⟩
    | some l =>
      obtain ⟨x,v⟩ := l
      change s (some (x,v)) ↔ t x = v
      exact ⟨uniq x _ _ (chosen x),fun h => h ▸ chosen x⟩
  refine ⟨t,?_,same⟩
  cases h : eval t f with
  | true => rfl
  | false =>
    obtain ⟨c,a,b⟩ := (generate t f false).mpr h
    exact (ban (m.2.1 s none ⟨rfl,.inr ⟨c,a,fun l k => (same _).mpr (b l k)⟩⟩
      (fun _ v => v))).elim

def reports (r : X → Prop) : Node X → Prop
  | some (x,true) => r x
  | _ => True
theorem precise (f : F X) (r : X → Prop) :
    uniform (book f) (reports r) ↔
    ∀ t, eval t f = true → ∀ x, t x = true → r x := by
  constructor
  · exact fun g t e x h => g _ (sound f t e) (some (x,true)) h
  · intro h s m n a
    obtain ⟨t,k,b⟩ := reflect f s m
    cases n with
    | none => trivial
    | some p =>
      obtain ⟨x,v⟩ := p
      cases v
      · trivial
      · exact h _ k x ((b _).mp a)
theorem consistent (f : F X) : feasible (book f) ↔ ∃ t, eval t f = true := by
  constructor
  · rintro ⟨s,m⟩
    obtain ⟨t,h,_⟩ := reflect f s m
    exact ⟨t,h⟩
  · rintro ⟨t,h⟩
    exact ⟨_,sound _ _ h⟩
end Source42

#print axioms Source42.conjunction
#print axioms Source42.biconditional
#print axioms Source42.productSpec
#print axioms Source42.sumSpec
#print axioms Source42.generate
#print axioms Source42.sound
#print axioms Source42.reflect
#print axioms Source42.precise
#print axioms Source42.consistent
