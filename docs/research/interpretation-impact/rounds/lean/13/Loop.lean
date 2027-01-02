import Init
namespace Loop
variable {N : Type}
abbrev Region (N : Type) := N → Prop
abbrev Step (N : Type) := Region N → Region N
def Sub (x y : Region N) := ∀ j, x j → y j
def Mono (f : Step N) := ∀ x y, Sub x y → Sub (f x) (f y)
def mu (f : Step N) (j : N) := ∀ x, Sub (f x) x → x j
theorem least (f : Step N) (x : Region N) (h : Sub (f x) x) : Sub (mu f) x :=
  fun _ hj => hj x h
theorem fixed (f : Step N) (mf : Mono f) (j : N) : f (mu f) j ↔ mu f j := by
  have a : Sub (f (mu f)) (mu f) :=
    fun k hk x hx => hx k (mf _ _ (least f x hx) k hk)
  exact ⟨a j,least f _ (mf _ _ a) j⟩

structure Net (N : Type) where
  root : Region N
  edge : N → N → Prop

inductive Walk (g : Net N) (s : Region N) : Region N where
  | start (j : N) : g.root j → ¬s j → Walk g s j
  | push (i j : N) : Walk g s i → g.edge i j → ¬s j → Walk g s j

def agrees (s x y : Region N) := ∀ j, s j → (x j ↔ y j)
def cross (g : Net N) (f h : Step N) :=
  ∀ j, ¬g.root j → ∀ x y, (∀ i, g.edge i j → x i → y i) → f x j → h y j
def pair (g : Net N) (s : Region N) (f h : Step N) :=
  Mono f ∧ Mono h ∧ cross g f h ∧ cross g h f ∧ agrees s (mu f) (mu h)
def changed (f h : Step N) (j : N) := ¬ (mu f j ↔ mu h j)

theorem avoid {g : Net N} {s : Region N} {j : N} (p : Walk g s j) : ¬s j := by
  cases p with
  | start _ _ ns => exact ns
  | push _ _ _ _ ns => exact ns

-- Local agreement plus least fixed points prevents ungrounded circular changes.
theorem transfer (g : Net N) (s : Region N) (f h : Step N)
    (a : Mono f) (b : Mono h) (e : cross g f h)
    (ok : agrees s (mu f) (mu h)) (j : N) (blocked : ¬Walk g s j) :
    mu f j → mu h j := by
  let z : Region N := fun i => mu f i ∧ (Walk g s i ∨ mu h i)
  have closed : Sub (f z) z := by
    intro k hk
    have old := (fixed f a k).mp (a z _ (fun _ hz => hz.1) k hk)
    refine ⟨old, ?_⟩
    by_cases w : Walk g s k
    · exact .inl w
    right
    by_cases sk : s k
    · exact (ok k sk).mp old
    have nr : ¬g.root k := fun r => w (.start k r sk)
    apply (fixed h b k).mp
    apply e k nr z (mu h) _ hk
    intro i p q
    exact q.2.resolve_left (fun wi => w (.push i k wi p sk))
  exact fun v => (least f z closed j v).2.resolve_left blocked

theorem upper (g : Net N) (s : Region N) (f h : Step N) (ok : pair g s f h) :
    Sub (changed f h) (Walk g s) := by
  obtain ⟨a,b,c,d,e⟩ := ok
  intro j hj
  apply Classical.byContradiction
  intro missing
  exact hj ⟨transfer g s f h a b c e j missing,
    transfer g s h f b a d (fun i m => (e i m).symm) j missing⟩

def spread (g : Net N) (s : Region N) (injected : Prop) : Step N :=
  fun x j => ¬s j ∧ ((injected ∧ g.root j) ∨ ∃ i, g.edge i j ∧ x i)
theorem spreadMono (g : Net N) (s : Region N) (p : Prop) : Mono (spread g s p) := by
  rintro x y le j ⟨t,z|⟨i,u,v⟩⟩
  · exact ⟨t,.inl z⟩
  · exact ⟨t,.inr ⟨i,u,le i v⟩⟩
theorem spreadCross (g : Net N) (s : Region N) (p q : Prop) :
    cross g (spread g s p) (spread g s q) := by
  rintro j nr x y le ⟨t,⟨_,r⟩|⟨i,u,v⟩⟩
  · exact False.elim (nr r)
  · exact ⟨t,.inr ⟨i,u,le i u v⟩⟩
theorem noRoot (g : Net N) (s : Region N) (j : N) : ¬mu (spread g s False) j := by
  intro h
  exact h (fun _ => False) (by simp [Sub,spread])
theorem reachable (g : Net N) (s : Region N) (j : N) :
    mu (spread g s True) j ↔ Walk g s j := by
  constructor
  · apply least _ (Walk g s)
    rintro k ⟨t,⟨_,r⟩|⟨i,u,v⟩⟩
    · exact .start k r t
    · exact .push i k v u t
  · intro w x closed
    induction w with
    | start k r t => exact closed k ⟨t,.inl ⟨trivial,r⟩⟩
    | push i k _ u t ih => exact closed k ⟨t,.inr ⟨i,u,ih⟩⟩

theorem witness (g : Net N) (s : Region N) :
    pair g s (spread g s False) (spread g s True) ∧
    ∀ j, Walk g s j → changed (spread g s False) (spread g s True) j := by
  constructor
  · refine ⟨spreadMono g s False,spreadMono g s True,spreadCross g s False True,spreadCross g s True False,?_⟩
    exact fun j sj => ⟨fun h => False.elim (noRoot g s j h),
      fun h => False.elim (avoid ((reachable g s j).mp h) sj)⟩
  · exact fun j w same => noRoot g s j (same.mpr ((reachable g s j).mpr w))

theorem leastScope (g : Net N) (s t : Region N) :
    (∀ f h, pair g s f h → Sub (changed f h) t) ↔ Sub (Walk g s) t := by
  constructor
  · exact fun ok j w => ok _ _ (witness g s).1 j ((witness g s).2 j w)
  · exact fun le f h ok j c => le j (upper g s f h ok j c)
theorem cut (g : Net N) (s goals : Region N) :
    (∀ f h, pair g s f h → agrees goals (mu f) (mu h)) ↔
      ∀ j, goals j → ¬Walk g s j := by
  constructor
  · exact fun ok j gj w => (witness g s).2 j w (ok _ _ (witness g s).1 j gj)
  · intro stop f h ok j gj
    exact Classical.byContradiction (fun c => stop j gj (upper g s f h ok j c))
end Loop

#print axioms Loop.least
#print axioms Loop.fixed
#print axioms Loop.avoid
#print axioms Loop.transfer
#print axioms Loop.upper
#print axioms Loop.spreadMono
#print axioms Loop.spreadCross
#print axioms Loop.noRoot
#print axioms Loop.reachable
#print axioms Loop.witness
#print axioms Loop.leastScope
#print axioms Loop.cut
