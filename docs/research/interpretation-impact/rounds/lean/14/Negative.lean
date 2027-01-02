namespace Negative
open Loop Restart
variable {N : Type}

def Anti (g : Step N) := ∀ x y, Sub x y → Sub (g y) (g x)
def reduct (r : Region N → Step N) : Step N := fun x => mu (r x)
theorem mixedAnti (r : Region N → Step N) (pos : ∀ x, Mono (r x))
    (neg : ∀ x y, Sub x y → ∀ z, Sub (r y z) (r x z)) : Anti (reduct r) := by
  intro x y le
  apply least
  exact fun j v => (fixed _ (pos x) j).mp (neg x y le _ j v)

def square (g : Step N) : Step N := fun x => g (g x)
def lower (g : Step N) := mu (square g)
def higher (g : Step N) := g (lower g)
def Stable (g : Step N) (x : Region N) := g x = x
theorem sqMono (g : Step N) (a : Anti g) : Mono (square g) :=
  fun x y le => a _ _ (a x y le)
theorem alternation (g : Step N) (a : Anti g) : g (higher g) = lower g :=
  funext fun j => propext (fixed _ (sqMono g a) j)
theorem ordered (g : Step N) (a : Anti g) : Sub (lower g) (higher g) := by
  apply least
  unfold square
  rw [alternation g a]
  exact fun _ h => h
theorem bounds (g : Step N) (a : Anti g) (x : Region N) (hx : Stable g x) :
    Sub (lower g) x ∧ Sub x (higher g) := by
  unfold Stable at hx
  have b : Sub (lower g) x := by
    apply least
    unfold square
    rw [hx,hx]
    exact fun _ h => h
  have c := a _ _ b
  rw [hx] at c
  exact ⟨b,c⟩
theorem collapse (g : Step N) (a : Anti g) (h : higher g = lower g) :
    Stable g (lower g) ∧ ∀ x, Stable g x → x = lower g := by
  refine ⟨h,?_⟩
  intro x hx
  obtain ⟨p,q⟩ := bounds g a x hx
  rw [h] at q
  exact funext fun j => propext ⟨q j,p j⟩

-- Edges refer to the full negative reduct, including any positive closure.
def revCross (n : Net N) (g h : Step N) :=
  ∀ j, ¬n.root j → ∀ x y, (∀ i, n.edge i j → x i → y i) → h y j → g x j
def twiceNet (n : Net N) : Net N where
  root j := n.root j ∨ ∃ i, n.root i ∧ n.edge i j
  edge k j := ∃ i, n.edge k i ∧ n.edge i j
theorem sqCross (n : Net N) (g h : Step N) (p : revCross n g h) (q : revCross n h g) :
    cross (twiceNet n) (square g) (square h) := by
  intro j r x y e v
  apply q j (fun z => r (.inl z)) (h y) (g x) _ v
  intro i ij
  exact p i (fun z => r (.inr ⟨i,z,ij⟩)) x y (fun k ki => e k ⟨i,ki,ij⟩)
def valid (n : Net N) (s : Region N) (g h : Step N) :=
  Anti g ∧ Anti h ∧ revCross n g h ∧ revCross n h g ∧ agrees s (lower g) (lower h)
def zone (n : Net N) (s : Region N) := Walk (twiceNet n) s
theorem lowerLocal (n : Net N) (s : Region N) (g h : Step N)
    (ok : valid n s g h) (u : Region N) (cover : Sub (zone n s) u) :
    rebuild u (lower g) (square h) = lower h := by
  obtain ⟨a,b,c,d,e⟩ := ok
  have inc := upper (twiceNet n) s (square g) (square h)
    ⟨sqMono g a,sqMono h b,sqCross n g h c d,sqCross n h g d c,e⟩
  apply funext
  intro j
  apply propext
  apply (exactRebuild u (lower g) (square h) (sqMono h b)).mpr _ j
  intro i outside
  exact Classical.byContradiction (fun bad => outside (cover i (inc i bad)))
def halo (n : Net N) (u : Region N) : Region N :=
  fun j => n.root j ∨ ∃ i, u i ∧ n.edge i j
theorem upperLocal (n : Net N) (s : Region N) (g h : Step N)
    (ok : valid n s g h) (u : Region N) (cover : Sub (zone n s) u) :
    fill (halo n u) (higher g)
      (fun j => h (rebuild u (lower g) (square h)) j.val) = higher h := by
  rw [lowerLocal n s g h ok u cover]
  obtain ⟨a,b,c,d,e⟩ := ok
  have inc := upper (twiceNet n) s (square g) (square h)
    ⟨sqMono g a,sqMono h b,sqCross n g h c d,sqCross n h g d c,e⟩
  funext j
  by_cases t : halo n u j
  · simp [fill,t,higher]
  · have nr : ¬n.root j := fun r => t (.inl r)
    have eq : ∀ i, n.edge i j → (lower g i ↔ lower h i) :=
      fun i ij => Classical.byContradiction (fun bad => t (.inr ⟨i,cover i (inc i bad),ij⟩))
    simp only [fill,dite_eq_right t]
    exact propext ⟨d j nr _ _ (fun i ij => (eq i ij).mpr),
      c j nr _ _ (fun i ij => (eq i ij).mp)⟩

def odd : Step Unit := fun x _ => ¬x ()
theorem oddAnti : Anti odd := fun _ _ le _ a b => a (le () b)
theorem oddEmpty : ¬∃ x, Stable odd x := by
  rintro ⟨x,h⟩
  have a : (¬x ()) = x () := congrFun h ()
  have b : ¬x () := fun t => (a.symm ▸ t : ¬x ()) t
  exact b (a ▸ b)
def even : Step Bool := fun x j => ¬x (!j)
theorem evenAnti : Anti even := fun _ _ le j a b => a (le (!j) b)
theorem evenTwo : ∀ k : Bool, Stable even (fun j => j = k) := by
  intro k
  unfold Stable
  funext j
  cases k <;> cases j <;> simp [even]
end Negative

#print axioms Negative.mixedAnti
#print axioms Negative.sqMono
#print axioms Negative.alternation
#print axioms Negative.ordered
#print axioms Negative.bounds
#print axioms Negative.collapse
#print axioms Negative.sqCross
#print axioms Negative.lowerLocal
#print axioms Negative.upperLocal
#print axioms Negative.oddAnti
#print axioms Negative.oddEmpty
#print axioms Negative.evenAnti
#print axioms Negative.evenTwo
