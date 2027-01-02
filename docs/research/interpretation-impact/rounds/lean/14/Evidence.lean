namespace Evidence
open Loop Negative Restart
variable {N : Type}

-- An interface audit must cover each changed producer and each two-run loss of a result.
def clash (g h : Step N) (j : N) (x y : Region N) := h y j ∧ ¬g x j
def certified (n : Net N) (g h : Step N) :=
  ∀ j x y, clash g h j x y → n.root j ∨ ∃ i, n.edge i j ∧ x i ∧ ¬y i
theorem auditIff (n : Net N) (g h : Step N) :
    certified n g h ↔ revCross n g h := by
  constructor
  · intro p j nr x y e v
    apply Classical.byContradiction
    intro no
    obtain (r | ⟨i,pij,a,b⟩) := p j x y ⟨v,no⟩
    · exact nr r
    · exact b (e i pij a)
  · intro p j x y k
    apply Classical.byContradiction
    intro no
    apply k.2
    apply p j (fun r => no (.inl r)) x y _ k.1
    intro i ij a
    exact Classical.byContradiction (fun b => no (.inr ⟨i,ij,a,b⟩))

-- Every unaccounted producer becomes a root, even if it has no recorded incoming edge.
def quarantine (n : Net N) (bad : Region N) : Net N :=
  ⟨fun j => n.root j ∨ bad j,n.edge⟩
def checked (n : Net N) (bad : Region N) (g h : Step N) :=
  ∀ j, ¬bad j → ∀ x y, clash g h j x y → n.root j ∨ ∃ i, n.edge i j ∧ x i ∧ ¬y i
theorem recover (n : Net N) (bad : Region N) (g h : Step N)
    (ok : checked n bad g h) : revCross (quarantine n bad) g h := by
  refine (auditIff (quarantine n bad) g h).mp ?_
  intro j x y a
  by_cases b : bad j
  · exact .inl (.inr b)
  · exact (ok j b x y a).imp_left Or.inl
theorem safe (n : Net N) (bad : Region N) (g h : Step N)
    (a : Anti g) (b : Anti h) (p : checked n bad g h) (q : checked n bad h g) :
    let u := zone (quarantine n bad) (fun _ => False)
    rebuild u (lower g) (square h) = lower h ∧
    fill (halo (quarantine n bad) u) (higher g)
      (fun j => h (rebuild u (lower g) (square h)) j.val) = higher h := by
  have v : valid (quarantine n bad) (fun _ => False) g h :=
    ⟨a,b,recover n bad g h p,recover n bad h g q,fun _ no => False.elim no⟩
  exact ⟨lowerLocal _ _ _ _ v _ (fun _ t => t),upperLocal _ _ _ _ v _ (fun _ t => t)⟩

-- A module count may be right and still hide a missing edge.
def tiny (seed : Prop) : Step Bool := fun x j => if j then ¬x false else seed
def hole : Net Bool := ⟨fun j => j = false,fun _ _ => False⟩
theorem tinyAnti (p : Prop) : Anti (tiny p) := by
  intro x y le j t
  cases j
  · exact t
  · exact fun a => t (le false a)
theorem unseen : ¬revCross hole (tiny False) (tiny True) := by
  intro k
  have t := k true (by simp [hole]) (fun _ => True) (fun _ => False)
    (fun _ e => False.elim e) (by simp [tiny])
  exact t trivial
theorem faultySkip : ¬zone hole (fun _ => False) true ∧
    lower (tiny False) true ∧ ¬lower (tiny True) true := by
  refine ⟨?_,?_,?_⟩
  · intro w
    cases w with
    | start _ r _ => simp [twiceNet,hole] at r
    | push _ _ _ e _ => simp [twiceNet,hole] at e
  · exact (fixed _ (sqMono _ (tinyAnti False)) true).mp (by simp [square,tiny])
  · intro t
    have z := (fixed _ (sqMono _ (tinyAnti True)) true).mpr t
    simp [square,tiny] at z
end Evidence

#print axioms Evidence.auditIff
#print axioms Evidence.recover
#print axioms Evidence.safe
#print axioms Evidence.tinyAnti
#print axioms Evidence.unseen
#print axioms Evidence.faultySkip
