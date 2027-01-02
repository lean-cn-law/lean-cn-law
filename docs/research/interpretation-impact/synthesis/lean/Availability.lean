import S4Master

/- Known erasure signals, priced at the document level. One latent loss
   mask is shared by the whole row. It is not disclosed before choosing
   the next file. Failure of a source may affect several files, and a
   file may have several dependencies. No probabilistic independence. -/
namespace S4Loss
open S4Menu Pool52
variable {W Q R A I : Type} (read : W → Q → R) (out : W → A)
    (dep : I → Q → Bool) (xs : List W) (masks : List (List I))

def expand := xs.flatMap fun w => masks.map fun u => (w,u)
def off (us : List I) (q : Q) := us.any (fun i => dep i q)
def masked (w : W × List I) (q : Q) :=
  if off dep w.2 q then none else some (read w.1 q)
def stable (s : List Q) :=
  ∀ us ∈ masks, ∀ x ∈ xs, ∀ z ∈ xs,
    (∀ q ∈ s, off dep us q = false → read x q = read z q) → out x = out z

theorem mem (w : W × List I) :
    w ∈ expand xs masks ↔ w.1 ∈ xs ∧ w.2 ∈ masks := by
  rcases w with ⟨x,u⟩
  simp [expand]

theorem sameObjective (s : List Q) :
    batch (masked read dep) (fun w => out w.1) (expand xs masks) s ↔
      stable read out dep xs masks s := by
  rw [all_iff]
  constructor
  · intro test u m x a z b same
    apply test (x,u) ((mem ..).mpr ⟨a,m⟩) (z,u) ((mem ..).mpr ⟨b,m⟩)
    intro q l
    cases e : off dep u q with
    | true => simp [masked,e]
    | false => simp [masked,e,same q l e]
  · intro safe x h z g same
    obtain ⟨a,m⟩ := (mem ..).mp h
    obtain ⟨b,_⟩ := (mem ..).mp g
    apply safe x.2 m x.1 a z.1 b
    intro q l ok
    have e := same q l
    cases y : off dep z.2 q <;> simp [masked,ok,y] at e
    exact e

def covers (menu : List Q) (k : Nat) :=
  (∀ us ∈ masks, us.length ≤ k) ∧
  ∀ v : List I, v.length ≤ k → ∃ u ∈ masks,
    ∀ q ∈ menu, off dep v q = true → off dep u q = true

theorem off_iff (us : List I) (q : Q) :
    off dep us q = false ↔ ¬ Groups48.hit (fun i j => dep i j = true) us q := by
  simp [off,Groups48.hit,List.any_eq_false]

-- The table need only dominate every admissible loss mask on this menu.
-- Redundant masks can be dropped, but an empty scenario list cannot pass.
theorem transfer {H : Type} (ans : W → H → Prop) (menu s : List Q)
    (sub : s ⊆ menu) (k : Nat) (c : covers dep masks menu k) :
    batch (masked read dep) (fun w => ans w.1) (expand xs masks) s ↔
    Groups48.withErasures (fun x => x ∈ xs) ans read (fun q => q ∈ s)
      (fun i q => dep i q = true) k := by
  rw [sameObjective]
  constructor
  · intro a v ok x z dx dz e
    obtain ⟨u,m,h⟩ := c.2 _ ok
    apply a u m x dx z dz
    intro q i none
    apply e q i
    apply (off_iff ..).mp
    exact Bool.eq_false_iff.mpr (fun bad => Bool.eq_false_iff.mp none (h q (sub i) bad))
  · intro a u m x dx z dz eq
    exact a u (c.1 _ m) x z dx dz (fun q i h => eq q i ((off_iff ..).mpr h))

theorem correction {H : Type} (ans : W → H → Prop) (menu s : List Q)
    (sub : s ⊆ menu) (k : Nat) (c : covers dep masks menu (2*k)) :
    batch (masked read dep) (fun w => ans w.1) (expand xs masks) s ↔
    Groups48.robust (fun x => x ∈ xs) ans read (fun q => q ∈ s)
      (fun i q => dep i q = true) k :=
  (transfer read dep xs masks ans menu s sub _ c).trans (Groups48.twice ..).symm

theorem costTransfer (menu : List Q) (price : Q → Nat) (s : List Q) :
    costed (masked read dep) (fun w => out w.1) price menu (expand xs masks)
        (fun _ => true) s ↔
    s ⊆ menu ∧ stable read out dep xs masks s ∧
      ∀ t : List Q, t ⊆ menu → stable read out dep xs masks t →
         total price s ≤ total price t := by
  change (s ⊆ menu ∧ batch (masked read dep) (fun w => out w.1) (expand xs masks) s ∧
    ∀ t : List Q, t ⊆ menu → batch (masked read dep) (fun w => out w.1)
       (expand xs masks) t → _) ↔ _
  simp only [sameObjective]

theorem minimum [DecidableEq R] [DecidableEq A] (menu : List Q) (price : Q → Nat)
    {s : List Q} (h : select (masked read dep) (fun w => out w.1) price menu
      (expand xs masks) (fun _ => true) = some s) :
    s ⊆ menu ∧ stable read out dep xs masks s ∧
      ∀ t : List Q, t ⊆ menu → stable read out dep xs masks t →
       total price s ≤ total price t :=
  (costTransfer ..).mp (select_minimum _ _ _ _ _ _ h)

-- One honest answer exposes a complete report. A missing file and a
-- truthful negative are different outputs, including when both are partial.
theorem nesting (q : Q) (a b : W × List I) (x : R) (lost : off dep a.2 q = true)
    (ok : off dep b.2 q = false) (v : read b.1 q = x) :
    masked read dep a q = none ∧ masked read dep b q = some x ∧
      masked read dep a q ≠ masked read dep b q := by simp [masked,lost,ok,v]

end S4Loss
