namespace Audit
open Loop
variable {N V Y : Type}
def supports (a : (N → V) → Y) (seen : Region N) :=
  ∀ x y, (∀ i, seen i → x i = y i) → a x = a y
def pivotal (a : (N → V) → Y) (i : N) :=
  ∃ x y, (∀ j, j ≠ i → x j = y j) ∧ a x ≠ a y

-- Arbitrary values on a full product. Rectangularity is essential.
theorem splice (a : (N → V) → Y) (xs : List N)
    (x y : N → V) (same : ∀ i, pivotal a i → x i = y i)
    (others : ∀ i, i ∉ xs → x i = y i) : a x = a y := by
  classical
  induction xs generalizing x with
  | nil => exact congrArg a (funext fun i => others i (by simp))
  | cons j js ih =>
    let z := fun i => if i = j then y i else x i
    have one : a x = a z := by
      by_cases e : x j = y j
      · apply congrArg a
        funext i
        by_cases ij : i = j
        · subst i; simp [z,e]
        · simp [z,ij]
      · apply Classical.byContradiction
        intro ne
        exact e (same j ⟨x,z,fun i h => by simp [z,h],ne⟩)
    apply one.trans
    apply ih
    · intro i p
      simp [z,same i p]
    · intro i free
      by_cases ij : i = j
      · simp [z,ij]
      · simp [z,ij,others i (by simp [free,ij])]

theorem exactInputs (a : (N → V) → Y) (xs : List N) (cover : ∀ i, i ∈ xs)
    (seen : Region N) : supports a seen ↔ Sub (pivotal a) seen := by
  constructor
  · rintro ok i ⟨x,y,only,ne⟩
    apply Classical.byContradiction
    intro lost
    exact ne (ok x y (fun j sj => only j (by intro eq; subst j; contradiction)))
  · intro all x y same
    exact splice a xs x y (fun j h => same j (all j h)) (fun j free => False.elim (free (cover j)))

-- Baseline and revised steps must agree away from roots, after wiring.
theorem bridge (g : Net N) (f h : Step N) (mh : Mono h)
    (localF : ∀ j, ¬g.root j → supports (fun x => f x j) (fun i => g.edge i j))
    (sync : ∀ j, ¬g.root j → ∀ x, f x j ↔ h x j) : cross g f h := by
  intro j nr x y lower fx
  let z := fun i => x i ∧ y i
  have eq : f x j = f z j := localF j nr x z (by
    intro i p
    exact propext ⟨fun a => ⟨a,lower i p a⟩,fun b => b.1⟩)
  exact mh z y (fun _ zt => zt.2) j ((sync j nr z).mp (eq ▸ fx))

def smaller (a b : Net N) :=
  Sub a.root b.root ∧ ∀ i j, a.edge i j → b.edge i j
theorem liftPath (a b : Net N) (s : Region N) (le : smaller a b) :
    Sub (Walk a s) (Walk b s) := by
  intro j p
  induction p with
  | start k r t => exact .start k (le.1 k r) t
  | push i k _ e t ih => exact .push i k ih (le.2 i k e) t

def closed (real : Net N) (s t : Region N) :=
  (∀ j, real.root j → ¬s j → t j) ∧
  ∀ i j, t i → real.edge i j → ¬s j → t j

theorem sufficient (real : Net N) (s t : Region N) (cl : closed real s t) :
    Sub (Walk real s) t := by
  intro j p
  induction p with
  | start k r u => exact cl.1 k r u
  | push i k _ e u ih => exact cl.2 i k ih e u

-- For a sound but incomplete log, no omitted change iff no open frontier.
theorem frontier (logged real : Net N) (s : Region N) (ok : smaller logged real) :
    Sub (Walk real s) (Walk logged s) ↔ closed real s (Walk logged s) := by
  constructor
  · exact fun sub => ⟨fun j r nj => sub j (.start j r nj),
      fun i j li e ns => sub j (.push i j (liftPath _ _ _ ok i li) e ns)⟩
  · exact sufficient _ _ _

-- Hitting every concrete path in every allowed completion is exact.
def possible (admissible : Net N → Prop) (s : Region N) (j : N) :=
  ∃ g, admissible g ∧ Walk g s j
theorem leastAcross (allowed : Net N → Prop) (s t : Region N) :
    (∀ g, allowed g → ∀ f h, pair g s f h → Sub (changed f h) t) ↔
      Sub (possible allowed s) t := by
  constructor
  · rintro ok j ⟨g,good,p⟩
    exact (leastScope g s t).mp (ok g good) j p
  · exact fun cover g good => (leastScope g s t).mpr (fun j p => cover j ⟨g,good,p⟩)

theorem maximal (allowed : Net N → Prop) (top : Net N) (s : Region N)
    (inSet : allowed top) (all : ∀ g, allowed g → smaller g top) (j : N) :
    possible allowed s j ↔ Walk top s j := by
  constructor
  · rintro ⟨g,h,w⟩; exact liftPath g top s (all g h) j w
  · exact fun w => ⟨top,inSet,w⟩
end Audit

#print axioms Audit.splice
#print axioms Audit.exactInputs
#print axioms Audit.bridge
#print axioms Audit.liftPath
#print axioms Audit.sufficient
#print axioms Audit.frontier
#print axioms Audit.leastAcross
#print axioms Audit.maximal
