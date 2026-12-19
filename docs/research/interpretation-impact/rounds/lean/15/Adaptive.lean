namespace Adaptive
open Minimum Observation
variable {I X V Y : Type}
inductive Tree (I V Y : Type) where
  | stop (v : Y)
  | ask (i : I) (k : V → Tree I V Y)
variable (read : X → I → V)
def run (x : X) : Tree I V Y → Y
  | .stop v => v
  | .ask i k => run x (k (read x i))
def used (x : X) : Tree I V Y → Scope I
  | .stop _ => fun _ => False
  | .ask i k => fun j => j = i ∨ used x (k (read x i)) j
def len (x : X) : Tree I V Y → Nat
  | .stop _ => 0
  | .ask i k => len x (k (read x i)) + 1
theorem trace (t : Tree I V Y) (x y : X)
    (e : ∀ i, used read x t i → read x i = read y i) : run read x t = run read y t := by
  induction t with
  | stop _ => rfl
  | ask i k ih =>
    simp only [run]
    have same := e i (Or.inl rfl)
    rw [← same]
    exact ih _ (fun j q => e j (.inr q))
theorem pathCert (t : Tree I V Y) (P : X → Prop) (out : X → Y)
    (sound : ∀ x, P x → run read x t = out x) (x : X) (p : P x) :
    Valid P read out x (used read x t) := by
  refine ⟨p,?_⟩
  intro y fy e
  exact (sound x p).symm.trans ((trace read t x y e).trans (sound y fy))
theorem pathBound (t : Tree I V Y) (P : X → Prop) (out : X → Y)
    (sound : ∀ x, P x → run read x t = out x) (x : X) (p : P x)
    (cost : Scope I → Nat) (s : Scope I)
    (opt : Opt P read out x (fun _ => True) cost s) :
    cost s ≤ cost (used read x t) :=
  opt.2.2 _ trivial (pathCert read t P out sound x p)

abbrev State := Bool → Bool
def yes (x : State) := x false || x true
def only (b : Bool) : State := fun j => decide (j = b)
theorem point (b : Bool) :
    Valid (fun _ => True) (fun x : State => x) yes (only b) (fun j => j = b) := by
  refine ⟨trivial,?_⟩
  intro y _ h
  have v := h b rfl
  simp [only] at v
  cases b <;> simp [yes,only,v]
theorem eachTreePays (t : Tree Bool Bool Bool)
    (sound : ∀ x : State, run (fun a => a) x t = yes x) :
    ∃ b, 2 ≤ len (fun a => a) (only b) t := by
  cases t with
  | stop y =>
    have a := sound (fun _ => false)
    have b := sound (fun _ => true)
    simp [run,yes] at a b
    simp [a] at b
  | ask i k =>
    have h : run (fun a : State => a) (only (!i)) (k false) = true := by
      have g := sound (only (!i))
      cases i <;> simpa [run,only,yes] using g
    have q : run (fun a : State => a) (fun _ => false) (k false) = false := by
      simpa [run,yes] using sound (fun _ => false)
    refine ⟨!i,?_⟩
    have a : only (!i) i = false := by cases i <;> rfl
    simp only [len,a]
    cases e : k false with
    | stop v =>
      rw [e] at h q
      simp only [run] at h q
      simp [q] at h
    | ask j p => simp [len]
end Adaptive

#print axioms Adaptive.trace
#print axioms Adaptive.pathCert
#print axioms Adaptive.pathBound
#print axioms Adaptive.point
#print axioms Adaptive.eachTreePays
