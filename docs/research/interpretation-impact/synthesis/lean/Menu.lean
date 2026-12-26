import Opt52
import Sources55
import Adaptive56

/- One document can report an arbitrary vector, including a correlated bundle.
   A row encodes one JOINTLY feasible completion. The predicates do not
   silently introduce a Cartesian product. Operational release requires
   a reachable row separately. -/
namespace S4Menu
open Pool52
variable {W Q R A : Type} (read : W → Q → R) (out : W → A)
    (price : Q → Nat) (menu : List Q) (xs : List W)

def sameOn (s : List Q) (x y : W) := ∀ q ∈ s, read x q = read y q
def point (x : W) (s : List Q) :=
  ∀ y ∈ xs, sameOn read s x y → out x = out y
def works (focus : W → Bool) (s : List Q) :=
  ∀ x ∈ xs, focus x = true → point read out xs x s
def batch := works read out xs (fun _ => true)
def failure (focus : W → Bool) (s : List Q) :=
  ∃ x ∈ xs, focus x = true ∧ ∃ y ∈ xs, out x ≠ out y ∧ sameOn read s x y
def costed (focus : W → Bool) (s : List Q) :=
  s ⊆ menu ∧ works read out xs focus s ∧
  ∀ t : List Q, t ⊆ menu → works read out xs focus t → total price s ≤ total price t

theorem point_iff (x : W) (s : List Q) :
    point read out xs x s ↔
      ∀ y ∈ xs, out x ≠ out y → ∃ q ∈ s, read x q ≠ read y q :=
  Observation.certIff (fun z => z ∈ xs) read out x (fun q => q ∈ s)

theorem failed (focus : W → Bool) (s : List Q) :
    ¬works read out xs focus s ↔ failure read out xs focus s := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    exact fun x m fx y n eq => Classical.byContradiction (fun d => no ⟨x,m,fx,y,n,d,eq⟩)
  · rintro ⟨x,m,fx,y,n,d,e⟩ k
    exact d (k x m fx y n e)

theorem optimum_iff (focus : W → Bool) (s : List Q) :
    costed read out price menu xs focus s ↔
    s ⊆ menu ∧ works read out xs focus s ∧
    ∀ t : List Q, t ⊆ menu → total price t < total price s → failure read out xs focus t := by
  constructor
  · rintro ⟨m,e,l⟩
    exact ⟨m,e,fun t n lt => (failed ..).mp (fun g => Nat.not_le.mpr lt (l t n g))⟩
  · rintro ⟨m,e,l⟩
    exact ⟨m,e,fun t n g => Nat.le_of_not_gt fun lt => (failed ..).mpr (l t n lt) g⟩

theorem all_iff (s : List Q) :
    batch read out xs s ↔ ∀ x ∈ xs, ∀ y ∈ xs, sameOn read s x y → out x = out y :=
  ⟨fun h x m => h x m rfl,fun h x m _ => h x m⟩

theorem restrict {ys : List W} (sub : ys ⊆ xs) (focus : W → Bool) (s : List Q)
    (h : works read out xs focus s) : works read out ys focus s :=
  fun x m a y n e => h x (sub m) a y (sub n) e

theorem extendDocs {s t : List Q} (sub : s ⊆ t) (focus : W → Bool)
    (h : works read out xs focus s) : works read out xs focus t :=
  fun x m a y n e => h x m a y n (fun i mi => e i (sub mi))

theorem historical {H : Type} (ans : W → H → Prop) (s : List Q) :
    batch read ans xs s ↔
    Separate47.exactAt (fun x => x ∈ xs) ans (fun _ => ()) read (fun q => q ∈ s) := by
  rw [all_iff]
  constructor
  · intro h x y m n e
    exact h x m y n ((Separate47.sameKey ..).mp e).2
  · intro h x m y n e
    exact h x y m n ((Separate47.sameKey ..).mpr ⟨rfl,e⟩)

theorem wholeSets {H : Type} (ans : W → H → Prop) (s : List Q) :
    batch read ans xs s ↔ ∀ x y, x ∈ xs → y ∈ xs → ans x ≠ ans y →
      ∃ q ∈ s, read x q ≠ read y q := by
  rw [historical,Separate47.separation]
  exact ⟨fun h x y m n d => h x y ⟨m,n,d,rfl⟩,
    fun h x y d => h x y d.1 d.2.1 d.2.2.1⟩

-- A loose space can impose additional tests, but its sufficient upper
-- bound combines with a feasible subspace providing a lower bound.
theorem bracket {lo hi : List W} (lower : lo ⊆ xs) (upper : xs ⊆ hi) (focus : W → Bool)
    (s : List Q) (ok : s ⊆ menu) (guard : works read out hi focus s)
    (tight : ∀ t : List Q, t ⊆ menu → total price t < total price s →
        failure read out lo focus t) :
    costed read out price menu xs focus s := by
  refine ⟨ok,restrict _ _ _ upper _ _ guard,?_⟩
  intro t m cov
  exact Nat.le_of_not_gt fun lt =>
    (failed ..).mpr (tight t m lt) (restrict _ _ _ lower _ _ cov)

end S4Menu
