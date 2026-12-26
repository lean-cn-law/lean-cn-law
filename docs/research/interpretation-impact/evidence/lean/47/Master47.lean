import Minimum47
import ByKey46
import Cost
import Unified
import Delta
namespace Master47
open Origin47 Separate47 Minimum47 Evidence45 ByKey46 Synthesis44 Source42 Bridge42
variable {W H V Q B K : Type} (D : W → Prop) (A : W → H → Prop)
    (st : Nat → W → V) (n : Nat) (test : W → Q → B)
    (ad : (Q → Prop) → Prop) (fee : (Q → Prop) → Nat) (S : Q → Prop)

def defeats (v : W → V) :=
  ∀ T, ad T → fee T < fee S →
    ∃ x y, conflict D A v x y ∧ Cover19.same test T x y

theorem unified (path : chain D st n) :
    best D A (st n) test ad fee S ↔
      ad S ∧
      (∀ i, i ≤ n → ∀ x y, born D A st x y i → ∃ q, S q ∧ test x q ≠ test y q) ∧
      ∀ T, ad T → fee T < fee S →
        ∃ x y i, (i ≤ n ∧ born D A st x y i) ∧
          (∀ j, j ≤ n ∧ born D A st x y j → j = i) ∧ Cover19.same test T x y := by
  rw [optimum,← separation,located D A test S st n path]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro h T p l
    obtain ⟨x,y,c,e⟩ := h T p l
    obtain ⟨i,u⟩ := (findOrigin D A st n path x y).mp c
    exact ⟨x,y,i,u,fun _ g => unique D A st n path g u,e⟩
  · intro h T p l
    obtain ⟨x,y,i,b,_,e⟩ := h T p l
    exact ⟨x,y,(findOrigin D A st n path x y).mpr ⟨i,b⟩,e⟩

-- W is the feasible subtype in this layer. One question per key and answer component.
variable (v : W → V) (d : File (W × H) K)
def coherent := ∀ x y, d.key x = d.key y ↔
  key v test S x.1 = key v test S y.1 ∧ x.2 = y.2
def faithful := ∀ y ∈ d.rows, A y.1.1 y.1.2 ↔ y.2 = true
def goal (x : W × H) := A x.1 x.2

theorem fileIff (k : coherent test S v d) (rows : faithful A d) :
    matchesFile d (goal A) ↔ exactAt (fun _ => True) A v test S := by
  constructor
  · intro h x y _ _ e
    exact funext fun a => propext (h.1 (x,a) (y,a) ((k _ _).mpr ⟨e,rfl⟩))
  · intro h
    refine ⟨?_,rows⟩
    rintro ⟨x,a⟩ ⟨y,b⟩ e
    obtain ⟨c,l⟩ := (k _ _).mp e
    change a = b at l
    subst b
    change A x a ↔ A y a
    rw [h _ _ trivial trivial c]

variable [DecidableEq K] (a : K) (p : List (F K))

theorem certIffSeen {t : W × H → Prop} (trust : matchesFile d t) :
    certificate d a p t t ↔
      ∀ x, seen d true x = true ∨ seen d false x = true := by
  rw [exactKeys _ _ _ _ _ trust]
  constructor
  · intro h x
    by_cases b : t x
    · exact .inl ((exactO6 d trust t).mp (fun u m => (h u m).2) x b)
    · exact .inr ((exactO5 d trust t).mp (fun u m => (h u m).1) x b)
  · intro all u m
    have same (x) : u x ↔ t x := by
      rcases all x with b|b
      · exact (label _ m _ _ b).trans (label _ trust _ _ b).symm
      · exact (label _ m _ _ b).trans (label _ trust _ _ b).symm
    exact ⟨fun x => (same x).mp,fun x => (same x).mpr⟩

theorem release (k : coherent test S v d) (rows : faithful A d) :
    (best (fun _ => True) A v test ad fee S ∧
      ∀ x, seen d true x = true ∨ seen d false x = true) ↔
    ad S ∧ matchesFile d (goal A) ∧ certificate d a p (goal A) (goal A) ∧
      defeats (fun _ => True) A test ad fee S v := by
  rw [optimum,← separation,← fileIff A test S v d k rows]
  constructor
  · rintro ⟨⟨allow,h,low⟩,seenAll⟩
    exact ⟨allow,h,(certIffSeen d a p h).mpr seenAll,low⟩
  · rintro ⟨allow,h,c,low⟩
    exact ⟨⟨allow,h,low⟩,(certIffSeen d a p h).mp c⟩

-- The submitted report r need not be the unknown target. Its check uses the file alone.
theorem checkReport (k : coherent test S v d) (rows : faithful A d)
    (info : exactAt (fun _ => True) A v test S) (r : W × H → Prop) :
    certificate d a p r r ↔ r = goal A ∧
      ∀ x, seen d true x = true ∨ seen d false x = true := by
  have trust := (fileIff A test S v d k rows).mpr info
  constructor
  · intro c
    obtain ⟨toR,fromR⟩ := (exactKeys d a p r r trust).mp c _ trust
    have e : r = goal A := funext fun x => propext ⟨fromR x,toR x⟩
    subst r
    exact ⟨rfl,(certIffSeen d a p trust).mp c⟩
  · rintro ⟨rfl,seenAll⟩
    exact (certIffSeen d a p trust).mpr seenAll
end Master47

#print axioms Master47.unified
#print axioms Master47.fileIff
#print axioms Master47.certIffSeen
#print axioms Master47.release
#print axioms Master47.checkReport
