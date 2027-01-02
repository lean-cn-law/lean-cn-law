import Batches53
import Submit53
namespace Frontier53
open Text31 Source48 Books51 Verify51 Receipt51 Ledger51 Admission53 Evidence45 ByKey46 Source42
open Submit53 Rank53 Batches53
variable {K J W V Q B L : Type} (D : W → Prop) (law : W → Claim K → Prop)
  (b : W → Book K J) (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
  (names : List Head)
def stamp (x : State D R) := packet v S x.val
def output (x : State D R) := bits names (outputs (b x.val.1))
variable (xs : List (State D R)) (g : List (List (State D R)))
def represents := ∀ x : State D R, ∃ y ∈ xs, stamp D v R S y = stamp D v R S x ∧
  output D b R names y = output D b R names x
def compareOK := (Batches53.compare g).all fun p =>
  decide (output D b R names p.1 = output D b R names p.2)

theorem sufficient (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (cover : represents D b v R S names xs)
    (plan : Grouped xs (stamp D v R S) g) :
    compareOK D b R names g = true ↔ reliable D (answer law) v R S := by
  have eq (x y : State D R) :
      output D b R names x = output D b R names y ↔
      answer law x.val.1 = answer law y.val.1 := by
    unfold output
    rw [flags names _ _ (cat _ x.property.1) (cat _ y.property.1),
      bookExact _ _ (fit _ x.property.1),bookExact _ _ (fit _ y.property.1)]
    exact Iff.rfl
  have same : compareOK D b R names g = true ↔
      agree (Batches53.compare g) (output D b R names) := by
    simp [compareOK,agree]
  rw [same,check _ _ _ _ plan]
  constructor
  · intro st x y dx dy e
    let a : State D R := ⟨x,dx⟩
    let c : State D R := ⟨y,dy⟩
    obtain ⟨u,m,ku,eu⟩ := cover a
    obtain ⟨w,n,kw,ew⟩ := cover c
    have d : stamp D v R S a = stamp D v R S c := e
    exact (eq a c).mp (eu.symm.trans ((st u m w n (ku.trans (d.trans kw.symm))).trans ew))
  · exact fun h x _ y _ e => (eq x y).mpr (h _ _ x.property y.property e)

variable [DecidableEq L] (d : File (Entry D R names) L)
  (seed : L) (rules : List (F L))
def filled := xs.all fun x => names.attach.all fun a =>
  seen d true (x,a) || seen d false (x,a)
def run (locate : State D R → Bool) :=
  compareOK D b R names g && labelsOK D b R names d &&
    filled D R names xs d && xs.any locate

theorem coverage (cover : represents D b v R S names xs)
    (k : keys D v R S names d.key) :
    filled D R names xs d = true ↔ complete D R names d := by
  simp only [filled,List.all_eq_true,Bool.or_eq_true]
  constructor
  · rintro h ⟨x,a⟩
    obtain ⟨y,m,e,_⟩ := cover x
    have eq := (k (y,a) (x,a)).mpr ⟨e,rfl⟩
    have same := h y m a (by simp)
    simp only [seen,eq] at same ⊢
    exact same
  · exact fun h x _ a _ => h (x,a)

/-- Finite check on the supplied file. The underlying valid state type
may be infinite. Representatives must cover keys and values jointly. -/
theorem audit (fit : ∀ x, D x → Fit (law x) (b x)) (cat : ∀ x, D x → namesAll names (b x))
    (cover : represents D b v R S names xs)
    (plan : Grouped xs (stamp D v R S) g) (k : keys D v R S names d.key)
    (a : Query names) (u : V) (t : Q → B)
    (locate : State D R → Bool)
    (hit : ∀ x ∈ xs, locate x = true ↔ v x.val.1 = u ∧ ∀ q, S q → x.val.2 q = t q) :
    run D b R names xs g d locate = true ↔
      validFile D law v R S names d seed rules a u t := by
  have find : xs.any locate = true ↔ ∃ x, admits D v R S x u t := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x,m,e⟩
      obtain ⟨p,z⟩ := (hit x m).mp e
      exact ⟨_,x.property.1,p,_,x.property.2,z⟩
    · rintro ⟨x,dx,vx,s,rs,eq⟩
      let w : State D R := ⟨(x,s),dx,rs⟩
      obtain ⟨y,m,e,_⟩ := cover w
      unfold stamp packet at e
      obtain ⟨fv,obs⟩ := (Separate47.sameKey _ _ _ _ _).mp e
      exact ⟨y,m,(hit y m).mpr ⟨fv.trans vx,fun q sq => (obs q sq).trans (eq q sq)⟩⟩
  simp only [run,Bool.and_eq_true]
  rw [sufficient _ _ _ _ _ _ _ _ _ fit cat cover plan,checksLabels _ _ _ _ _ _ fit,
    coverage _ _ _ _ _ _ _ _ cover k,find,submitted _ _ _ _ _ _ _ _ _ _ fit cat k]
  simp only [and_assoc]
end Frontier53

#print axioms Frontier53.sufficient
#print axioms Frontier53.coverage
#print axioms Frontier53.audit
