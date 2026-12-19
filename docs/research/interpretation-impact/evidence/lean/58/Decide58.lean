import Local58
import Fiber58
namespace Decide58
open Local58
variable {W A K V : Type} [DecidableEq A]
def setAt (a : A) (v : Bool) (u : Env A) : Env A := fun b => if b = a then v else u b
def tables : List A → List (Env A)
  | [] => [fun _ => false]
  | a::r =>
    let t := tables r
    t.map (setAt a false) ++ t.map (setAt a true)

theorem sizes (xs : List A) : (tables xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => simp [tables]
  | cons h t ih => simp [tables,ih,Nat.pow_succ,Nat.mul_two]

theorem covers (xs : List A) (e : Env A) : ∃ f ∈ tables xs, SameOn xs e f := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp [SameOn]⟩
  | cons a r ih =>
    obtain ⟨g,m,h⟩ := ih
    refine ⟨setAt a (e a) g,?_,?_⟩
    · rw [tables,List.mem_append]
      cases e a with
      | false => exact .inl (List.mem_map.mpr ⟨g,m,rfl⟩)
      | true => exact .inr (List.mem_map.mpr ⟨g,m,rfl⟩)
    · intro b mb
      by_cases eq : b = a
      · simp [eq,setAt]
      · simpa [setAt,eq] using h b ((List.mem_cons.mp mb).resolve_left eq)

def check (xs : List A) (admitHere test : Env A → Bool) : Bool :=
  (tables xs).all fun f => !(admitHere f) || test f

theorem finiteIff (xs : List A) (ok : Env A → Bool)
    (law : Env A → Prop) (sound : ∀ f, f ∈ tables xs → ok f = true → Realizes law xs f)
    (complete : ∀ f, f ∈ tables xs → Realizes law xs f → ok f = true)
    (test : Env A → Bool) (dep : Depends xs test) :
    check xs ok test = true ↔ ∀ e, law e → test e = true := by
  simp only [check,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro h e le
    obtain ⟨f,m,eq⟩ := covers xs e
    have q := complete f m ⟨e,le,fun a ma => (eq a ma).symm⟩
    rw [dep e f eq]
    exact (h f m).resolve_left (by simp [q])
  · intro h f m
    cases t : ok f with
    | false => exact .inl rfl
    | true =>
      obtain ⟨e,l,s⟩ := sound f m t
      exact .inr ((dep f e s).trans (h e l))

def productCheck (allow : A → Bool → Bool) (xs : List A) (f : Env A) :=
  xs.all fun a => allow a (f a)
def global (allow : A → Bool → Bool) := Legal (fun a v => allow a v = true)

omit [DecidableEq A] in
theorem productCheckIff (allow : A → Bool → Bool) (xs : List A)
    {base : Env A} (valid : global allow base) (f : Env A) :
    productCheck allow xs f = true ↔ Realizes (global allow) xs f := by
  rw [productCheck,List.all_eq_true]
  exact (productIff valid xs f).symm

variable [DecidableEq V]
def compareAt (out : W → Env A → V) (x y : W) (u : Env A) := decide (out x u = out y u)
def together (foot : W → List A) (x y : W) := (foot x ++ foot y).eraseDups

theorem compareDepends {out : W → Env A → V} {foot : W → List A}
    (dep : ∀ w, Depends (foot w) (out w)) (x y : W) :
    Depends (together foot x y) (compareAt out x y) := by
  intro u v eq
  have same (a : A) (m : a ∈ foot x ∨ a ∈ foot y) : u a = v a :=
    eq a (by simpa [together] using m)
  have ex := dep x u v (fun a m => same a (.inl m))
  have ey := dep y u v (fun a m => same a (.inr m))
  simp [compareAt,ex,ey]

def merge (allow : A → Bool → Bool) (foot : W → List A) (out : W → Env A → V) (x y : W) :=
  let xs := together foot x y
  check xs (productCheck allow xs) (compareAt out x y)

theorem mergeIff (allow : A → Bool → Bool) {base : Env A} (valid : global allow base)
    {out : W → Env A → V} {foot : W → List A} (dep : ∀ w, Depends (foot w) (out w))
    (x y : W) : merge allow foot out x y = true ↔ ∀ e, global allow e → out x e = out y e := by
  let xs := together foot x y
  unfold merge
  rw [finiteIff xs _ (global allow)
    (fun f _ => (productCheckIff allow xs valid f).mp)
    (fun f _ => (productCheckIff allow xs valid f).mpr) _ (compareDepends dep x y)]
  simp [compareAt]

theorem edgeIff (allow : A → Bool → Bool) {base : Env A} (valid : global allow base)
    {out : W → Env A → V} {foot : W → List A} (dep : ∀ w, Depends (foot w) (out w))
    {key : W → K} {adj : W → W → Prop} (con : Fiber58.Connected adj key) :
    (∀ x y, adj x y → key x = key y → merge allow foot out x y = true) ↔
      ∀ e, global allow e → Class57.Stable key (fun w => out w e) := by
  constructor
  · intro h e he
    apply Fiber58.sufficient con
    intro x y a eq
    exact (mergeIff allow valid dep x y).mp (h x y a eq) e he
  · intro h x y _ eq
    exact (mergeIff allow valid dep x y).mpr (fun e he => h e he x y eq)
end Decide58
#print axioms Decide58.sizes
#print axioms Decide58.covers
#print axioms Decide58.finiteIff
#print axioms Decide58.productCheckIff
#print axioms Decide58.compareDepends
#print axioms Decide58.mergeIff
#print axioms Decide58.edgeIff
