import After62
/-!
Executable finite gate. No enumeration of subsets of U. The report is
external. Correctness requires a consistent bracket and an exhaustive answer
alphabet; the observation stage requires a truthful nonempty survivor.
-/
namespace Scan62
open PeerC62 Release62 After62
variable {W I K G : Type}

def InList (xs : List W) := fun w => w ∈ xs
def ok (e : K → W → Bool) (xs : List K) (w : W) := xs.all fun k => e k w

def forced (l u : List W) (idx : List I) (f : I → W → Bool) (b : W → Bool) :=
  l.any b || idx.any (fun i => u.all (fun w => !f i w || b w))

def allowed (e : K → W → Bool) := fun k w => e k w = true
def rel (q : G → W → Bool) := fun g w => q g w = true
def says (o : G → Bool) := fun g => o g = true

variable (l u : List W) (idx : List I) (f : I → W → Bool)
  (e : K → W → Bool) (s : List K) (gs : List G) (q : G → W → Bool) (o : G → Bool)

theorem ok_iff (w : W) : ok e s w = true ↔ Pass (allowed e) (InList s) w := by
  simp only [ok,List.all_eq_true,Pass,allowed,InList]

theorem disj (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

theorem forced_iff_bool (allI : ∀ i, i ∈ idx) (b : W → Bool) :
    forced l u idx f b = true ↔ Forced (InList l) (InList u) (rel f) (says b) := by
  rw [forced,Bool.or_eq_true]
  simp only [List.any_eq_true,List.all_eq_true,disj,
    Forced,Hit,InList,rel,says,allI,true_and]

def validRows := u.all fun w => !(ok e s w) || gs.all (fun g => !q g w || o g)
def support (g : G) := forced l u idx f (fun w => ok e s w && q g w)
def homogeneous (g : G) := u.all fun w => !(ok e s w) || q g w
def before := (validRows u e s gs q o && forced l u idx f (ok e s)) &&
  gs.all (fun g => !o g || support l u idx f e s q g)
def after := (u.any (ok e s) && validRows u e s gs q o) &&
  gs.all (fun g => !o g || (support l u idx f e s q g || homogeneous u e s q g))

theorem rows (allG : ∀ g, g ∈ gs) :
    validRows u e s gs q o = true ↔
      NoExtra (InList u) (allowed e) (rel q) (says o) (InList s) := by
  simp only [validRows,List.all_eq_true,disj,ok_iff,NoExtra,rel,says,InList,allG,
    true_implies]

theorem support_iff (allI : ∀ i, i ∈ idx) (g : G) :
    support l u idx f e s q g = true ↔
      Forced (InList l) (InList u) (rel f)
        (fun w => Pass (allowed e) (InList s) w ∧ rel q g w) := by
  rw [support,forced_iff_bool l u idx f allI]
  have h : says (fun w => ok e s w && q g w) =
      (fun w => Pass (allowed e) (InList s) w ∧ rel q g w) := by
    funext w
    simp only [says,Bool.and_eq_true,ok_iff,rel]
  rw [h]

theorem prior (allI : ∀ i, i ∈ idx) (allG : ∀ g, g ∈ gs)
    (hu : Fits (InList l) (InList u) (rel f) (InList u)) :
    before l u idx f e s gs q o = true ↔
      Ready (InList l) (InList u) (rel f) (allowed e) (rel q) (says o) (InList s) := by
  rw [split hu]
  have t : says (ok e s) = Pass (allowed e) (InList s) := by
    funext w
    exact propext (ok_iff _ _ w)
  simp only [before,Bool.and_eq_true,rows u e s gs q o allG,
    forced_iff_bool l u idx f allI,List.all_eq_true,disj,allG,true_implies,
    support_iff l u idx f e s q allI,Retain,t,says,and_assoc]

theorem posterior (allI : ∀ i, i ∈ idx) (allG : ∀ g, g ∈ gs)
    (hu : Fits (InList l) (InList u) (rel f) (InList u)) :
    after l u idx f e s gs q o = true ↔
      Post (InList l) (InList u) (rel f) (allowed e) (rel q) (says o) (InList s) := by
  rw [post_iff hu]
  simp only [after,Bool.and_eq_true,rows u e s gs q o allG,List.any_eq_true,
    List.all_eq_true,disj,allG,true_implies,homogeneous,ok_iff,and_assoc]
  simp only [Bool.or_eq_true,support_iff l u idx f e s q allI,Feasible,Hit,InList,
    says,Constant,rel]
  simp only [List.all_eq_true,disj,ok_iff]
end Scan62
