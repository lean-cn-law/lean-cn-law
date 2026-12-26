import Gap52
namespace Tariff52
open Adaptive
open Gap52
variable {n : Nat}
abbrev Plan (n : Nat) := Tree (Qry n) Bool Bool
def fee (a b : Nat) (q : Qry n) := if q.1 then b else a
def bill (a b : Nat) (x : State n) (t : Plan n) := Tree52.charge Gap52.read (fee a b) x t
def works (is : List (Fin n)) (t : Plan n) := ∀ i ∈ is, ∀ b, run Gap52.read (i,b) t = b
def best (a b m : Nat) := b + (m-1) * min a b

variable (a b : Nat)
/-- The false state at each address has to pay for a payload somewhere. -/
theorem witness (i : Fin n) (t : Plan n)
    (ok : ∀ c, run Gap52.read (i,c) t = c) : b ≤ bill a b (i,false) t := by
  induction t with
  | stop v =>
    exact (Bool.false_ne_true ((ok false).symm.trans (ok true))).elim
  | ask q k ih =>
    rw [bill,Tree52.charge]
    rcases q with ⟨p,j⟩
    cases p with
    | true => exact Nat.le_add_right _ _
    | false =>
      have good : ∀ c, run Gap52.read (i,c) (k (decide (i = j))) = c := fun c => ok c
      exact Nat.le_trans (ih _ good) (Nat.le_add_left _ _)

/-- A negative reply can discard at most one available address. A final
payload still costs b. No restriction to read-once trees is used. -/
theorem adversary (t : Plan n) (is : List (Fin n)) (ok : works is t)
    (nd : is.Nodup) (pos : 0 < is.length) :
    ∃ i ∈ is, best a b is.length ≤ bill a b (i,false) t := by
  induction t generalizing is with
  | stop v =>
    obtain ⟨i,m⟩ := List.exists_mem_of_length_pos pos
    exact (Bool.false_ne_true ((ok i m false).symm.trans (ok i m true))).elim
  | ask q k ih =>
    by_cases one : is.length = 1
    · obtain ⟨i,m⟩ := List.exists_mem_of_length_pos pos
      refine ⟨i,m,?_⟩
      simpa [best,one] using witness a b i (.ask q k) (ok i m)
    let rest := is.erase q.2
    have length : is.length-1 ≤ rest.length := by
      by_cases m : q.2 ∈ is
      · simp [rest,List.length_erase_of_mem m]
      · simp [rest,List.erase_of_not_mem m]
    have no (i : Fin n) (m : i ∈ rest) (v : Bool) : Gap52.read (i,v) q = false := by
      have ne : i ≠ q.2 := by rintro rfl; exact nd.not_mem_erase m
      simp [Gap52.read,ne]
    have worksRest : works rest (k false) := by
      intro i m v
      have p := ok i (List.mem_of_mem_erase m) v
      rwa [run,no i m v] at p
    obtain ⟨i,m,u⟩ := ih false rest worksRest (nd.erase _) (by omega)
    refine ⟨i,List.mem_of_mem_erase m,?_⟩
    rw [bill,Tree52.charge,no i m false]
    have lo : min a b ≤ fee a b q := by unfold fee; split <;> omega
    have le := Nat.mul_le_mul_right (min a b) (show is.length-1 ≤ rest.length-1+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at le
    unfold best bill at u
    unfold best
    omega

def locate : List (Fin n) → Plan n
  | [] => .stop false
  | i::is => if is = [] then .ask (true,i) Tree.stop
    else .ask (false,i) fun z => if z then .ask (true,i) Tree.stop else locate is

theorem scan (x : State n) (is : List (Fin n)) (m : x.1 ∈ is) :
    run Gap52.read x (locate is) = x.2 ∧ bill a b x (locate is) ≤ b+(is.length-1)*a := by
  induction is with
  | nil => cases m
  | cons i is ih =>
    by_cases endp : is = []
    · subst is
      have e : x.1 = i := List.mem_singleton.mp m
      simp [locate,run,Gap52.read,e,bill,Tree52.charge,fee]
    by_cases h : x.1 = i
    · have d : 0 < is.length := List.length_pos_iff.mpr endp
      have g := Nat.mul_le_mul_right a d
      simp only [Nat.one_mul] at g
      simp [locate,endp,run,Gap52.read,h,bill,Tree52.charge,fee]
      omega
    · obtain ⟨e,g⟩ := ih ((List.mem_cons.mp m).resolve_left h)
      have d : 0 < is.length := List.length_pos_iff.mpr endp
      have w : is.length*a = (is.length-1)*a + a := by
        conv => lhs; lhs; rw [← Nat.sub_add_cancel d]
        rw [Nat.add_mul,Nat.one_mul]
      unfold bill at g
      simp [locate,endp,run,Gap52.read,h,bill,Tree52.charge,fee,e]
      omega

def direct : List (Fin n) → Plan n
  | [] => .stop false
  | i::is => .ask (true,i) fun z => if z then .stop true else direct is

theorem sweep (x : State n) (is : List (Fin n)) :
    run Gap52.read x (direct is) = (decide (x.1 ∈ is) && x.2) ∧
    bill a b x (direct is) ≤ is.length*b := by
  induction is with
  | nil => simp [direct,run,bill,Tree52.charge]
  | cons i is ih =>
    obtain ⟨e,h⟩ := ih
    unfold bill at h
    cases bval : x.2 <;> by_cases q : x.1 = i <;>
      simp [direct,run,Gap52.read,bval,q,bill,Tree52.charge,fee,Nat.add_mul,e] <;> omega

theorem exactPrice (pos : 0 < n) (limit : Nat) :
    (∃ t : Plan n, ∀ x, run Gap52.read x t = x.2 ∧ bill a b x t ≤ limit) ↔
    best a b n ≤ limit := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,le⟩ := adversary a b t (List.finRange n) (fun j _ c => (h (j,c)).1)
      (List.nodup_finRange _) (by simpa using pos)
    simpa using Nat.le_trans le (h (i,false)).2
  · intro l
    by_cases u : a ≤ b
    · refine ⟨locate (List.finRange n),fun x => ?_⟩
      obtain ⟨h,c⟩ := scan a b x (List.finRange n) (by simp)
      refine ⟨h,Nat.le_trans c ?_⟩
      simpa [best,Nat.min_eq_left u] using l
    · refine ⟨direct (List.finRange n),fun x => ?_⟩
      obtain ⟨h,c⟩ := sweep a b x (List.finRange n)
      refine ⟨by simpa using h,Nat.le_trans c ?_⟩
      have eq : n*b = b+(n-1)*b := by
        conv => lhs; lhs; rw [← Nat.sub_add_cancel pos]
        rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      simpa [best,Nat.min_eq_right (Nat.le_of_not_ge u),eq] using l

def fixedBill (s : Qry n → Bool) :=
  ((List.finRange n).filter (fun i => s (true,i))).length * b +
  ((List.finRange n).filter (fun i => s (false,i))).length * a

theorem fixedExact (n budget : Nat) :
    (∃ s : Qry n → Bool, fixed s ∧ fixedBill a b s ≤ budget) ↔ n*b ≤ budget := by
  constructor
  · rintro ⟨s,h,le⟩
    have e : (fun i => s (true,i)) = (fun _ => true) := funext (mandatory s h)
    unfold fixedBill at le
    rw [e] at le
    have t : ∀ l : List (Fin n), l.filter (fun _ => true) = l := by
      intro l
      induction l <;> simp_all
    rw [t,List.length_finRange] at le
    omega
  · intro l
    refine ⟨Prod.fst,?_,?_⟩
    · rintro ⟨x,u⟩ ⟨y,v⟩ h
      by_cases eq : x = y
      · subst y
        simpa [Gap52.read] using h (true,x) rfl
      · have uk := h (true,x) rfl
        have vk := h (true,y) rfl
        simp [Gap52.read,eq,Ne.symm eq] at uk vk
        simp [uk, ← vk]
    · have h (ls : List (Fin n)) :
          ls.filter (fun _ => true) = ls ∧ ls.filter (fun _ => false) = [] := by
        induction ls <;> simp_all
      simpa [fixedBill,(h _).1,(h _).2] using l
end Tariff52

#print axioms Tariff52.witness
#print axioms Tariff52.adversary
#print axioms Tariff52.scan
#print axioms Tariff52.sweep
#print axioms Tariff52.exactPrice
#print axioms Tariff52.fixedExact
