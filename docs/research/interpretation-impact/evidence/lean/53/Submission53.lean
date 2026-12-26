import Acceptance53
import Frontier53
namespace Submission53
open CnLaw.Examples.GuidingCases Signal53 Pilot53 Acceptance53
open Source48 Books51 Verify51 Receipt51 Ledger51 Evidence45 Frontier53 Submit53 Batches53
abbrev Data := File (Entry Signal53.all R [h]) Bool
def xs := [rep false,rep true]
def groups := [[rep false],[rep true]]
def signed : Data := file Signal53.all book R [h] key xs
def short : Data := file Signal53.all book R [h] key [rep false]
def flipped : Data := ⟨key,((rep false,queryH),false) :: signed.rows⟩
def locate (a : Bool) (x : Receipt51.State Signal53.all R) := decide (x.val.1.signal = a)
def test (d : Data) (a : Bool) := Frontier53.run Signal53.all book R [h] xs groups d (locate a)

theorem covered : represents Signal53.all book v R live [h] xs := by
  intro x
  let y := rep x.val.1.signal
  have m : y ∈ xs := by unfold y; cases x.val.1.signal <;> simp [xs]
  have e : stamp Signal53.all v R live y = stamp Signal53.all v R live x := by
    unfold stamp packet
    exact (Separate47.sameKey _ _ _ _ _).mpr ⟨rfl,fun q _ => (x.property.2 q).symm⟩
  have a : output Signal53.all book R [h] y = output Signal53.all book R [h] x := by
    change Engine53.value book [h] y.val = Engine53.value book [h] x.val
    rw [project,project]
    rfl
  exact ⟨y,m,e,a⟩

theorem grouped : Grouped xs (stamp Signal53.all v R live) groups := by
  constructor
  · intro l m x e
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> rw [List.mem_singleton.mp e] <;> simp [xs]
  · intro t m x mx y my
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> rw [List.mem_singleton.mp mx,List.mem_singleton.mp my]
  · intro x mx y my e
    have same : x.val.1.signal = y.val.1.signal :=
      (goodKeys (x,queryH) (y,queryH)).mpr ⟨e,rfl⟩
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at mx my
    rcases mx with rfl|rfl <;> rcases my with rfl|rfl
    · exact ⟨[rep false],List.mem_cons_self,List.mem_cons_self,List.mem_cons_self⟩
    · cases same
    · cases same
    · exact ⟨[rep true],by simp [groups],List.mem_cons_self,List.mem_cons_self⟩

theorem actual (d : Data) (hk : d.key = key) (a : Bool) :
    test d a = true ↔ validFile Signal53.all law v R live [h] d false [] queryH () (material a) := by
  apply Frontier53.audit _ _ _ _ _ _ _ _ _ _ _ _ fit registered covered grouped
  · rw [hk];exact goodKeys
  · intro x _
    rw [locate,decide_eq_true_eq]
    constructor
    · exact fun g => ⟨rfl,fun i _ => (x.property.2 i).trans g⟩
    · exact fun g => (x.property.2 ()).symm.trans (g.2 () trivial)

theorem tests (a : Bool) :
    test signed a = true ∧ test short a = false ∧ test flipped a = false := by
  cases a <;> decide

theorem fixedFile (a : Bool) :
    validFile Signal53.all law v R live [h] signed false [] queryH () (material a) ∧
    ¬validFile Signal53.all law v R live [h] short false [] queryH () (material a) ∧
    ¬validFile Signal53.all law v R live [h] flipped false [] queryH () (material a) := by
  obtain ⟨p,q,r⟩ := tests a
  exact ⟨(actual _ rfl _).mp p,
    fun u => Bool.false_ne_true (q.symm.trans ((actual _ rfl _).mpr u)),
    fun u => Bool.false_ne_true (r.symm.trans ((actual _ rfl _).mpr u))⟩

theorem impossiblePair : ¬∃ x, admits both zero copied both x () (id : Bool → Bool) := by
  rintro ⟨x,_,_,s,⟨b,e⟩,q⟩
  have no : false = true := (q false trivial).symm.trans
    ((e false).trans ((e true).symm.trans (q true trivial)))
  exact Bool.false_ne_true no
end Submission53

#print axioms Submission53.covered
#print axioms Submission53.grouped
#print axioms Submission53.actual
#print axioms Submission53.tests
#print axioms Submission53.fixedFile
#print axioms Submission53.impossiblePair
