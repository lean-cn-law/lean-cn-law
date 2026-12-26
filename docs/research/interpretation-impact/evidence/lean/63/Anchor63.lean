import Master63

/-!
A concrete finite checker for the whole admissible fact domain.
The two reference rows are sufficient by proof, without requiring the
14-bit enumeration, a hash, or the choice of a first sample per profile.
-/
namespace Anchor63
open Cards63 Merits63 Boundary63 Basis63 Circuit63 Cuts63 Plan63
open Tight63 Master63
def seeds := [almost, linkedRow]
def check (l : Bool) (ts : List Facts) := Search63.check (listOf l) joint seeds ts

theorem row {l} (s : Pool63.Pool (Menu l)) (x : Facts) :
    pass s joint x ↔ full x l s.val := by
  constructor
  · intro h z e
    obtain ⟨r,m,_,eq⟩ := h z e
    exact ⟨r,m,eq⟩
  · intro h z e
    obtain ⟨r,m,eq⟩ := h z e
    exact ⟨r,m,s.property.2 r m,eq⟩

theorem anchors {l M} (s : Bool) (b : sub M l) :
    (∀ x, x ∈ seeds → full x l M) ↔ Basis63.all s l M := by
  constructor
  · intro h
    exact (nearest b).mpr ⟨h _ (by simp [seeds]),fun _ => h _ (by simp [seeds])⟩
  · intro q x h
    simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact q _ (nearTests s).1
    · exact q _ (tests_in_domain s).2

theorem exact (s l) (ts : List Facts) :
    check l ts = true ↔ ∀ M, sub M l → Live M →
      (∀ x, x ∈ ts → full x l M) → Basis63.all s l M := by
  rw [check, Search63.finite_test (listed l)]
  constructor
  · intro h M b u d
    let a : Pool63.Pool (Menu l) := ⟨M,u,b⟩
    exact (anchors s b).mp fun x v => (row a x).mp
      (h a (fun t m => (row a t).mpr (d t m)) _ v)
  · intro h a d x v
    exact (row a x).mpr ((anchors s a.property.2).mpr
      (h _ a.property.2 a.property.1 (fun t m => (row a t).mp (d t m))) _ v)

theorem decoder_iff {s l M t} {ts : List Facts}
    (b : sub M l) (u : Live M) (verified : check l ts = true)
    (legal : ∀ x, x ∈ ts → D s x) :
    (∃ d, Correct s l M t d) ↔
      Spectrum63.catalogue s l ⊆ t ∧ (∀ x, x ∈ ts → full x l M) := by
  rw [main_iff]
  constructor
  · exact fun h => ⟨h.2.1,fun x v => sufficient h.2.2 (legal x v).1⟩
  · exact fun h => ⟨b,h.1,(basis b).mp ((exact s l ts).mp verified _ b u h.2)⟩

theorem first : check false [almost] = true ∧ check true seeds = true := by
  constructor <;> decide

theorem no_shortcut (x : Facts) : check true [x] = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨b,v,g,n⟩ := one_fails false x
  exact n ((exact false true [x]).mp h _ b v (by simpa using g))

end Anchor63
