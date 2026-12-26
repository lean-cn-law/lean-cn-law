import SurfaceScope60
import Agreement60
namespace Fence60
open Surface59 Ellipsis60 SurfaceScope60
abbrev Candidate := Window × List Txt
def raw (s : Txt) := generate (free joiner) speech joiner topic s
-- Only a triage policy for this particular surface template. All rejected candidates are retained.
def boundaries : List Txt :=
  ["，".toList,"。".toList,"；".toList,"、".toList,"：".toList,"或".toList,speech,topic]
def clean (s : Txt) (p : Candidate) :=
  !Front60.risk s Front60.quotes && decide (2 ≤ p.2.length) &&
  p.2.all (fun w => !Front60.risk w boundaries)
def tentative (s : Txt) := (raw s).filter (clean s)
def review (s : Txt) := (raw s).filter (fun p => !(clean s p))
theorem split (s : Txt) (p : Candidate) :
    (p ∈ raw s ↔ p ∈ tentative s ∨ p ∈ review s) ∧
    ¬ (p ∈ tentative s ∧ p ∈ review s) := by
  cases h : clean s p <;> simp [tentative,review,h]
theorem admissible (s : Txt) (p : Candidate) :
    p ∈ tentative s ↔ p ∈ raw s ∧ Front60.risk s Front60.quotes = false ∧
      2 ≤ p.2.length ∧ ∀ w ∈ p.2, Front60.risk w boundaries = false := by
  simp [tentative,clean,List.all_eq_true,and_assoc]
theorem hold (s : Txt) (p : Candidate) (m : p ∈ raw s)
    (quote : Front60.risk s Front60.quotes = true ∨ p.2.length < 2 ∨
         ∃ w ∈ p.2, Front60.risk w boundaries = true) : p ∈ review s := by
  rcases (split s p).1.mp m with h|h
  · obtain ⟨_,q,size,ok⟩ := (admissible _ _).mp h
    rcases quote with x|k|⟨w,wm,hit⟩
    · simp [x] at q
    · omega
    · have a := ok w wm
      simp [hit] at a
  · exact h
def Gate (s : Txt) (law : Candidate → Prop) := ∀ p, law p → p ∈ tentative s
theorem premise (s : Txt) (law : Candidate → Prop) :
    Gate s law ↔ (∀ p, law p → p ∈ raw s) ∧ (∀ p ∈ review s, ¬law p) := by
  constructor
  · intro h
    exact ⟨fun p l => (split s p).1.mpr (.inl (h p l)),fun p r l => (split s p).2 ⟨h p l,r⟩⟩
  · rintro ⟨h,e⟩ p l
    exact ((split s p).1.mp (h p l)).resolve_right fun r => e p r l
-- The skip status for no raw candidates is intentionally different from legal negation.
def encode (s : Txt) : Agreement60.Root :=
  if (raw s).isEmpty then .outside
  else if (review s).isEmpty then .yes else .conflict
def route (s : Txt) (p : Candidate) :=
  if p ∈ raw s then Agreement60.route (encode s) p else .error .outside
theorem gate (s : Txt) (t : Candidate) :
    route s t = .ok t ↔ t ∈ raw s ∧ review s = [] := by
  by_cases m : t ∈ raw s
  · have ne := List.ne_nil_of_mem m
    by_cases h : review s = []
    · simp [route,m,Agreement60.parent,encode,ne,h]
    · simp [route,m,Agreement60.parent,encode,ne,h]
  · simp [route,m]
theorem routable (s : Txt) (p : Candidate) (m : p ∈ raw s) (h : review s = []) :
    route s p = .ok p ∧ p ∈ tentative s :=
  ⟨(gate s p).mpr ⟨m,h⟩,((split s p).1.mp m).resolve_right (by simp [h])⟩
end Fence60

#print axioms Fence60.split
#print axioms Fence60.admissible
#print axioms Fence60.hold
#print axioms Fence60.premise
#print axioms Fence60.gate
#print axioms Fence60.routable
