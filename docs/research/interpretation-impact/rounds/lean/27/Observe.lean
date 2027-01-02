namespace Observe27
open Tables27 CnLaw.Interpretation
def cand (t : List Bool) : Candidate Unit :=
  { id := toString (mask t), provisionId := "GC90-control", methods := [],
    basis := ⟨.guidingCase,"GC90-panel","",none,none,"research-only"⟩,
    status := .admissibleOpen, applies := fun _ => True,
    holds := fun _ => coupled t = true }
theorem allEligible (t : List Bool) : (cand t).eligibleAt 20261218 () := ⟨rfl,rfl,trivial⟩

theorem unanimity (ts : List (List Bool)) (P : Prop) :
    ConclusionAt (ts.map cand) 20261218 () P ↔
      (∃ t, t ∈ ts) ∧ (∀ t ∈ ts, coupled t = true ↔ P) := by
  constructor
  · rintro ⟨⟨c,m,_⟩,a⟩
    obtain ⟨t,b,rfl⟩ := List.mem_map.mp m
    exact ⟨⟨t,b⟩,fun x h => a (cand x) (List.mem_map.mpr ⟨x,h,rfl⟩) (allEligible x)⟩
  · rintro ⟨⟨t,m⟩,a⟩
    refine ⟨⟨cand t,List.mem_map.mpr ⟨t,m,rfl⟩,allEligible t⟩,?_⟩
    intro x h _
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    exact a v hv

def base := [true,false,true,false,true,false]
theorem spuriousUnanimity : ConclusionAt (narrow.map cand) 20261218 () True := by
  refine (unanimity _ _).mpr ⟨⟨base,by decide⟩,?_⟩
  intro t h
  exact iff_true_intro (List.mem_filter.mp h).2
theorem noUnanimity (P : Prop) : ¬ ConclusionAt (wide.map cand) 20261218 () P := by
  intro h
  have a := ((unanimity _ _).mp h).2
  have e : P := (a base (by decide)).mp (by decide)
  have f := (a zig different.1).mpr e
  exact Bool.noConfusion (show false = true from f)

theorem droppedMiddle :
    (¬Reach27.Closed (· ∈ [16]) (fun x y => y ∈ Feed27.edges x)
        (· ∈ [16,1176,1198,1199,1201])) := by
  intro h
  exact (by decide : 1200 ∉ [16,1176,1198,1199,1201]) (h.2 1176 1200 (by decide) (by decide))
theorem extraNode : ¬Reach27.Seen (· ∈ [16]) (fun x y => y ∈ Feed27.edges x) 1202 :=
  fun h => (by decide : 1202 ∉ layers 2) ((reaches 1202).mp h)
end Observe27

#print axioms Observe27.allEligible
#print axioms Observe27.unanimity
#print axioms Observe27.spuriousUnanimity
#print axioms Observe27.noUnanimity
#print axioms Observe27.droppedMiddle
#print axioms Observe27.extraNode
