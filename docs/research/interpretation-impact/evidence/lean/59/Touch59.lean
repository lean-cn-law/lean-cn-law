import Envelope59
namespace Touch59
open Envelope59 Share59 Arms59 Address59 Surface59
def covers (l s r : Txt) (fs : List Frame) :=
  (∀ f ∈ fs, atCut l s r f) ∧ ∀ a ∈ fields l s r, ∃ f ∈ fs, hit f a

def sample (l s r : Txt) :=
  (List.range (max l.length r.length)).map
    fun i => frame l s r (min i (l.length-1)) (min i (r.length-1))

theorem enough (l s r : Txt) (hl : l ≠ []) (hr : r ≠ []) :
    covers l s r (sample l s r) := by
  have n := List.length_pos_iff.mpr hl
  have m := List.length_pos_iff.mpr hr
  constructor
  · intro f h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact (coordinates _ _ _ _ _ (by omega) (by omega)).1
  · intro a h
    simp only [fields,List.mem_append,List.mem_map,List.mem_range] at h
    have mem (i : Nat) (k : i < max l.length r.length) :
        frame l s r (min i (l.length-1)) (min i (r.length-1)) ∈ sample l s r :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr k,rfl⟩
    rcases h with ⟨j,h,rfl⟩|⟨i,h,rfl⟩
    · refine ⟨_,mem j (by omega),Or.inl ?_⟩
      rw [(factor _ _ _ _ _).1, Nat.min_eq_left (show j ≤ r.length-1 by omega)]
    · refine ⟨_,mem i (by omega),Or.inr ?_⟩
      rw [(factor _ _ _ _ _).2, Nat.min_eq_left (show i ≤ l.length-1 by omega)]

theorem required (l s r : Txt) (fs : List Frame) (h : covers l s r fs) :
    max l.length r.length ≤ fs.length := by
  have u : (List.range r.length).map (west l s r) ⊆ fs.map headArm := by
    intro a m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨f,hf,x|y⟩ := h.2 _ (List.mem_append_left _ m)
    · exact List.mem_map.mpr ⟨_,hf,x.symm⟩
    · simp [tailArm,west] at y
  have v : (List.range l.length).map (east l s r) ⊆ fs.map tailArm := by
    intro a m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨f,hf,x|y⟩ := h.2 _ (List.mem_append_right _ m)
    · simp [headArm,east] at x
    · exact List.mem_map.mpr ⟨_,hf,y.symm⟩
  have z := distinct l s r
  rw [fields,List.nodup_append] at z
  have a := z.1.length_le_of_subset u
  have b := z.2.1.length_le_of_subset v
  simp at a b
  exact Nat.max_le.mpr ⟨b,a⟩

theorem certificate (l s r : Txt) (hl : l ≠ []) (hr : r ≠ [])
    (F : Family) (inside : ∀ c, F c → pool l s r c)
    {fs : List Frame} (all : covers l s r fs)
    (justified : ∀ f ∈ fs, ∃ c, F c ∧ c f) :
    Envelope59.exact F (stock l s r) := by
  apply (transfer l s r hl hr F inside).2.mpr
  intro d hd
  obtain ⟨f,hf,b⟩ := all.2 d hd
  obtain ⟨c,m,p⟩ := justified f hf
  exact ⟨_,m,_,p,b⟩

theorem minimum (l s r : Txt) (hl : l ≠ []) (hr : r ≠ []) :
    covers l s r (sample l s r) ∧ (sample l s r).length = max l.length r.length ∧
    ∀ fs, covers l s r fs → (sample l s r).length ≤ fs.length := by
  have e : (sample l s r).length = max l.length r.length := by simp [sample]
  exact ⟨enough _ _ _ hl hr,e,fun fs h => by rw [e]; exact required l s r fs h⟩
end Touch59
#print axioms Touch59.enough
#print axioms Touch59.required
#print axioms Touch59.certificate
#print axioms Touch59.minimum
