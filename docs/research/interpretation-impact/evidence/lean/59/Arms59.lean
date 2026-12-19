import Unified59
namespace Arms59
open Share59 Address59 Surface59 Mask59
abbrev Arm := Bool × Mask
def west (l s r : Txt) (j : Nat) : Arm :=
  (true,select l (s ++ r.take (r.length-j)) (r.drop (r.length-j)))
def east (l s r : Txt) (i : Nat) : Arm :=
  (false,select (l.take i) (l.drop i ++ s) r)
def headArm (f : Frame) : Arm := (true,left f)
def tailArm (f : Frame) : Arm := (false,right f)
def hit (f : Frame) (a : Arm) : Prop := a = headArm f ∨ a = tailArm f
theorem factor (l s r : Txt) (i j : Nat) :
    headArm (frame l s r i j) = west l s r j ∧
    tailArm (frame l s r i j) = east l s r i := by
  simp [headArm,tailArm,frame,left,right,west,east,List.take_append_drop]
def fields (l s r : Txt) : List Arm :=
  (List.range r.length).map (west l s r) ++ (List.range l.length).map (east l s r)

theorem column (l s r : Txt) {i j : Nat} (hi : i < r.length) (hj : j < r.length)
    (e : west l s r i = west l s r j) : i = j := by
  have v := congrArg (fun a : Arm => (Restore59.chars (l ++ (s ++ r)) a.2 0).length) e
  have h (k : Nat) :
      Restore59.chars (l ++ (s ++ r)) (west l s r k).2 0 = l ++ r.drop (r.length-k) := by
    have u := Restore59.restore l (s ++ r.take (r.length-k)) (r.drop (r.length-k))
    simpa only [west,List.append_assoc,List.take_append_drop] using u
  simp only [h,List.length_append,List.length_drop] at v
  omega

theorem row (l s r : Txt) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (e : east l s r i = east l s r j) : i = j := by
  have v := congrArg (fun a : Arm => (Restore59.chars (l ++ (s ++ r)) a.2 0).length) e
  have h (k : Nat) :
      Restore59.chars (l ++ (s ++ r)) (east l s r k).2 0 = l.take k ++ r := by
    have u := Restore59.restore (l.take k) (l.drop k ++ s) r
    rw [← List.append_assoc,← List.append_assoc,List.take_append_drop] at u
    rw [List.append_assoc] at u
    exact u
  simp only [h,List.length_append,List.length_take] at v
  omega

theorem distinct (l s r : Txt) : (fields l s r).Nodup := by
  rw [fields,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · exact nodup_map_on _ _ List.nodup_range fun _ a _ b e =>
      column l s r (List.mem_range.mp a) (List.mem_range.mp b) e
  · exact nodup_map_on _ _ List.nodup_range fun _ a _ b e =>
      row l s r (List.mem_range.mp a) (List.mem_range.mp b) e
  · intro a h b g eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    subst b
    obtain ⟨i,_,bad⟩ := List.mem_map.mp g
    simp [east,west] at bad

theorem count (l s r : Txt) : (fields l s r).length = l.length + r.length := by
  simp [fields,Nat.add_comm]

theorem occurs (l s r : Txt) (hl : l ≠ []) (hr : r ≠ []) (a : Arm) :
    a ∈ fields l s r ↔ ∃ f, atCut l s r f ∧ hit f a := by
  simp only [fields,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨j,h,rfl⟩|⟨i,h,rfl⟩)
    · exact ⟨_,(coordinates l s r 0 j (List.length_pos_iff.mpr hl) h).1,
         Or.inl (factor _ _ _ _ _).1.symm⟩
    · exact ⟨_,(coordinates l s r i 0 h (List.length_pos_iff.mpr hr)).1,
         Or.inr (factor _ _ _ _ _).2.symm⟩
  · rintro ⟨f,m,k⟩
    obtain ⟨x,y,t⟩ := allCoordinates m
    unfold hit at k
    rcases k with rfl|rfl
    · exact Or.inl ⟨_,y,(factor _ _ _ _ _).1.symm.trans (congrArg headArm t)⟩
    · exact Or.inr ⟨_,x,(factor _ _ _ _ _).2.symm.trans (congrArg tailArm t)⟩
end Arms59
#print axioms Arms59.factor
#print axioms Arms59.column
#print axioms Arms59.row
#print axioms Arms59.distinct
#print axioms Arms59.count
#print axioms Arms59.occurs
