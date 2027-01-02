import Availability
import Permission

namespace S4History
open S4Menu S4Loss
variable {W Q R I H : Type} (read : W → Q → R) (ans : W → H → Prop)
    (xs : List W) (dep : I → Q → Bool) (masks : List (List I))

-- A released record is the whole answer set. A state may be reachable
-- without admitting a unique legal outcome.
def cell (s : List Q) (w z : W) := z ∈ xs ∧ sameOn read s w z
def exactGap (u : H → Prop) := ∀ i, ¬ u i

theorem leaf (s : List Q) (w : W) (m : w ∈ xs) :
    point read ans xs w s ↔ ¬Adaptive56.bad ans exactGap (cell read xs s w) := by
  have self : cell read xs s w w := ⟨m,fun _ _ => rfl⟩
  constructor
  · intro h bad
    apply bad.2
    rintro a ⟨⟨x,dx,ax⟩,no⟩
    apply no
    intro z dz
    exact (h x dx.1 dx.2 |>.symm.trans (h z dz.1 dz.2)) ▸ ax
  · intro ok z mz eq
    have e : exactGap (Adaptive56.gap ans (cell read xs s w)) :=
      Classical.byContradiction fun g => ok ⟨⟨w,self⟩,g⟩
    funext a
    apply propext
    have hit : cell read xs s w z := ⟨mz,eq⟩
    constructor
    · exact fun a1 => Classical.byContradiction fun n =>
        e a ⟨⟨w,self,a1⟩,fun p => n (p z hit)⟩
    · exact fun a1 => Classical.byContradiction fun n =>
        e a ⟨⟨z,hit,a1⟩,fun p => n (p w self)⟩

theorem bounds (s : List Q) (w : W) (m : w ∈ xs) :
    point read ans xs w s ↔ ∃ l u : H → Prop,
     (∀ z, cell read xs s w z → ∀ a, (l a → ans z a) ∧ (ans z a → u a)) ∧
       exactGap (fun a => u a ∧ ¬ l a) := by
  rw [leaf read ans xs s w m,Adaptive56.leafIff ans exactGap _
     (fun _ _ h e i hi => e i (h i hi))]
  exact ⟨fun h => h ⟨w,m,fun _ _ => rfl⟩,fun h _ => h⟩

-- Specialize R55 at one allowed reading per query. Costs still attach
-- to queried documents, not to the hidden sources. Loss and corruption
-- have different quantifiers.
theorem sourceCuts (menu s : List Q) (sub : s ⊆ menu) (k : Nat)
    (c : covers dep masks menu (2*k)) :
    batch (masked read dep) (fun w => ans w.1) (expand xs masks) s ↔
      ∀ t : Sources55.Test (I:=I) (fun x => x ∈ xs) ans k, ∃ q ∈ s,
        Sources55.survives (fun x => x ∈ xs) ans read (fun i j => dep i j = true)
           k (fun a b : Q => a = b) t q := by
  have f : Sources55.active (fun a b : Q => a = b) s = (fun q => q ∈ s) := by
    funext q
    simp [Sources55.active]
  rw [correction read dep xs masks ans menu s sub k c,← Sources55.transversal]
  unfold Sources55.good
  rw [f]

-- For one known erasure per source group the enumerated table really is
-- complete, even if a document has no duplicate. Unlisted group ids do
-- nothing on admissible questions.
theorem byGroups (group : Q → I) [DecidableEq I] (menu : List Q) :
    covers (fun i q => decide (i = group q))
      ([] :: (menu.map group).eraseDups.map (fun i => [i])) menu 1 := by
  constructor
  · intro u m
    rcases List.mem_cons.mp m with rfl|u
    · simp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    simp
  · rintro (_|⟨i,(_|⟨j,t⟩)⟩) e
    · exact ⟨[],List.mem_cons_self,fun _ _ u => u⟩
    · by_cases s : i ∈ menu.map group
      · exact ⟨[i],List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨i,List.mem_eraseDups.mpr s,rfl⟩),fun _ _ h => h⟩
      · refine ⟨[],List.mem_cons_self,?_⟩
        intro q m h
        have a : i = group q := by simpa [off] using h
        exact (s (List.mem_map.mpr ⟨q,m,a.symm⟩)).elim
    · simp at e

end S4History
