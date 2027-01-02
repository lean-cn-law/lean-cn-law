import TargetIndex

/- Reopening a target and having enough information to determine a new value
   are independent questions. V may itself be a complete set or a relation. -/
namespace Resolution
open Frontier TargetIndex
variable {W V F : Type}
def Image (D : W → Prop) (v : W → V) : V → Prop := fun y => ∃ w, D w ∧ v w = y
def Single (A : V → Prop) := ∃ y, A y ∧ ∀ z, A z → z = y
def Split (A : V → Prop) := ∃ y z, A y ∧ A z ∧ y ≠ z
def Gone (A : V → Prop) (old : V) := (∃ y, A y) ∧ ¬ A old

theorem single_iff {A : V → Prop} :
    Single A ↔ (∃ y, A y) ∧ ¬ Split A := by
  constructor
  · rintro ⟨y,h,f⟩
    exact ⟨⟨y,h⟩,fun ⟨_,_,u,v,n⟩ => n ((f _ u).trans (f _ v).symm)⟩
  · rintro ⟨⟨y,h⟩,n⟩
    exact ⟨y,h,fun z k => Classical.byContradiction fun p => n ⟨z,y,k,h,p⟩⟩

theorem image_single (D : W → Prop) (v : W → V) :
    Single (Image D v) ↔ Safe46.Live D ∧ ∀ x y, D x → D y → v x = v y := by
  constructor
  · rintro ⟨z,⟨w,d,_⟩,f⟩
    exact ⟨⟨w,d⟩,fun x y a b => (f _ ⟨x,a,rfl⟩).trans (f _ ⟨y,b,rfl⟩).symm⟩
  · rintro ⟨⟨x,h⟩,eq⟩
    refine ⟨v x,⟨x,h,rfl⟩,?_⟩
    rintro _ ⟨w,k,rfl⟩
    exact eq w x k h

theorem dichotomy (A : V → Prop) (old : V) (changed : Gone A old) :
    (Single A ∨ Split A) ∧ ¬ (Single A ∧ Split A) := by
  rw [single_iff]
  by_cases b : Split A
  · exact ⟨.inr b,fun h => h.1.2 b⟩
  · exact ⟨.inl ⟨changed.1,b⟩,fun h => b h.2⟩

-- The shortcut is sound on a binary range, or wherever a range proof
-- leaves at most one different admissible answer. Empty cases stay empty.
theorem binary_iff (R : V → Prop) (old : V) :
    (∀ A : V → Prop, (∀ v, A v → R v) → Gone A old → Single A) ↔
      ∀ x y, R x → R y → x ≠ old → y ≠ old → x = y := by
  constructor
  · intro h x y a b c d
    obtain ⟨z,_,e⟩ := h (fun v => v = x ∨ v = y)
      (by rintro _ (rfl|rfl) <;> assumption)
      ⟨⟨x,.inl rfl⟩,fun m => m.elim (Ne.symm c) (Ne.symm d)⟩
    exact (e x (.inl rfl)).trans (e y (.inr rfl)).symm
  · rintro h A sub ⟨⟨x,hx⟩,n⟩
    exact ⟨x,hx,fun y hy => h y x (sub y hy) (sub x hx)
      (fun e => n (e ▸ hy)) (fun e => n (e ▸ hx))⟩

theorem binary (A : Bool → Prop) (old : Bool) (g : Gone A old) : Single A := by
  apply (binary_iff (fun _ => True) old).mpr _ A (fun _ _ => trivial) g
  intro x y _ _ u v
  cases x <;> cases y <;> cases old <;> simp_all

-- Reconstruct enough of the colour partition for resolution, even when
-- the live and bad frontiers alone cannot discriminate the two situations.
theorem colours (D : W → Prop) (ban : W → Mask F) (v : W → V) (ix : V → Family F)
    (cert : ∀ y, Below (ix y) (material D ban (fun w => v w = y)) ∧
                  Below (material D ban (fun w => v w = y)) (ix y))
    (s : Mask F) : (fun y => May (ix y) s) = Image (Fibre D ban s) v :=
  funext fun y => propext ((all_colours D ban v ix).mpr cert y s)

def coarse (A : Nat → Prop) : Prop × Prop := (A 0, ∃ n, A n ∧ n ≠ 0)
def one : Nat → Prop := fun n => n = 1
def two : Nat → Prop := fun n => n = 1 ∨ n = 2

theorem same_invalidations : Gone one 0 ∧ Gone two 0 ∧ coarse one = coarse two ∧
    Single one ∧ Split two := by
  have a : Gone one 0 := ⟨⟨1,rfl⟩,by simp [one]⟩
  have b : Gone two 0 := ⟨⟨1,.inl rfl⟩,by simp [two]⟩
  have k : coarse one = coarse two := by
    apply Prod.ext
    · exact propext ⟨fun h => (a.2 h).elim,fun h => (b.2 h).elim⟩
    · exact propext ⟨fun _ => ⟨1,.inl rfl,by decide⟩,fun _ => ⟨1,rfl,by decide⟩⟩
  exact ⟨a,b,k,⟨1,rfl,fun _ e => e⟩,⟨1,2,.inl rfl,.inr rfl,by decide⟩⟩

theorem cannot_decode : ¬ ∃ decode : Prop × Prop → Prop, ∀ A,
    Gone A 0 → (decode (coarse A) ↔ Single A) := by
  rintro ⟨f,h⟩
  obtain ⟨a,b,k,c,d⟩ := same_invalidations
  have m := (h one a).mpr c
  rw [k] at m
  exact (single_iff.mp ((h two b).mp m)).2 d

-- A minimal information problem arises even after invalidation is certain.
-- Additional measurements are fixed before answers arrive.
def View {Q X : Type} (obs : Q → W → X) (s : Q → Prop) (u v : W) :=
  ∀ q, s q → obs q u = obs q v

theorem more_iff {Q X : Type} (D : W → Prop) (v : W → V)
    (obs : Q → W → X) (s : Q → Prop) :
    (∀ w, D w → Single (Image (fun u => D u ∧ View obs s u w) v)) ↔
    ∀ x y, D x → D y → v x ≠ v y → ∃ q, s q ∧ obs q x ≠ obs q y := by
  constructor
  · intro h x y a b n
    apply Classical.byContradiction
    intro m
    have same : View obs s x y := fun q qh =>
      Classical.byContradiction fun neq => m ⟨q,qh,neq⟩
    exact n ((image_single _ _ |>.mp (h y b)).2 x y ⟨a,same⟩ ⟨b,fun _ _ => rfl⟩)
  · intro h w a
    apply (image_single _ _).mpr
    refine ⟨⟨w,a,fun _ _ => rfl⟩,?_⟩
    rintro x y ⟨b,k⟩ ⟨c,l⟩
    apply Classical.byContradiction
    intro n
    obtain ⟨q,hq,d⟩ := h x y b c n
    exact d ((k q hq).trans (l q hq).symm)

end Resolution
