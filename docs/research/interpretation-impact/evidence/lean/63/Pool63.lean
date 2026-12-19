import Bits54
/-!
Unknown nonempty licence pool. A fact is fixed. Each interpretation gives
one JOINT value, possibly itself a set. No assumption of lawful coverage is
smuggled in: here the possible pools are *all* nonempty subfamilies.
-/
namespace Pool63
variable {W G : Type} {k b : Nat}
abbrev Pool (m : W → Prop) := {s : W → Prop // (∃ w, s w) ∧ (∀ w, s w → m w)}
def out {m : W → Prop} (f : W → G) (s : Pool m) (g : G) :=
  ∃ w, s.val w ∧ f w = g

structure Chart (m : W → Prop) (f : W → G) (row : Fin k → G) : Prop where
  sound : ∀ i, ∃ w, m w ∧ f w = row i
  cover : ∀ w, m w → ∃ i, row i = f w
  inject : ∀ i j, row i = row j → i = j

variable {m : W → Prop} {f : W → G} {row : Fin k → G}

theorem power (r : G → Prop) :
    (∃ s : Pool m, out f s = r) ↔
      (∃ g, r g) ∧ (∀ g, r g → ∃ w, m w ∧ f w = g) := by
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨w,u⟩ := s.property.1
    exact ⟨⟨_,w,u,rfl⟩,fun _ ⟨v,h,e⟩ => ⟨v,s.property.2 v h,e⟩⟩
  · rintro ⟨⟨g,u⟩,h⟩
    obtain ⟨w,a,b⟩ := h g u
    let s : Pool m := ⟨fun v => m v ∧ r (f v),⟨w,a,b.symm ▸ u⟩,fun _ p => p.1⟩
    refine ⟨s,funext fun z => propext ?_⟩
    constructor
    · rintro ⟨v,q,rfl⟩
      exact q.2
    · intro t
      obtain ⟨v,p,e⟩ := h z t
      exact ⟨v,⟨p,e.symm ▸ t⟩,e⟩

abbrev Mask (k : Nat) := Fin (2^k-1)
def bit (a : Mask k) (i : Fin k) := (a.val+1).testBit i.val = true

theorem limit (a : Mask k) : a.val+1 < 2^k := by
  have := a.isLt
  omega

theorem distinct (a c : Mask k) (e : ∀ i, bit a i ↔ bit c i) : a = c := by
  apply Fin.ext
  apply Nat.succ.inj
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < k
  · exact Bool.eq_iff_iff.mpr (e ⟨i,h⟩)
  · have s := Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_gt h)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (limit a) s),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (limit c) s)]

theorem present (a : Mask k) : ∃ i, bit a i := by
  apply Classical.byContradiction
  intro n
  have z : a.val+1 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases h : i < k
    · apply Bool.eq_false_iff.mpr
      exact fun t => n ⟨⟨i,h⟩,t⟩
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (limit a)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))
  omega

theorem paint (p : Fin k → Prop) :
    ∃ a : Nat, a < 2^k ∧ ∀ i, a.testBit i.val = true ↔ p i := by
  classical
  induction k with
  | zero => exact ⟨0,by decide,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨a,n,r⟩ := ih (fun i => p i.succ)
    let b := if p 0 then 1 else 0
    have le : b ≤ 1 := by unfold b; split <;> decide
    refine ⟨2*a+b,by rw [Nat.pow_succ]; omega,?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Nat.testBit_zero,b]
      split <;> simp_all <;> omega
    · have h : (2*a+b)/2 = a := by omega
      have t : (2*a+b).testBit (j.val+1) = a.testBit j.val := by
        rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
          Nat.pow_succ',← Nat.div_div_eq_div_mul,h]
      exact Iff.trans (iff_of_eq (congrArg (· = true) t)) (r j)

theorem nonzero (p : Fin k → Prop) (h : ∃ i, p i) :
    ∃ a : Mask k, ∀ i, bit a i ↔ p i := by
  obtain ⟨n,l,s⟩ := paint p
  obtain ⟨i,u⟩ := h
  have nz : 0 < n := by
    have q := (s i).mpr u
    cases n
    · simp at q
    · omega
  refine ⟨⟨n-1,by omega⟩,?_⟩
  intro j
  change (n-1+1).testBit j.val = true ↔ _
  rw [Nat.sub_add_cancel nz]
  exact s j

def patch (row : Fin k → G) (z : Mask k) (g : G) :=
  ∃ i, bit z i ∧ row i = g

theorem represented (t : Chart m f row) (z : Mask k) :
    ∃ s : Pool m, out f s = patch row z := by
  apply (power _).mpr
  obtain ⟨i,u⟩ := present z
  exact ⟨⟨_,i,u,rfl⟩,fun _ ⟨j,_,e⟩ => e ▸ t.sound j⟩

noncomputable def sample (t : Chart m f row) (z : Mask k) : Pool m :=
  Classical.choose (represented t z)

theorem image (t : Chart m f row) (z : Mask k) :
    out f (sample t z) = patch row z := Classical.choose_spec (represented t z)

theorem unique (t : Chart m f row) : Bits54.distinct (out f) (sample t) := by
  intro a c h
  rw [image,image] at h
  have key (z : Mask k) (i) : patch row z (row i) ↔ bit z i := by
    exact ⟨fun ⟨j,b,e⟩ => (t.inject j i e) ▸ b,fun b => ⟨i,b,rfl⟩⟩
  apply distinct
  intro i
  rw [← key a,← key c,h]

theorem onto (t : Chart m f row) : Bits54.covers (out f) (sample t) := by
  intro s
  obtain ⟨w,u⟩ := s.property.1
  obtain ⟨i,e⟩ := t.cover w (s.property.2 w u)
  obtain ⟨a,v⟩ := nonzero (fun j => out f s (row j)) ⟨i,w,u,e.symm⟩
  refine ⟨a,?_⟩
  rw [image]
  funext g
  apply propext
  constructor
  · rintro ⟨j,q,rfl⟩
    exact (v j).mp q
  · rintro ⟨z,h,rfl⟩
    obtain ⟨j,b'⟩ := t.cover z (s.property.2 z h)
    exact ⟨j,(v j).mpr ⟨z,h,b'.symm⟩,b'⟩

theorem capacity (t : Chart m f row) :
    Bits54.channel (W:=Pool m) (out f) b ↔ 2^k-1 ≤ 2^b :=
  Bits54.capacity _ _ (onto t) (unique t)

theorem sharp (t : Chart m f row) (two : 2 ≤ k) :
    Bits54.channel (W:=Pool m) (out f) b ↔ k ≤ b := by
  rw [capacity t]
  constructor
  · intro l
    apply Nat.le_of_not_gt
    intro less
    have lo := Nat.pow_le_pow_right (by decide : 2 > 0)
      (show 1 ≤ k-1 by omega)
    have hi := Nat.pow_le_pow_right (by decide : 2 > 0)
      (show b ≤ k-1 by omega)
    have eq : 2^k = 2^(k-1)*2 := by
      rw [← Nat.pow_succ, show (k-1).succ = k by omega]
    omega
  · exact fun h => Nat.le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) h)
end Pool63
