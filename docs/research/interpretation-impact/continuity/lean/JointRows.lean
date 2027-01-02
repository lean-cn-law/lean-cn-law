import Kernel

namespace JointRows
open OpenExt
variable {X J : Type} {S : Rules X J} {d b : Nat}

def stableAt (S : Rules X J) (w : State X) (js : List J) (xs : List X) :=
  inside (fromList xs) w ∧
  ∀ v, inside (fromList xs) v → inside v w →
    ∀ j ∈ js, Gives S j w ↔ Gives S j v

-- Keep one positive path, or a blocker for all paths to the same output.
theorem one (wd : Width S d) (bb : BlockBound S b) (w : State X) (j : J) :
    ∃ xs : List X, xs.length ≤ max d b ∧ stableAt S w [j] xs := by
  by_cases h : Gives S j w
  · obtain ⟨p,hp,on,off⟩ := h
    refine ⟨p.need,Nat.le_trans (wd _ _ hp) (Nat.le_max_left _ _),on,?_⟩
    intro v hv sub k hk
    have e : k = j := by simpa using hk
    subst k
    exact ⟨fun _ => ⟨p,hp,hv,fun x a t => off x a (sub x t)⟩,
      fun _ => ⟨p,hp,on,off⟩⟩
  · obtain ⟨l,len,hl⟩ := bb j w h
    obtain ⟨on,off⟩ := (block_iff S j w l).mp hl
    refine ⟨l,Nat.le_trans len (Nat.le_max_right _ _),on,?_⟩
    intro v hv sub k hk
    have e : k = j := by simpa using hk
    subst k
    exact ⟨fun hp => False.elim (h hp),fun hp => False.elim (off v hv sub hp)⟩

theorem together (wd : Width S d) (bb : BlockBound S b) (w : State X) (js : List J) :
    ∃ xs : List X, xs.length ≤ js.length * max d b ∧ stableAt S w js xs := by
  induction js with
  | nil => exact ⟨[],by simp,by simp [stableAt,inside,fromList]⟩
  | cons j js ih =>
    obtain ⟨a,la,sa,ha⟩ := one wd bb w j
    obtain ⟨t,lt,st,ht⟩ := ih
    refine ⟨a ++ t,?_,fun i h => (List.mem_append.mp h).elim (sa i) (st i),?_⟩
    · rw [List.length_append,List.length_cons,Nat.succ_mul]
      omega
    · intro v hv sub k hk
      rcases List.mem_cons.mp hk with h|h
      · exact ha v (fun i z => hv i (List.mem_append.mpr (.inl z))) sub k (by simp [h])
      · exact ht v (fun i z => hv i (List.mem_append.mpr (.inr z))) sub k h

def joint (D P : State X → Prop) (S : Rules X J) (js : List J) :=
  ∀ w, D w → ∃ v, D v ∧ P v ∧ ∀ j ∈ js, Gives S j w ↔ Gives S j v

theorem representatives {D P : State X → Prop}
    (wd : Width S d) (bb : BlockBound S b) (js : List J)
    (basis : Basis D (js.length * max d b) P) : joint D P S js := by
  intro w hw
  obtain ⟨xs,le,on,off⟩ := together wd bb w js
  obtain ⟨v,hv,has,sub,pv⟩ := basis w hw _ le on
  exact ⟨v,hv,pv,off v has sub⟩

-- A distinct witness is needed for each of the visible coordinates in
-- this family. No bound independent of the number of coordinates works.
def mirror (X : Type) : Rules X X := fun j p => p = ⟨[j],[]⟩
theorem reflects (v : State X) (j : X) : Gives (mirror X) j v ↔ v j := by
  constructor
  · rintro ⟨p,h,on,_⟩
    change p = ⟨[j],[]⟩ at h
    subst p
    exact on j (by simp [fromList])
  · exact fun h => ⟨⟨[j],[]⟩,rfl,by simpa [inside,fromList] using h,by simp⟩

theorem simple (X : Type) : Width (mirror X) 1 ∧ BlockBound (mirror X) 0 := by
  constructor
  · intro j p hp
    change p = ⟨[j],[]⟩ at hp
    subst p
    exact Nat.le_refl _
  · intro j w no
    refine ⟨[],Nat.le_refl _,(block_iff _ _ _ _).mpr ⟨by simp [inside,fromList],?_⟩⟩
    exact fun v _ sub yes => no ((reflects w j).2 (sub j ((reflects v j).1 yes)))

theorem sharp (js : List X) (nd : js.Nodup) (k : Nat) :
    joint (fun _ => True) (fun v => Small v k) (mirror X) js ↔ js.length ≤ k := by
  constructor
  · intro h
    obtain ⟨v,_,⟨l,len,sub⟩,agree⟩ := h (fun _ => True) trivial
    have inc : js ⊆ l := by
      intro j hj
      exact sub j ((reflects v j).1 ((agree j hj).1 ((reflects _ j).2 trivial)))
    exact Nat.le_trans (nd.length_le_of_subset inc) len
  · intro len w _
    refine ⟨fun x => w x ∧ x ∈ js,trivial,⟨js,len,fun _ h => h.2⟩,?_⟩
    intro j hj
    rw [reflects,reflects]
    exact ⟨fun h => ⟨h,hj⟩,fun h => h.1⟩
end JointRows
