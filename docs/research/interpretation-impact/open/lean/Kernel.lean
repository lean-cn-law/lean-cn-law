import Std

/- The feature alphabet, background record and verdict type need not be finite.
   Features are additions relative to that record. False means absent in a
   COMPLETE configuration; partial records are families of such configurations. -/
namespace OpenExt
abbrev State (X : Type) := X → Prop
def inside {X : Type} (u v : State X) : Prop := ∀ x, u x → v x
def fromList {X : Type} (l : List X) : State X := fun x => x ∈ l
def Small {X : Type} (w : State X) (k : Nat) : Prop :=
  ∃ l : List X, l.length ≤ k ∧ inside w (fromList l)
structure Rule (X : Type) where
  need : List X
  ban : List X
variable {X A : Type}
def Fires (p : Rule X) (w : State X) : Prop :=
  inside (fromList p.need) w ∧ ∀ x, x ∈ p.ban → ¬ w x
abbrev Rules (X A : Type) := A → Rule X → Prop
def Gives (R : Rules X A) (a : A) (w : State X) := ∃ p, R a p ∧ Fires p w
def Covers (D : State X → Prop) (S T : Rules X A) :=
  ∀ w, D w → ∀ a, Gives S a w → Gives T a w
def Test (D : State X → Prop) (S T : Rules X A) (P : State X → Prop) :=
  ∀ w, D w → P w → ∀ a, Gives S a w → Gives T a w
abbrev Probe (D : State X → Prop) (S T : Rules X A) (k : Nat) :=
  Test D S T (fun w => Small w k)

/-- A local certificate keeping T false while features are dropped.
    Only paths with all positive requirements present can need an exclusion. -/
def Blocks (T : Rules X A) (a : A) (w : State X) (b : List X) :=
  inside (fromList b) w ∧
  ∀ p, T a p → inside (fromList p.need) w → ∃ x, x ∈ p.ban ∧ (x ∈ b ∨ x ∈ p.need)

theorem block_iff (T : Rules X A) (a : A) (w : State X) (b : List X) :
    Blocks T a w b ↔ inside (fromList b) w ∧
      ∀ v, inside (fromList b) v → inside v w → ¬ Gives T a v := by
  constructor
  · rintro ⟨hb, hits⟩
    refine ⟨hb, ?_⟩
    rintro v hbv hvw ⟨p,hp,hn,off⟩
    obtain ⟨x,hx,hb'⟩ := hits p hp (fun i hi => hvw i (hn i hi))
    exact off x hx (hb'.elim (hbv x) (hn x))
  · rintro ⟨hb,stable⟩
    refine ⟨hb, ?_⟩
    intro p hp hn
    apply Classical.byContradiction
    intro miss
    apply stable (fun x => x ∈ b ∨ x ∈ p.need) (fun _ hx => Or.inl hx)
      (fun i h => h.elim (hb i) (hn i))
    exact ⟨p,hp,fun _ h => Or.inr h, fun i hi e => miss ⟨i,hi,e⟩⟩

def Width (S : Rules X A) (d : Nat) := ∀ a p, S a p → p.need.length ≤ d
def BlockBound (T : Rules X A) (k : Nat) :=
  ∀ a w, ¬ Gives T a w → ∃ b, b.length ≤ k ∧ Blocks T a w b

/-- Coupling is allowed. Only small positive seeds need a small feasible
    completion INSIDE the witness under consideration. -/
def Basis (D : State X → Prop) (n : Nat) (P : State X → Prop) :=
  ∀ w, D w → ∀ l : List X, l.length ≤ n → inside (fromList l) w →
    ∃ v, D v ∧ inside (fromList l) v ∧ inside v w ∧ P v
abbrev Restore (D : State X → Prop) (n k : Nat) :=
  Basis D n (fun v => Small v k)

theorem hereditary (D : State X → Prop) (n : Nat)
    (down : ∀ w, D w → ∀ v, inside v w → D v) : Restore D n n := by
  intro w hw l hl sub
  exact ⟨fromList l,down w hw _ sub,fun _ h => h,sub,l,hl,fun _ h => h⟩

theorem small_failure {D : State X → Prop} {S T : Rules X A} {d b : Nat} {P : State X → Prop}
    (src : Width S d) (dst : BlockBound T b) (shrink : Basis D (d+b) P)
    {w : State X} (hw : D w) {a : A} (ha : Gives S a w) (miss : ¬ Gives T a w) :
    ∃ v, D v ∧ inside v w ∧ P v ∧ Gives S a v ∧ ¬ Gives T a v := by
  obtain ⟨p,hp,hn,off⟩ := ha
  obtain ⟨l,hl,hb⟩ := dst a w miss
  obtain ⟨sub,stable⟩ := (block_iff T a w l).mp hb
  have bound : (p.need ++ l).length ≤ d + b := by
    rw [List.length_append]
    exact Nat.add_le_add (src a p hp) hl
  obtain ⟨v,hv,smallest,vw,tiny⟩ := shrink w hw _ bound
    (fun i hi => (List.mem_append.mp hi).elim (hn i) (sub i))
  refine ⟨v,hv,vw,tiny,⟨p,hp,?_,?_⟩,stable v ?_ vw⟩
  · exact fun i hi => smallest i (List.mem_append.mpr (Or.inl hi))
  · exact fun i hi vi => off i hi (vw i vi)
  · exact fun i hi => smallest i (List.mem_append.mpr (Or.inr hi))

theorem catalogue {D : State X → Prop} {S T : Rules X A} {d b : Nat} {P : State X → Prop}
    (src : Width S d) (dst : BlockBound T b) (shrink : Basis D (d+b) P) :
    Covers D S T ↔ Test D S T P := by
  constructor
  · exact fun h w hw _ => h w hw
  · intro test w hw a ha
    apply Classical.byContradiction
    intro miss
    obtain ⟨v,hv,_,tiny,hs,ht⟩ := small_failure src dst shrink hw ha miss
    exact ht (test v hv tiny a hs)

theorem cutoff {D : State X → Prop} {S T : Rules X A} {d b k : Nat}
    (src : Width S d) (dst : BlockBound T b) (shrink : Restore D (d+b) k) :
    Covers D S T ↔ Probe D S T k :=
  catalogue src dst shrink

/-- For an arbitrary number of rules it suffices to bound the number
    of distinct adverse features. -/
theorem finiteBans {T : Rules X A} {b : Nat}
    (cover : ∀ a, ∃ l : List X, l.length ≤ b ∧ ∀ p, T a p → ∀ x, x ∈ p.ban → x ∈ l) :
    BlockBound T b := by
  classical
  intro a w neg
  obtain ⟨l,hl,all⟩ := cover a
  refine ⟨l.filter (fun x => decide (w x)), Nat.le_trans (List.length_filter_le _ _) hl, ?_, ?_⟩
  · exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  · intro p hp hn
    apply Classical.byContradiction
    intro h
    apply neg
    refine ⟨p,hp,hn,?_⟩
    intro x hx hw
    exact h ⟨x,hx,Or.inl (List.mem_filter.mpr ⟨all p hp x hx,decide_eq_true hw⟩)⟩
def listRules (P : A → List (Rule X)) : Rules X A := fun a p => p ∈ P a

theorem finitePaths {P : A → List (Rule X)} {b : Nat}
    (cap : ∀ a, (P a).length ≤ b) : BlockBound (listRules P) b := by
  intro a w neg
  have aux : ∀ l : List (Rule X), (∀ p, p ∈ l → ¬ Fires p w) →
      ∃ s : List X, s.length ≤ l.length ∧ inside (fromList s) w ∧
        ∀ p, p ∈ l → inside (fromList p.need) w →
          ∃ x, x ∈ p.ban ∧ (x ∈ s ∨ x ∈ p.need) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[],Nat.le_refl _,by simp [inside,fromList],by simp⟩
    | cons p tail ih =>
      intro h
      obtain ⟨s,len,sub,hits⟩ := ih (fun q hq => h q (by simp [hq]))
      by_cases good : inside (fromList p.need) w
      · have hb : ∃ x, x ∈ p.ban ∧ w x := by
          apply Classical.byContradiction
          intro no
          exact h p (by simp) ⟨good,fun i hi wi => no ⟨i,hi,wi⟩⟩
        obtain ⟨x,hx,wx⟩ := hb
        refine ⟨x::s,by simpa using len,?_,?_⟩
        · intro i hi
          rcases List.mem_cons.mp hi with rfl | m
          · exact wx
          · exact sub i m
        · intro q hq hqn
          rcases List.mem_cons.mp hq with rfl | m
          · exact ⟨x,hx,Or.inl (by simp)⟩
          · obtain ⟨y,hy,ys⟩ := hits q m hqn
            exact ⟨y,hy,ys.imp (fun t => List.mem_cons.mpr (Or.inr t)) id⟩
      · refine ⟨s,Nat.le.step len,sub,?_⟩
        intro q hq hqn
        rcases List.mem_cons.mp hq with rfl | m
        · exact False.elim (good hqn)
        · exact hits q m hqn
  obtain ⟨s,len,sub,hits⟩ := aux (P a) (fun p hp fire => neg ⟨p,hp,fire⟩)
  exact ⟨s,Nat.le_trans len (cap a),sub,hits⟩
end OpenExt
