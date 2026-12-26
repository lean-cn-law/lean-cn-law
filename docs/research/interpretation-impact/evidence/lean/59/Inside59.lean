import Grammar59
namespace Inside59
open Surface59 Leaf59 Grammar59 Scan58
abbrev Cell := List Addr
abbrev Table := Nat → Nat → Cell

def Possible (g : Lang) (i : Nat) (t : Txt) (a : Addr) :=
  ∃ f, Parses g i t f ∧ a ∈ leaves f

def Live (g : Lang) (i : Nat) (t : Txt) := ∃ f, Parses g i t f

theorem hasLeaf (f : Form) : ∃ a, a ∈ leaves f := by
  induction f with
  | atom a => exact ⟨a,List.mem_cons_self⟩
  | fork g p q ih _ =>
    obtain ⟨a,ma⟩ := ih
    exact ⟨a,List.mem_append_left _ ma⟩

def exactCell (g : Lang) (i : Nat) (t : Txt) (xs : Cell) :=
  ∀ a, a ∈ xs ↔ Possible g i t a

theorem liveIff {g : Lang} {i : Nat} {t : Txt} {c : Cell} (ok : exactCell g i t c) :
    c ≠ [] ↔ Live g i t := by
  constructor
  · intro hn
    obtain ⟨a,ma⟩ : ∃ a, a ∈ c := by cases c with
      | nil => contradiction
      | cons a xs => exact ⟨a,List.mem_cons_self⟩
    obtain ⟨f,p,_⟩ := (ok _).mp ma
    exact ⟨f,p⟩
  · rintro ⟨f,p⟩ hz
    obtain ⟨a,ma⟩ := hasLeaf f
    have := (ok a).mpr ⟨f,p,ma⟩
    simp [hz] at this

def cross (x y : Cell) : Cell := if x ≠ [] ∧ y ≠ [] then x ++ y else []
theorem crossIff (a : Addr) (x y : Cell) :
    a ∈ cross x y ↔ x ≠ [] ∧ y ≠ [] ∧ (a ∈ x ∨ a ∈ y) := by
  cases x <;> cases y <;> simp [cross,or_assoc]

def seed (g : Lang) (i : Nat) (t : Txt) : Cell :=
  if t ≠ [] ∧ g.atomOk t = true then [(i,t.length)] else []
theorem seedIff (g : Lang) (i : Nat) (t : Txt) (a : Addr) :
    a ∈ seed g i t ↔ t ≠ [] ∧ g.atomOk t = true ∧ a = (i,t.length) := by
  unfold seed
  split <;> simp_all

def step (g : Lang) (tab : Table) (i : Nat) (t : Txt) : Cell :=
  (seed g i t ++ g.signs.flatMap fun op =>
    (cuts t op.1).flatMap fun lr =>
      cross (tab i lr.1.length) (tab (i+lr.1.length+op.1.length) lr.2.length)).eraseDups

def Ready (g : Lang) (tab : Table) (src : Txt) (n : Nat) :=
  ∀ i w, Occurs src i w → w.length ≤ n → exactCell g i w (tab i w.length)

theorem sub {g : Lang} {tab : Table} {src : Txt} {n i : Nat} {x s y : Txt}
    (good : Ready g tab src n) (whereAt : Occurs src i (x ++ (s ++ y)))
    (room : (x ++ (s ++ y)).length ≤ n+1) (ns : s ≠ []) :
    exactCell g i x (tab i x.length) ∧
    exactCell g (i+x.length+s.length) y (tab (i+x.length+s.length) y.length) := by
  obtain ⟨l,r,hl,hr⟩ := whereAt
  have P := List.length_pos_iff.mpr ns
  simp only [List.length_append] at room
  exact ⟨good _ _ ⟨l,s++(y++r),hl,by simp [hr]⟩ (by omega),
    good _ _ ⟨(l++x)++s,r,by simp [hl,Nat.add_assoc],by simp [hr]⟩ (by omega)⟩

theorem correctStep {g : Lang} {tab : Table} {src : Txt} {n i : Nat} {t : Txt}
    (good : Ready g tab src n) (whereAt : Occurs src i t) (room : t.length ≤ n+1) :
    exactCell g i t (step g tab i t) := by
  intro a
  rw [step,List.mem_eraseDups,List.mem_append,seedIff]
  constructor
  · rintro (⟨ne,h,rfl⟩|m)
    · exact ⟨_,.one i t ne h,List.mem_cons_self⟩
    · obtain ⟨⟨s,o⟩,mo,k⟩ := List.mem_flatMap.mp m
      obtain ⟨⟨l,r⟩,ms,hit⟩ := List.mem_flatMap.mp k
      obtain ⟨ns,eq⟩ := (splitIff t s l r).mp ms
      subst t
      obtain ⟨il,ir⟩ := sub good whereAt room ns
      obtain ⟨lc,rc,b⟩ := (crossIff _ _ _).mp hit
      rcases b with u|u
      · obtain ⟨p,hp,e⟩ := (il a).mp u
        obtain ⟨q,hq⟩ := (liveIff ir).mp rc
        exact ⟨_,.two i _ _ _ o p q mo ns hp hq,List.mem_append_left _ e⟩
      · obtain ⟨p,hp⟩ := (liveIff il).mp lc
        obtain ⟨q,hq,e⟩ := (ir a).mp u
        exact ⟨_,.two i _ _ _ o p q mo ns hp hq,List.mem_append_right _ e⟩
  · rintro ⟨f,h,m⟩
    cases h with
    | one _ t ne v => exact .inl ⟨ne,v,List.mem_singleton.mp m⟩
    | two _ l s r o p q mo ns hp hq =>
      obtain ⟨il,ir⟩ := sub good whereAt room ns
      refine .inr (List.mem_flatMap.mpr ⟨(s,o),mo,List.mem_flatMap.mpr
        ⟨(l,r),(splitIff _ _ _ _).mpr ⟨ns,rfl⟩,(crossIff _ _ _).mpr ⟨(liveIff il).mpr ⟨p,hp⟩,
          (liveIff ir).mpr ⟨q,hq⟩,?_⟩⟩⟩)
      rcases List.mem_append.mp m with e|e
      · exact .inl ((il _).mpr ⟨p,hp,e⟩)
      · exact .inr ((ir _).mpr ⟨q,hq,e⟩)
end Inside59
#print axioms Inside59.hasLeaf
#print axioms Inside59.liveIff
#print axioms Inside59.crossIff
#print axioms Inside59.seedIff
#print axioms Inside59.sub
#print axioms Inside59.correctStep
