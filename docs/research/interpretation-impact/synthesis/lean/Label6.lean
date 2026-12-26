import Paint
/- A verified finite-role checker. None denotes a role not hit by a
   failure, not a single class of all unaffected roles. -/
namespace S6
abbrev Tag (I : Type) (k : Nat) := I → Option (Fin k)
variable {I : Type}
section
variable [DecidableEq I]

def tags (k : Nat) : List I → List (Tag I k)
  | [] => [fun _ => none]
  | i :: is => (tags k is).flatMap fun f =>
      (none :: (List.finRange k).map some).map fun v =>
        fun j => if j = i then v else f j

theorem enumerate {k : Nat} (f : Tag I k) (is : List I) :
    ∃ g ∈ tags k is, ∀ i ∈ is, g i = f i := by
  induction is with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons i l ih =>
    obtain ⟨g,m,v⟩ := ih
    have q : f i ∈ none :: (List.finRange k).map some := by
      cases f i with
      | none => exact List.mem_cons_self
      | some c => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c,by simp,rfl⟩)
    refine ⟨_,List.mem_flatMap.mpr ⟨g,m,List.mem_map.mpr ⟨f i,q,rfl⟩⟩,?_⟩
    intro j h
    change (if j = i then f i else g j) = f j
    split
    · rename_i h; rw [h]
    · rename_i u
      exact v j ((List.mem_cons.mp h).resolve_left u)

end
structure Spec (I : Type) where
  same : List (I × I)
  apart : List (I × I)
namespace Spec
variable (p : Spec I)
def file : File I :=
  ⟨fun i j => (i,j) ∈ p.same,fun i j => (i,j) ∈ p.apart⟩
def ends (l : List (I × I)) := l.flatMap fun ij => [ij.1,ij.2]
def all := ends p.same ++ ends p.apart

theorem endpoints (l : List (I × I)) (i j : I) (m : (i,j) ∈ l) :
    i ∈ ends l ∧ j ∈ ends l :=
  ⟨List.mem_flatMap.mpr ⟨_,m,by simp⟩,List.mem_flatMap.mpr ⟨_,m,by simp⟩⟩
theorem pos (i j : I) (m : p.file.same i j) : i ∈ p.all ∧ j ∈ p.all := by
  obtain ⟨u,v⟩ := endpoints _ i j m
  exact ⟨List.mem_append_left _ u,List.mem_append_left _ v⟩
theorem neg (i j : I) (m : p.file.apart i j) : i ∈ p.all ∧ j ∈ p.all := by
  obtain ⟨u,v⟩ := endpoints _ i j m
  exact ⟨List.mem_append_right _ u,List.mem_append_right _ v⟩

variable {k : Nat}
def loyal (g : Tag I k) := p.same.all fun ij => g ij.1 == g ij.2
def proper (g : Tag I k) := p.apart.all fun ij =>
    (g ij.1).isNone || !(g ij.1 == g ij.2)
theorem loyal_iff (g : Tag I k) :
    p.loyal g = true ↔ ∀ i j, p.file.same i j → g i = g j := by
  simp only [loyal,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h i j => h (i,j),fun h ⟨i,j⟩ => h i j⟩

theorem along {g : Tag I k} (h : p.loyal g = true)
    {i j} (u : p.file.Path i j) : g i = g j := by
  induction u with
  | here _ => rfl
  | edge e => exact (p.loyal_iff g).mp h _ _ e
  | back _ ih => exact ih.symm
  | next _ _ ih ih' => exact ih.trans ih'

def sane [DecidableEq I] := p.apart.all fun ij =>
  (tags 1 p.all.eraseDups).any fun g => p.loyal g && !(g ij.1 == g ij.2)

-- Two colours (marked versus unmarked) are enough for one
-- separation at a time; they are not required to work simultaneously.
theorem consistent [DecidableEq I] : p.sane = true ↔ p.file.OK := by
  classical
  simp only [sane,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    beq_eq_false_iff_ne]
  constructor
  · intro test i j bad path
    obtain ⟨_,_,li,d⟩ := test (i,j) bad
    exact d (p.along li path)
  · rintro ok ⟨i,j⟩ m
    let f : Tag I 1 := fun x => if p.file.Path i x then some 0 else none
    obtain ⟨g,gm,rep⟩ := enumerate f p.all.eraseDups
    have c : ∀ x ∈ p.all, g x = f x := fun x h => rep x (by simpa using h)
    refine ⟨g,gm,(p.loyal_iff g).mpr ?_,?_⟩
    · intro x y e
      obtain ⟨a,b⟩ := p.pos x y e
      have u : p.file.Path i x ↔ p.file.Path i y :=
        ⟨fun h => .next h (.edge e),fun h => .next h (.back (.edge e))⟩
      rw [c x a,c y b]
      simp only [f,u]
    · obtain ⟨a,b⟩ := p.neg i j m
      change g i ≠ g j
      simp [c i a,c j b,f,File.Path.here,ok i j m]

def mark (g : Tag I k) (i : I) (c : Fin k) := g i = some c
theorem proper_iff (g : Tag I k) :
    p.proper g = true ↔ ∀ i j c, p.file.apart i j → mark g i c → ¬mark g j c := by
  simp only [proper,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne]
  constructor
  · intro h i j c m a b
    have u : (g i).isNone = true ∨ g i ≠ g j := h (i,j) m
    rcases u with x | y
    · rw [show g i = some c from a] at x
      contradiction
    · exact y (Eq.trans a (Eq.symm b))
  · rintro h ⟨i,j⟩ m
    change (g i).isNone = true ∨ g i ≠ g j
    cases t : g i with
    | none => exact .inl rfl
    | some c => exact .inr (fun q => h i j c m t q.symm)

theorem paint (g : Tag I k) (l : p.loyal g = true) (d : p.proper g = true) :
    p.file.Paint (mark g) :=
  ⟨fun _ _ _ a t => (p.along l a).symm.trans t,
    fun _ _ _ a b => Option.some.inj (Eq.trans (Eq.symm a) b),
    (p.proper_iff g).mp d⟩

variable [DecidableEq I]
def masks (is : List I) (n : Nat) :=
  (tags n (p.all ++ is).eraseDups).filter fun f => p.loyal f && p.proper f

theorem represent {f : I → Fin k → Prop} (m : p.file.Paint f) (is : List I) :
    ∃ g ∈ p.masks is k, ∀ i ∈ is, ∀ c, mark g i c ↔ f i c := by
  classical
  let t : Tag I k := fun i =>
    if h : ∃ c, f i c then some (Classical.choose h) else none
  obtain ⟨g,u,v⟩ := enumerate t (p.all ++ is).eraseDups
  have rep : ∀ i ∈ p.all ++ is, ∀ c, mark g i c ↔ f i c := by
    intro i a c
    unfold mark
    rw [v i (by simpa using a)]
    dsimp [t]
    split
    · rename_i h
      rw [Option.some.injEq]
      have e := Classical.choose_spec h
      exact ⟨fun z => z ▸ e, m.2.1 i _ c e⟩
    · rename_i h
      exact ⟨fun o => by contradiction,fun o => (h ⟨_,o⟩).elim⟩
  have copy : ∀ i ∈ p.all, ∀ c, g i = some c ↔ f i c :=
    fun i a => rep i (List.mem_append_left _ a)
  refine ⟨g,List.mem_filter.mpr ⟨u,?_⟩,fun i a => rep i (List.mem_append_right _ a)⟩
  rw [Bool.and_eq_true]
  refine ⟨(p.loyal_iff g).mpr ?_,(p.proper_iff g).mpr ?_⟩
  · intro i j h
    obtain ⟨a,b⟩ := p.pos i j h
    have both : ∀ c, g i = some c ↔ g j = some c := fun c =>
      (copy i a c).trans ((Iff.intro (m.1 i j c (.edge h))
        (m.1 j i c (.back (.edge h)))).trans (copy j b c).symm)
    cases e : g i with
    | none =>
      cases q : g j with
      | none => rfl
      | some c => have x := e.symm.trans ((both c).mpr q); contradiction
    | some c => exact ((both c).mp e).symm
  · intro i j c h a b
    obtain ⟨x,y⟩ := p.neg i j h
    exact m.2.2 i j c h ((copy i x c).mp a) ((copy j y c).mp b)
end Spec
end S6
