import Supports
namespace HistoryWindow
open Chronicle Supports
variable {R N : Type}

-- Inventory of potential revocations for the original identities ONLY.
def deaths (xs : List (Event R)) : R → Prop := dropped xs
def live (init dead : R → Prop) (r : R) := init r ∧ ¬ dead r
def good (g : Net R N) (init : R → Prop) (n : N) (d : R → Prop) :=
  Valid g (live init d) n

variable (g : Net R N) (init : R → Prop) (n : N)
theorem more {a b : R → Prop} (h : ∀ r, a r → b r)
    (u : good g init n b) : good g init n a :=
  enlarge g (a := live init b) (b := live init a)
    (fun r p => ⟨p.1,fun v => p.2 (h r v)⟩) u

theorem original (xs : List (Event R)) :
    Valid g (retained init xs) n ↔ good g init n (deaths xs) := by
  rw [retained_iff]
  rfl

def bracket (lo hi : R → Prop) (xs : List (Event R)) :=
  (∀ r, lo r → deaths xs r) ∧ (∀ r, deaths xs r → hi r)

def block (d : R → Prop) : Event R := (fun r => ¬ d r, fun _ => False)
theorem realizes (d : R → Prop) : deaths [block d] = d := by
  funext r
  apply propext
  simp [deaths,dropped,block]

-- No joint restrictions: the lower and upper envelopes are both attainable.
theorem sharp (lo hi : R → Prop) (sub : ∀ r, lo r → hi r) :
    ((∀ xs, bracket lo hi xs → Valid g (retained init xs) n) ↔ good g init n hi) ∧
    ((∃ xs, bracket lo hi xs ∧ Valid g (retained init xs) n) ↔ good g init n lo) := by
  have blo : bracket lo hi [block lo] := by
    unfold bracket
    rw [realizes]
    exact ⟨fun _ => id,sub⟩
  have bhi : bracket lo hi [block hi] := by
    unfold bracket
    rw [realizes]
    exact ⟨sub,fun _ => id⟩
  constructor
  · constructor
    · intro h
      have u := (original g init n _).1 (h _ bhi)
      rwa [realizes] at u
    · intro h xs b
      exact (original g init n xs).2 (more g init n b.2 h)
  · constructor
    · rintro ⟨xs,b,h⟩
      exact more g init n b.1 ((original g init n xs).1 h)
    · intro h
      refine ⟨_,blo,(original g init n _).2 ?_⟩
      rwa [realizes]

-- It is enough to confirm the events that hit every initial support.
theorem irreversible (xs : List (Event R)) (bad : ¬ Valid g (retained init xs) n)
    (ys : List (Event R)) (h : ∀ e ∈ xs, e ∈ ys) : ¬Valid g (retained init ys) n := by
  intro ok
  apply bad
  exact enlarge g (a := retained init ys) (b := retained init xs)
    (fun _ z => ⟨z.1,fun e m => z.2 e (h e m)⟩) ok

-- Each relevant credential can have an independent event inventory.
def scopedEqual (s : R → Prop) (a b : List (Event R)) :=
  ∀ r, s r → (deaths a r ↔ deaths b r)

theorem projection (s : R → Prop) (xs ys : List (Event R)) (h : scopedEqual s xs ys)
    (u : Valid g (fun r => s r ∧ retained init xs r) n) :
    Valid g (retained init ys) n := by
  rw [retained_iff] at u ⊢
  exact enlarge g (fun r p => ⟨p.2.1,fun v => p.2.2 ((h r p.1).2 v)⟩) u

-- Exact sufficiency for checking membership in a fixed observed set of deaths.
def consistent (seen d : R → Prop) (xs : List (Event R)) :=
  ∀ r, seen r → (deaths xs r ↔ d r)

theorem supportCertificate (seen d : R → Prop) :
    (∀ xs, consistent seen d xs → Valid g (retained init xs) n) ↔
      Valid g (fun r => init r ∧ seen r ∧ ¬ d r) n := by
  constructor
  · intro h
    let worst := fun r => ¬seen r ∨ d r
    have hc : consistent seen d [block worst] := by
      intro r member
      rw [realizes]
      exact or_iff_right (fun no => no member)
    have a := (original g init n _).1 (h _ hc)
    rw [realizes] at a
    exact enlarge g (a := live init worst)
      (fun r p => ⟨p.1,Classical.byContradiction fun k => p.2 (.inl k),
        fun t => p.2 (.inr t)⟩) a
  · intro h xs hc
    apply (original g init n _).2
    exact enlarge g (b := live init (deaths xs))
      (fun r p => ⟨p.1,fun y => p.2.2 ((hc r p.2.1).1 y)⟩) h

theorem lossCertificate (seen d : R → Prop) :
    (∀ xs, consistent seen d xs → ¬Valid g (retained init xs) n) ↔
      Cut g init (fun r => seen r ∧ d r) n := by
  constructor
  · intro h
    let least := fun r => seen r ∧ d r
    have hc : consistent seen d [block least] := by
      intro r m
      rw [realizes]
      exact and_iff_right m
    have v := (propagate g init _ n).1 (h _ hc)
    change Cut g init (deaths [block least]) n at v
    rwa [realizes] at v
  · intro h xs hc
    apply (propagate g init _ n).2
    intro s sub valid
    obtain ⟨r,m,w,x⟩ := h s sub valid
    exact ⟨r,m,(hc r w).2 x⟩

-- A positive certificate for arbitrary missing roots exists exactly for
-- a support made of confirmed continuously retained identities.
theorem ambiguity (seen d : R → Prop)
    (no : ¬ Valid g (fun r => init r ∧ seen r ∧ ¬ d r) n)
    (openPath : ¬ Cut g init (fun r => seen r ∧ d r) n) :
    ∃ a b, consistent seen d a ∧ consistent seen d b ∧
      Valid g (retained init a) n ∧ ¬Valid g (retained init b) n := by
  apply Classical.byContradiction
  intro h
  apply no
  apply (supportCertificate g init n seen d).1
  intro b hb
  apply Classical.byContradiction
  intro nb
  exact openPath ((lossCertificate g init n seen d).1
    (fun a ha u => h ⟨a,b,ha,hb,u,nb⟩))

-- For a restricted family of completions, retaining one fixed proof can be
-- stricter than soundness. Only sufficient bounds survive automatically.
theorem coupled :
    ∃ p : List (Event Bool) → Prop, (∃ h, p h) ∧
      (∀ h, p h → Valid alt (retained (fun _ => True) h) ()) ∧
      ¬Valid alt (fun r => ∀ h, p h → retained (fun _ => True) h r) () := by
  let event : Bool → Event Bool := fun b => ((fun r => r = b),fun _ => False)
  let p := fun h => ∃ b, h = [event b]
  refine ⟨p,⟨_,false,rfl⟩,?_,?_⟩
  · rintro _ ⟨b,rfl⟩
    exact .leaf (r := b) trivial ⟨trivial,fun e m => by
      have eq := List.mem_singleton.mp m
      rw [eq]⟩
  · intro h
    cases h with
    | leaf _ ok =>
      have a := (ok _ ⟨false,rfl⟩).2 (event false) List.mem_cons_self
      have b := (ok _ ⟨true,rfl⟩).2 (event true) List.mem_cons_self
      exact Bool.noConfusion (a.symm.trans b)
    | step f _ => exact f.elim
end HistoryWindow
