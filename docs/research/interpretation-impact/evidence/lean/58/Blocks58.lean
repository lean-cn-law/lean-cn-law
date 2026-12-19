import Family58
namespace Blocks58
open External57 Family58
variable {X W V : Type} (u : List X) (cs : List (List X))

-- The upper universe is externally justified. A block means at least
-- one witness is present. Non-asked blocks contribute no observations.
def mark : Option (List X) → X → Prop
  | none => fun x => x ∉ u
  | some d => fun x => d ∈ u::cs ∧ x ∈ d
def yes : Option (List X) → Prop
  | none => False
  | some d => d ∈ u::cs

abbrev fits := Fits (mark u cs) (yes u cs)
abbrev live := Live (mark u cs) (yes u cs)
abbrev spectrum (r : X → W → V) := Family58.full (mark u cs) (yes u cs) r

theorem fitsIff (s : X → Prop) : fits u cs s ↔
    (∀ x, s x → x ∈ u) ∧ (∃ x, s x) ∧ ∀ c ∈ cs, ∃ x ∈ c, s x := by
  constructor
  · intro f
    have mem : ∀ x, s x → x ∈ u := fun x h =>
      Classical.byContradiction fun no => (f none).mpr ⟨x,h,no⟩
    obtain ⟨x,sx,_⟩ := (f (some u)).mp List.mem_cons_self
    refine ⟨mem,⟨x,sx⟩,?_⟩
    intro c mc
    obtain ⟨y,sy,_,my⟩ := (f (some c)).mp (List.mem_cons_of_mem _ mc)
    exact ⟨y,my,sy⟩
  · rintro ⟨mem,⟨x,sx⟩,blocks⟩ q
    cases q with
    | none => exact ⟨False.elim,fun ⟨y,hy,bad⟩ => bad (mem y hy)⟩
    | some c =>
      constructor
      · intro p
        rcases List.mem_cons.mp p with rfl|mc
        · exact ⟨x,sx,p,mem _ sx⟩
        · obtain ⟨y,my,sy⟩ := blocks c mc
          exact ⟨y,sy,p,my⟩
      · exact fun ⟨_,_,p,_⟩ => p

theorem upper (x : X) : Up (mark u cs) (yes u cs) x ↔ x ∈ u := by
  constructor
  · exact fun hx => Classical.byContradiction fun no => hx none no
  · intro mem q
    cases q with
    | none => exact fun no => no mem
    | some => exact fun a => a.1

theorem block (r : X → Prop) : Traps (mark u cs) (yes u cs) r ↔
    ∃ c ∈ u::cs, ∀ x ∈ u, x ∈ c → r x := by
  constructor
  · rintro ⟨q,hq,p⟩
    cases q with
    | none => exact False.elim hq
    | some c => exact ⟨c,hq,fun x mx mc => p x ((upper u cs x).mpr mx) ⟨hq,mc⟩⟩
  · rintro ⟨c,p,j⟩
    exact ⟨some c,p,fun x ux mc => j x ((upper u cs x).mp ux) mc.2⟩

variable [DecidableEq X]
def feasible : Bool := (u::cs).all fun c => u.any fun x => decide (x ∈ c)

theorem feasibleIff : feasible u cs = true ↔ live u cs := by
  simp only [feasible,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro ok
    refine ⟨fun x => x ∈ u,(fitsIff u cs _).mpr ⟨fun _ h => h,?_,?_⟩⟩
    · obtain ⟨x,m,_⟩ := ok u List.mem_cons_self
      exact ⟨x,m⟩
    · intro c mc
      obtain ⟨y,my,h⟩ := ok c (List.mem_cons_of_mem _ mc)
      exact ⟨y,h,my⟩
  · rintro ⟨s,h⟩ c mc
    obtain ⟨x,sx,_,mx⟩ := (h (some c)).mp mc
    exact ⟨x,(fitsIff u cs _).mp h |>.1 x sx,mx⟩

variable [DecidableEq V] (r : X → W → V)
def certain (a : W) (v : V) : Bool :=
  (u::cs).any fun c => u.all fun y => decide (y ∉ c ∨ r y a = v)

theorem certIff (a : W) (v : V) : certain u cs r a v = true ↔
    Traps (mark u cs) (yes u cs) (fun y => r y a = v) := by
  simp only [certain,List.any_eq_true,List.all_eq_true,decide_eq_true_eq,block]
  constructor
  · rintro ⟨c,m,p⟩
    exact ⟨c,m,fun x h j => (p x h).resolve_left (fun bad => bad j)⟩
  · rintro ⟨c,m,p⟩
    refine ⟨c,m,?_⟩
    intro x h
    by_cases mc : x ∈ c
    · exact .inr (p x h mc)
    · exact .inl mc

def forward (a b : W) : Bool :=
  u.all fun x => decide (r x a = r x b) || certain u cs r b (r x a)

def same (a b : W) : Bool := forward u cs r a b && forward u cs r b a

theorem forwardIff (a b : W) : forward u cs r a b = true ↔
    Incl (mark u cs) (yes u cs) r a b := by
  rw [transfer]
  simp only [forward,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,certIff,upper]

theorem sameIff (a b : W) : same u cs r a b = true ↔
    spectrum u cs r a = spectrum u cs r b := by
  simp only [same,Bool.and_eq_true,forwardIff,spectrum,equalIff]

-- Determinacy across models at one point is another question.
def known (a : W) : Bool := u.all fun x => certain u cs r a (r x a)

theorem knownIff (ok : feasible u cs = true) (a : W) : known u cs r a = true ↔
    ∀ i j, spectrum u cs r a i = spectrum u cs r a j := by
  rw [spectrum,uniqueAt _ _ _ ((feasibleIff u cs).mp ok)]
  simp only [known,List.all_eq_true,certIff,upper]
end Blocks58
#print axioms Blocks58.fitsIff
#print axioms Blocks58.upper
#print axioms Blocks58.block
#print axioms Blocks58.feasibleIff
#print axioms Blocks58.certIff
#print axioms Blocks58.forwardIff
#print axioms Blocks58.sameIff
#print axioms Blocks58.knownIff
