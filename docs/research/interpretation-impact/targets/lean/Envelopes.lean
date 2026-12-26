import Signed
namespace Envelopes
open Signed Forest35
variable {K Q C W V Y : Type}
inductive Flag where
  | unparsed | absent | mandatory | variableReading
  deriving Repr, DecidableEq

/-- A reading is one complete list of directed questions. Never pool before asking. -/
def flag (rs : List (List Q)) (hit : Q → Bool) : Flag :=
  if rs.isEmpty then .unparsed
  else if rs.all (fun r => r.any hit) then .mandatory
  else if rs.any (fun r => r.any hit) then .variableReading
  else .absent

def Hit (g : Q → Bool) (qs : List Q) := ∃ q ∈ qs, g q = true

def Judgement (rs : List (List Q)) (g : Q → Bool) : Flag → Prop
  | .unparsed => rs = []
  | .absent => rs ≠ [] ∧ ∀ r ∈ rs, ¬ Hit g r
  | .mandatory => rs ≠ [] ∧ ∀ r ∈ rs, Hit g r
  | .variableReading => (∃ r ∈ rs, Hit g r) ∧ (∃ r ∈ rs, ¬ Hit g r)

theorem correct (rs : List (List Q)) (g : Q → Bool) :
    Judgement rs g (flag rs g) := by
  have every : rs.all (fun r => r.any g) = true ↔ ∀ r ∈ rs, Hit g r := by
    simp only [List.all_eq_true,List.any_eq_true,Hit]
  have anyHit : rs.any (fun r => r.any g) = true ↔ ∃ r ∈ rs, Hit g r := by
    simp only [List.any_eq_true,Hit]
  unfold flag
  split
  · exact List.isEmpty_iff.mp (by assumption)
  next ne =>
    have hne := mt List.isEmpty_iff.mpr ne
    split
    · exact ⟨hne,every.mp (by assumption)⟩
    next hn =>
      split
      · refine ⟨anyHit.mp (by assumption),?_⟩
        apply Classical.byContradiction
        intro no
        exact hn (every.mpr fun r hr => Classical.byContradiction (fun n => no ⟨r,hr,n⟩))
      next none => exact ⟨hne,fun r hr h => none (anyHit.mpr ⟨r,hr,h⟩)⟩

theorem unique (rs : List (List Q)) (g : Q → Bool) {s t : Flag}
    (a : Judgement rs g s) (b : Judgement rs g t) : s = t := by
  have occ : rs ≠ [] → ∃ x, x ∈ rs := List.exists_mem_of_ne_nil _
  cases s <;> cases t <;> first | rfl | (simp only [Judgement] at a b; grind)

theorem iff_flag (rs : List (List Q)) (g : Q → Bool) (f : Flag) :
    flag rs g = f ↔ Judgement rs g f := by
  exact ⟨fun h => h ▸ correct rs g,fun h => unique rs g (correct rs g) h⟩

/-- Complete decisions for each analysis transfer to the external set only
    under an explicit directional coverage certificate. -/
theorem transfer (rs : List (List Q)) (truth : List Q → Prop)
    (cover : ∀ a, truth a → a ∈ rs) (hit : Q → Bool) :
    (flag rs hit = .mandatory → ∀ a, truth a → Hit hit a) ∧
    (flag rs hit = .absent → ∀ a, truth a → ¬ Hit hit a) := by
  exact ⟨fun h a ha => ((iff_flag ..).mp h).2 a (cover a ha),
    fun h a ha => ((iff_flag ..).mp h).2 a (cover a ha)⟩

theorem reflect_fork (rs : List (List Q)) (truth : List Q → Prop)
    (license : ∀ a ∈ rs, truth a) (hit : Q → Bool) (h : flag rs hit = .variableReading) :
    (∃ a, truth a ∧ Hit hit a) ∧ ∃ b, truth b ∧ ¬ Hit hit b := by
  obtain ⟨⟨a,ma,ha⟩,b,mb,hb⟩ := (iff_flag ..).mp h
  exact ⟨⟨a,license a ma,ha⟩,b,license b mb,hb⟩

theorem raw_must [DecidableEq C] (d : List (Tok K)) (word : Tok K → List C)
    (ok : Tree K → Bool) (r : Reading K Q) (s : List C) (hit : Goal Q → Bool) :
    flag (books d word ok r s) hit = .mandatory ↔
      (∃ t, licensed d word s t ∧ ok t = true) ∧
      ∀ t, licensed d word s t → ok t = true →
        ∃ g, Trace r t {} g ∧ hit g = true := by
  rw [iff_flag,Judgement]
  constructor
  · rintro ⟨ne,all⟩
    obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨t,l,v,_⟩ := (readings ..).mp ma
    refine ⟨⟨t,l,v⟩,?_⟩
    intro z h hz
    obtain ⟨g,i,a⟩ := all _ ((readings ..).mpr ⟨z,h,hz,rfl⟩)
    exact ⟨g,(path_iff ..).mp i,a⟩
  · rintro ⟨⟨t,l,v⟩,all⟩
    constructor
    · intro e
      have m := (readings d word ok r s (generate r t {})).mpr ⟨t,l,v,rfl⟩
      simp [e] at m
    · intro gs mem
      obtain ⟨z,h,hz,rfl⟩ := (readings ..).mp mem
      obtain ⟨g,path,b⟩ := all z h hz
      exact ⟨g,(path_iff ..).mpr path,b⟩

/-- Every reading needs a monetary target, yet the requested direction
    need not be the same in all of them. -/
theorem quantifier :
    let rs := [[false],[true]]
    flag rs (fun _ => true) = .mandatory ∧
    (∀ a : Bool, flag rs (fun x => x == a) = .variableReading) ∧
    ¬ ∃ a : Bool, ∀ xs ∈ rs, a ∈ xs := by
  intro rs
  refine ⟨by decide +revert,by decide +revert,?_⟩
  rintro ⟨a,h⟩
  have l := h [false] (by simp [rs])
  have u := h [true] (by simp [rs])
  simp at l u
  simp [l] at u

/-- For a fixed admissible fact domain, adequacy on every reading is exactly
    adequacy on its union for single-slot questions. No simultaneous answer is inferred. -/
theorem all_slots (rs : List (List Q)) (k : W → V) (eval : W → Q → Y) :
    (∀ a ∈ rs, Cover.Covers k eval (· ∈ a)) ↔
      Cover.Covers k eval (fun q => ∃ a ∈ rs, q ∈ a) := by
  constructor
  · rintro ok q ⟨a,m,i⟩
    exact ok a m q i
  · exact fun h a ma q i => h q ⟨a,ma,i⟩

/-- The omitted target and its path come from the source-side forest. -/
theorem witness [DecidableEq C] (d : List (Tok K)) (word : Tok K → List C)
    (ok : Tree K → Bool) (r : Reading K Q) (s : List C) (k : W → V)
    (eval : W → Goal Q → Y) (seen : Goal Q → Prop) (pass : Cover.Covers k eval seen)
    (gap : ¬ ∀ a ∈ books d word ok r s, Cover.Covers k eval (· ∈ a)) :
    ∃ g t, licensed d word s t ∧ ok t = true ∧ Trace r t {} g ∧ ¬ seen g ∧
      ∃ x y, k x = k y ∧ Cover.answers eval seen x = Cover.answers eval seen y ∧
        eval x g ≠ eval y g := by
  have miss := mt (all_slots (books d word ok r s) k eval).mpr gap
  obtain ⟨g,found,notSeen,xy⟩ := Cover.omitted k eval seen _ pass miss
  obtain ⟨t,l,v,h⟩ := (source_iff ..).mp found
  exact ⟨g,t,l,v,h,notSeen,xy⟩
end Envelopes

#print axioms Envelopes.correct
#print axioms Envelopes.unique
#print axioms Envelopes.iff_flag
#print axioms Envelopes.transfer
#print axioms Envelopes.reflect_fork
#print axioms Envelopes.raw_must
#print axioms Envelopes.quantifier
#print axioms Envelopes.all_slots
#print axioms Envelopes.witness
