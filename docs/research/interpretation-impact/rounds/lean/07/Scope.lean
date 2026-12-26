namespace Expansion
open Ground Complete Robust
variable {F I : Type} {n : Nat}
def add (d : Problem F I n) (extra : F → List I) : Problem F I n :=
  { d with readings := fun f => d.readings f ++ extra f }

theorem validAdd (d : Problem F I n) (extra : F → List I) (ok : valid d) :
    valid (add d extra) := by
  refine ⟨ok.1,?_⟩
  intro f hf
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (ok.2 f hf)
  exact List.ne_nil_of_mem (List.mem_append_left (extra f) hi)

theorem traceAdd (d : Problem F I n) (extra : F → List I) (f : F) (i : I) (s : Marks n) :
    reach (add d extra) f i s ↔ reach d f i s ∨
      (f ∈ d.facts ∧ i ∈ extra f ∧ extension (d.net f i) (den s)) := by
  simp only [reach,add,List.mem_append]
  constructor
  · rintro ⟨hf,ho|hn,he⟩
    · exact .inl ⟨hf,ho,he⟩
    · exact .inr ⟨hf,hn,he⟩
  · rintro (⟨hf,ho,he⟩|⟨hf,hn,he⟩)
    · exact ⟨hf,.inl ho,he⟩
    · exact ⟨hf,.inr hn,he⟩

def breaker (d : Problem F I n) (extra : F → List I) (v : Bool) : Prop :=
  ∃ f ∈ d.facts, ∃ i ∈ extra f, ∃ s, extension (d.net f i) (den s) ∧ d.win f i s ≠ v

theorem delta (d : Problem F I n) (extra : F → List I) (v : Bool) (old : robust d v) :
    robust (add d extra) v ↔ ¬ breaker d extra v := by
  constructor
  · rintro h ⟨f,hf,i,hi,s,he,hne⟩
    exact hne (h.2 f i s ((traceAdd ..).mpr (.inr ⟨hf,hi,he⟩)))
  · intro no
    refine ⟨validAdd _ _ old.1,?_⟩
    intro f i s h
    rcases (traceAdd ..).mp h with orig|⟨hf,hi,he⟩
    · exact old.2 f i s orig
    · exact Classical.byContradiction fun ne => no ⟨f,hf,i,hi,s,he,ne⟩

theorem retains (d : Problem F I n) (extra : F → List I) (v : Bool) :
    possibleResult d v → possibleResult (add d extra) v := by
  rintro ⟨f,i,s,h,eq⟩
  exact ⟨f,i,s,(traceAdd ..).mpr (.inl h),eq⟩

theorem noReversal (d : Problem F I n) (extra : F → List I) (v : Bool)
    (old : robust d v) : ¬ robust (add d extra) (!v) := by
  intro new
  obtain ⟨_,f,i,s,hr,_⟩ := nonempty d old.1
  have contra := (old.2 f i s hr).symm.trans (new.2 f i s ((traceAdd ..).mpr (.inl hr)))
  cases v <;> contradiction

theorem commonPreserved (d : Problem F I n) (extra : F → List I) :
    uniform d → uniform (add d extra) := by
  rintro ⟨ok,i,h⟩
  exact ⟨validAdd _ _ ok,i,fun f hf =>
    ⟨List.mem_append_left _ (h f hf).1,(h f hf).2⟩⟩

-- The envelope need not be allowed jointly. Its entries must be individually realizable.
def subset (d : Problem F I n) (a b : F → List I) : Prop :=
  ∀ f ∈ d.facts, ∀ i ∈ a f, i ∈ b f

theorem envelope (d : Problem F I n) (cap : F → List I) (allowed : (F → List I) → Prop)
    (bounded : ∀ a, allowed a → subset d a cap)
    (realized : ∀ f ∈ d.facts, ∀ i ∈ cap f, ∃ a, allowed a ∧ i ∈ a f)
    (v : Bool) (old : robust d v) :
    (∀ a, allowed a → robust (add d a) v) ↔ robust (add d cap) v := by
  constructor
  · intro h
    apply (delta _ _ _ old).mpr
    rintro ⟨f,hf,i,hi,s,he,ne⟩
    obtain ⟨a,ha,hm⟩ := realized f hf i hi
    exact (delta _ _ _ old).mp (h a ha) ⟨f,hf,i,hm,s,he,ne⟩
  · intro h a ha
    apply (delta _ _ _ old).mpr
    rintro ⟨f,hf,i,hi,s,he,ne⟩
    exact (delta _ _ _ old).mp h ⟨f,hf,i,bounded a ha f hf i hi,s,he,ne⟩
end Expansion

namespace Register
variable {I F Y : Type}
def realizes (eval : I → F → Y) (old : List I) (r : I) (tests : List F) : Prop :=
  ∃ i ∈ old, ∀ f ∈ tests, eval i f = eval r f

theorem shortWitness (eval : I → F → Y) (scope : F → Prop) (r : I) (old : List I)
    (sep : ∀ i ∈ old, ∃ f, scope f ∧ eval i f ≠ eval r f) :
    ∃ tests : List F, tests.length ≤ old.length ∧ (∀ f ∈ tests, scope f) ∧
      ¬ realizes eval old r tests := by
  induction old with
  | nil => exact ⟨[],Nat.le_refl _,by simp,by simp [realizes]⟩
  | cons i tail ih =>
    obtain ⟨f,hf,ne⟩ := sep i (by simp)
    obtain ⟨xs,size,inScope,notOld⟩ := ih (fun j hj => sep j (by simp [hj]))
    refine ⟨f::xs,Nat.succ_le_succ size,?_,?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with e | m
      · exact e.symm ▸ hf
      · exact inScope g m
    · rintro ⟨j,hj,h⟩
      rcases List.mem_cons.mp hj with e | m
      · subst j
        exact ne (h f (by simp))
      · exact notOld ⟨j,m,fun g hg => h g (by simp [hg])⟩

def covered (eval : I → F → Y) (scope : F → Prop) (old : List I) (r : I) : Prop :=
  ∃ i ∈ old, ∀ f, scope f → eval i f = eval r f

theorem boundedComplete (eval : I → F → Y) (scope : F → Prop) (old : List I) (r : I) :
    covered eval scope old r ↔
      ∀ xs : List F, xs.length ≤ old.length → (∀ f ∈ xs, scope f) → realizes eval old r xs := by
  constructor
  · rintro ⟨i,hi,h⟩ xs _ inc
    exact ⟨i,hi,fun f hf => h f (inc f hf)⟩
  · intro checks
    apply Classical.byContradiction
    intro notCovered
    have sep : ∀ i ∈ old, ∃ f, scope f ∧ eval i f ≠ eval r f := by
      intro i hi
      apply Classical.byContradiction
      intro no
      exact notCovered ⟨i,hi,fun f hf => Classical.byContradiction fun ne => no ⟨f,hf,ne⟩⟩
    obtain ⟨xs,le,inc,miss⟩ := shortWitness eval scope r old sep
    exact miss (checks xs le inc)

theorem invisibleOutside (tested : F → Prop) (x : F) (hx : ¬tested x) (v : F → Bool) :
    ∃ w : F → Bool, (∀ f, tested f → v f = w f) ∧ v x ≠ w x := by
  classical
  refine ⟨fun f => if f = x then !(v f) else v f,?_,?_⟩
  · intro f hf
    have ne : f ≠ x := fun e => hx (e ▸ hf)
    simp [ne]
  · simp
end Register

#print axioms Expansion.validAdd
#print axioms Expansion.traceAdd
#print axioms Expansion.delta
#print axioms Expansion.retains
#print axioms Expansion.noReversal
#print axioms Expansion.commonPreserved
#print axioms Expansion.envelope
#print axioms Register.shortWitness
#print axioms Register.boundedComplete
#print axioms Register.invisibleOutside
