import Unified

namespace Forward43
open Source42 Back42 Bridge42
variable {K : Type} [DecidableEq K]

def safe (s c : F K) := ∀ t, eval t c = true → eval t s = true
def offer (s acc c : F K) : F K :=
  if gap c s then acc else if gap c acc then .either acc c else acc
def grow (s start : F K) (pool : List (F K)) := pool.foldl (offer s) start
def eligible (s : F K) (pool : List (F K)) (t : K → Bool) :=
  ∃ c ∈ pool, safe s c ∧ eval t c = true

theorem offerSpec (s a c : F K) (t : K → Bool) :
    eval t (offer s a c) = true ↔ eval t a = true ∨ (safe s c ∧ eval t c = true) := by
  unfold offer
  cases g : gap c s
  · have good : safe s c := (noGap c s).mp g
    cases h : gap c a
    · have covered := (noGap c a).mp h
      simpa only [Bool.false_eq_true,ite_false] using
        (show eval t a = true ↔ eval t a = true ∨ (safe s c ∧ eval t c = true) from
          ⟨Or.inl,fun k => k.elim id fun e => covered t e.2⟩)
    · simp [eval,good]
  · have bad : ¬ safe s c := fun z => Bool.false_ne_true (((noGap c s).mpr z).symm.trans g)
    simp [bad]
theorem growSpec (s a : F K) (pool : List (F K)) (t : K → Bool) :
    eval t (grow s a pool) = true ↔ eval t a = true ∨ eligible s pool t := by
  induction pool generalizing a with
  | nil => simp [grow,eligible]
  | cons c cs ih =>
    change eval t (grow s (offer s a c) cs) = true ↔ _
    rw [ih,offerSpec,or_assoc]
    apply or_congr Iff.rfl
    constructor
    · rintro (e|⟨d,m,z⟩)
      · exact ⟨c,.head _,e⟩
      · exact ⟨d,.tail _ m,z⟩
    · rintro ⟨d,m,z⟩
      rcases List.mem_cons.mp m with h|k
      · exact .inl (h ▸ z)
      · exact .inr ⟨d,k,z⟩
def synth (s : F K) (pool : List (F K)) := grow s (except s s) pool
theorem strongest (s : F K) (p : List (F K)) (t : K → Bool) :
    eval t (synth s p) = true ↔ eligible s p t := by
  rw [synth,growSpec]
  simp only [except,conjunction,eval]
  cases eval t s <;> simp
theorem certified (s : F K) (p : List (F K)) : gap (synth s p) s = false := by
  apply (noGap _ _).mpr
  intro t h
  obtain ⟨c,_,b,m⟩ := (strongest s p t).mp h
  exact b t m
theorem residual (s : F K) (p : List (F K)) :
    gap s (synth s p) = true ↔ ∃ t, eval t s = true ∧ ¬eligible s p t := by
  rw [witness]
  apply exists_congr
  intro t
  rw [← strongest]
  cases eval t (synth s p) <;> simp
theorem complete (s : F K) (p : List (F K)) :
    gap s (synth s p) = false ↔ ∀ t, eval t s = true → eligible s p t := by
  simp only [noGap,strongest]
theorem stable (s : F K) (p q : List (F K))
    (same : ∀ c, c ∈ p ↔ c ∈ q) (t : K → Bool) :
    eval t (synth s p) = eval t (synth s q) := by
  have e : eval t (synth s p) = true ↔ eval t (synth s q) = true := by
    simp only [strongest,eligible,same]
  cases h : eval t (synth s p) <;> cases j : eval t (synth s q) <;> simp_all
theorem irreparable (s : F K) (p : List (F K)) (fail : gap s (synth s p) = true) :
    ∃ t, eval t s = true ∧ ∀ q : List (F K), (∀ c ∈ q, c ∈ p) →
      eval t (synth s q) = false := by
  obtain ⟨t,h,no⟩ := (residual s p).mp fail
  refine ⟨t,h,?_⟩
  intro q sub
  cases a : eval t (synth s q) with
  | false => rfl
  | true =>
    obtain ⟨c,m,k⟩ := (strongest _ _ _).mp a
    exact (no ⟨c,sub c m,k⟩).elim
theorem repairs (s a : F K) (p : List (F K)) (t : K → Bool)
    (miss : eval t (synth s p) = false) :
    eval t (synth s (a :: p)) = true ↔ safe s a ∧ eval t a = true := by
  rw [strongest]
  constructor
  · rintro ⟨c,m,k⟩
    rcases List.mem_cons.mp m with rfl|e
    · exact k
    · exact (Bool.false_ne_true (miss.symm.trans ((strongest _ _ _).mpr ⟨c,e,k⟩))).elim
  · exact fun k => ⟨a,.head _,k⟩
end Forward43

#print axioms Forward43.offerSpec
#print axioms Forward43.growSpec
#print axioms Forward43.strongest
#print axioms Forward43.certified
#print axioms Forward43.residual
#print axioms Forward43.complete
#print axioms Forward43.stable
#print axioms Forward43.irreparable
#print axioms Forward43.repairs
