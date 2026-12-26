import Base

/- A review policy is an external input. Equality on action, reasons,
   operative instrument and approval can be queried separately. -/
namespace S3Scope
variable {W I A : Type}

structure Window (W I A : Type) where
  feasible : W → Prop
  permit : W → I → Prop
  old : I → A
  fresh : W → I → A

def need (b : Window W I A) (i : I) :=
  ∃ w, b.feasible w ∧ U2147.Need (b.permit w) b.old (b.fresh w) i

def adequate (b : Window W I A) (s : I → Prop) :=
  (∃ w, b.feasible w) ∧ ∀ w, b.feasible w →
    U2147.Safe (b.permit w) b.old (b.fresh w) s

theorem exact (b : Window W I A) (s : I → Prop) :
    adequate b s ↔ (∃ w, b.feasible w) ∧ ∀ i, need b i → s i := by
  constructor
  · rintro ⟨nonempty,h⟩
    refine ⟨nonempty, ?_⟩
    rintro i ⟨w,hw,bad⟩
    exact (U2147.least ..).mp (h w hw) i bad
  · rintro ⟨hit,h⟩
    refine ⟨hit,fun w hw => (U2147.least ..).mpr ?_⟩
    exact fun i bad => h i ⟨w,hw,bad⟩

theorem attainable (b : Window W I A) (hit : ∃ w, b.feasible w) :
    adequate b (need b) := (exact b _).mpr ⟨hit,fun _ h => h⟩

theorem necessary (b : Window W I A) (s : I → Prop) (i : I)
    (bad : need b i) (drop : ¬ s i) : ¬ adequate b s :=
  fun ok => drop (((exact b s).mp ok).2 i bad)

theorem restrictDomain (b : Window W I A) (f : W → Prop) (h : ∀ w, f w → b.feasible w)
    (i : I) : need {b with feasible := f} i → need b i := by
  rintro ⟨w,hw,x⟩
  exact ⟨w,h w hw,x⟩

theorem empty (b : Window W I A) (h : ¬∃ w, b.feasible w) (s : I → Prop) :
    ¬ adequate b s := fun ok => h ok.1

theorem overApprox {V : Type} (b : Window W I A) (a : Window V I A)
    (eq : b.old = a.old)
    (cover : ∀ w, b.feasible w → ∀ i, ∃ v, a.feasible v ∧
      b.fresh w i = a.fresh v i ∧ (a.permit v i → b.permit w i)) :
    ∀ i, need b i → need a i := by
  rintro i ⟨w,hw,bad⟩
  obtain ⟨v,hv,same,grant⟩ := cover w hw i
  exact ⟨v,hv,fun ok => bad ⟨grant ok.1,by rw [eq,same,ok.2]⟩⟩

-- A complete joint answer is one target. The following two marginal
-- observations do not share a witness for losing both at once.
def split : Window Bool Bool Bool :=
  ⟨fun _ => True,fun _ _ => True,fun _ => false,fun w i => w == i⟩

theorem noJoint : (∀ i, need split i) ∧
    ¬∃ w, ∀ i, U2147.Need (split.permit w) split.old (split.fresh w) i := by
  constructor
  · intro i
    exact ⟨i,trivial,by simp [split,U2147.Need]⟩
  · rintro ⟨w,h⟩
    exact h (!w) ⟨trivial,by cases w <;> rfl⟩

-- Authorisation is checked along a chain of replacements. Restoring
-- a value does not supply a new approval for a revoked instrument.
structure Checkpoint (I A : Type) where
  answer : I → A
  carry : I → Prop

def pathSafe (o : I → A) (events : List (Checkpoint I A)) (i : I) :=
  ∀ c ∈ events, c.carry i ∧ o i = c.answer i

theorem path_split (o : I → A) (x y : List (Checkpoint I A)) (i : I) :
    pathSafe o (x ++ y) i ↔ pathSafe o x i ∧ pathSafe o y i := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append.mpr (.inl hc)),
      fun c hc => h c (List.mem_append.mpr (.inr hc))⟩
  · rintro ⟨a,b⟩ c hc
    exact (List.mem_append.mp hc).elim (a c) (b c)

theorem revoked (o : I → A) (i : I) (x y : List (Checkpoint I A))
    (c : Checkpoint I A) (ban : ¬c.carry i) :
    ¬pathSafe o (x ++ c :: y) i := by
  intro h
  exact ban (((path_split o x _ i).mp h).2 c (by simp)).1

end S3Scope
