import Proof

/- Paired states share a question and an old cache. An index may name a whole
   joint record. No factorisation of a set of correlated outcomes is assumed. -/
namespace Safe46
variable {W I V : Type}

structure Ticket (W I V : Type) where
  old : I → V
  fresh : W → I → V
  valid : I → Prop

def Live (D : W → Prop) : Prop := ∃ w, D w
def Sub (D E : W → Prop) : Prop := ∀ w, D w → E w

variable (t : Ticket W I V)
def Clear (D : W → Prop) (i : I) : Prop :=
  Live D ∧ t.valid i ∧ ∀ w, D w → t.old i = t.fresh w i

def Need (D : W → Prop) (i : I) : Prop := ¬ Clear t D i

-- A decision may use the observation, not the hidden member of its fibre.
noncomputable def replay (reopen : I → Prop) (w : W) (i : I) : V := by
  classical
  exact if reopen i then t.fresh w i else t.old i

def Correct (D : W → Prop) (reopen : I → Prop) : Prop :=
  (∀ i, ¬ reopen i → Live D ∧ t.valid i) ∧
  (∀ w, D w → replay t reopen w = t.fresh w)

theorem correct_iff (D : W → Prop) (reopen : I → Prop) :
    Correct t D reopen ↔ ∀ i, Need t D i → reopen i := by
  classical
  constructor
  · intro h i n
    apply Classical.byContradiction
    intro skip
    obtain ⟨l,v⟩ := h.1 i skip
    apply n
    refine ⟨l,v,?_⟩
    intro w hw
    simpa [replay,skip] using congrFun (h.2 w hw) i
  · intro h
    have can : ∀ i, ¬ reopen i → Clear t D i :=
      fun i no => Classical.byContradiction fun n => no (h i n)
    refine ⟨fun i no => ⟨(can i no).1,(can i no).2.1⟩,?_⟩
    intro w hw
    funext i
    by_cases q : reopen i
    · simp [replay,q]
    · simpa [replay,q] using (can i q).2.2 w hw

theorem least (D : W → Prop) :
    Correct t D (Need t D) ∧
      ∀ p, Correct t D p → ∀ i, Need t D i → p i :=
  ⟨(correct_iff t D _).2 (fun _ x => x), fun p => (correct_iff t D p).1⟩

theorem counter_or_gate (D : W → Prop) (i : I) :
    Need t D i ↔ ¬ Live D ∨ ¬ t.valid i ∨ ∃ w, D w ∧ t.old i ≠ t.fresh w i := by
  classical
  simp [Need,Clear]
  constructor
  · intro h
    by_cases l : Live D
    · by_cases v : t.valid i
      · exact .inr (.inr (h l v))
      · exact .inr (.inl v)
    · exact .inl l
  · rintro (a|a|a) l v
    · exact (a l).elim
    · exact (a v).elim
    · exact a

theorem subset_clear {D E : W → Prop} (sub : Sub D E) (l : Live D)
    {i : I} (c : Clear t E i) : Clear t D i :=
  ⟨l,c.2.1,fun w hw => c.2.2 w (sub w hw)⟩

theorem bounds {L D U : W → Prop} (a : Sub L D) (b : Sub D U) (l : Live L) :
    (∀ i, Need t L i → Need t D i) ∧ (∀ i, Need t D i → Need t U i) ∧
    Correct t D (Need t U) := by
  obtain ⟨w,hw⟩ := l
  have up : ∀ i, Need t D i → Need t U i :=
    fun _ n h => n (subset_clear t b ⟨w,a w hw⟩ h)
  exact ⟨fun _ n h => n (subset_clear t a ⟨w,hw⟩ h),up,(correct_iff t D _).2 up⟩

-- A pointwise decision guaranteed correct for every intermediate completion.
theorem robust_iff {L U : W → Prop} (sub : Sub L U) (l : Live L) (p : I → Prop) :
    (∀ D, Sub L D → Sub D U → Correct t D p) ↔
      ∀ i, Need t U i → p i := by
  constructor
  · intro h
    exact (correct_iff t U _).1 (h U sub (fun _ x => x))
  · intro h D a b
    exact (correct_iff t D p).2 fun i n => h i ((bounds t a b l).2.1 i n)

-- If bounds are separated, no fixed mask can be both safe and exact-minimal
-- for both endpoints. Endpoint completions themselves must be allowed.
theorem gap {L U : W → Prop} {i : I} (c : Clear t L i) (n : Need t U i) :
    ¬ ∃ p, Correct t U p ∧ (∀ j, p j → Need t L j) := by
  rintro ⟨p,h,s⟩
  exact s i ((correct_iff t U p).1 h i n) c

theorem revoke {u : Ticket W I V} (D : W → Prop)
    (same : ∀ i, u.old i = t.old i) (same' : ∀ w i, u.fresh w i = t.fresh w i)
    (weaker : ∀ i, u.valid i → t.valid i) (i : I) :
    Need t D i → Need u D i := by
  intro n c
  exact n ⟨c.1,weaker i c.2.1,fun w h =>
    (same i).symm.trans ((c.2.2 w h).trans (same' w i))⟩

theorem no_domain (D : W → Prop) (empty : ¬ Live D) (i : I) : Need t D i :=
  fun c => empty c.1

theorem observation_link [DecidableEq V] {K : Type} (ok : W → Prop) (key : W → K)
    (k : K) (i : I) :
    Clear t (fun w => ok w ∧ key w = k) i ↔ t.valid i ∧
      Recheck.Seen ok key (fun w => decide (t.old i = t.fresh w i)) k true ∧
      ¬ Recheck.Seen ok key (fun w => decide (t.old i = t.fresh w i)) k false := by
  rw [← Recheck.safe_iff]
  simp only [Recheck.Safe,Clear,Live,decide_eq_true_eq,and_imp]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩, fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩

-- Complete finite implementation. The input mapping and validity flags
-- remain externally checked obligations, separately from the table.
def keepB (grant : Bool) (xs : List W) (agrees : W → Bool) : Bool :=
  grant && !xs.isEmpty && xs.all agrees

theorem keepB_iff (grant : Bool) (xs : List W) (a : W → Bool) :
    keepB grant xs a = true ↔ grant = true ∧ (∃ w, w ∈ xs) ∧ ∀ w ∈ xs, a w = true := by
  cases xs with
  | nil => simp [keepB]
  | cons x xs =>
    simp [keepB,List.all_eq_true]

theorem table (xs : List W) (i : I) (grant : Bool) (a : W → Bool)
    (hg : grant = true ↔ t.valid i)
    (ha : ∀ w ∈ xs, a w = true ↔ t.old i = t.fresh w i) :
    keepB grant xs a = true ↔ Clear t (fun w => w ∈ xs) i := by
  rw [keepB_iff,hg]
  exact ⟨fun ⟨g,l,h⟩ => ⟨l,g,fun w hw => (ha w hw).1 (h w hw)⟩,
    fun ⟨l,g,h⟩ => ⟨g,l,fun w hw => (ha w hw).2 (h w hw)⟩⟩
end Safe46
