import Std

namespace Tell57

abbrev Target (α : Type) := α → Prop
abbrev Feed (α : Type) := Nat → Option α
abbrev Word (α : Type) (n : Nat) := Fin n → Option α
abbrev Family (α : Type) := Target α → Prop
abbrev Rule (α : Type) := Target α → Feed α → Prop
abbrev Judge (α : Type) := (n : Nat) → Word α n → Option (Target α)

variable {α : Type} {C : Family α} {M : Rule α} {L : Target α} {t : Feed α}

def cut (s : Feed α) (n : Nat) : Word α n := fun i => s i.val
def Seen {n : Nat} (p : Word α n) : Target α := fun x => ∃ i, p i = some x
def Incl (D K : Target α) : Prop := ∀ x, D x → K x
def Fair (K : Target α) (s : Feed α) : Prop := ∀ x, K x ↔ ∃ i, s i = some x

-- The judge gets only the finite word. Even an impossible word cannot be signed.
def Possible (A : Family α) (R : Rule α) {n : Nat} (p : Word α n) (K : Target α) : Prop :=
  A K ∧ ∃ s, R K s ∧ cut s n = p

def CanSign (A : Family α) (R : Rule α) : Prop :=
  ∃ H : Judge α,
    (∀ n p K, H n p = some K → Possible A R p K) ∧
    (∀ K, A K → ∀ s, R K s → ∀ n J, H n (cut s n) = some J → J = K) ∧
    (∀ K, A K → ∀ s, R K s → ∃ n, H n (cut s n) = some K)

def Decisive (A : Family α) (R : Rule α) {n : Nat} (p : Word α n) (K : Target α) : Prop :=
  Possible A R p K ∧ ∀ J, Possible A R p J → J = K

noncomputable def issue (A : Family α) (R : Rule α) : Judge α := by
  classical
  exact fun _ p => if h : ∃ K, Decisive A R p K then some h.choose else none

theorem issue_iff {n : Nat} {p : Word α n} :
    issue C M n p = some L ↔ Decisive C M p L := by
  classical
  unfold issue
  by_cases h : ∃ K, Decisive C M p K
  · rw [dite_eq_left h]
    constructor
    · intro he
      exact (Option.some.inj he) ▸ h.choose_spec
    · intro hd
      exact congrArg some (hd.2 _ h.choose_spec.1)
  · rw [dite_eq_right h]
    exact ⟨by intro he; contradiction, fun hd => False.elim (h ⟨L, hd⟩)⟩

theorem prefix_iff :
    CanSign C M ↔
      ∀ K, C K → ∀ s, M K s → ∃ n, ∀ J, Possible C M (cut s n) J → J = K := by
  constructor
  · rintro ⟨H, _, safe, stop⟩ K hK s hs
    obtain ⟨n, hn⟩ := stop K hK s hs
    refine ⟨n, ?_⟩
    rintro J ⟨hJ, u, hu, he⟩
    exact (safe J hJ u hu n K (by rw [he]; exact hn)).symm
  · intro h
    refine ⟨issue C M, fun _ _ _ he => (issue_iff.mp he).1, ?_, ?_⟩
    · intro K hK s hs n J he
      exact ((issue_iff.mp he).2 K ⟨hK, s, hs, rfl⟩).symm
    · intro K hK s hs
      obtain ⟨n, hn⟩ := h K hK s hs
      exact ⟨n, issue_iff.mpr ⟨⟨hK, s, hs, rfl⟩, hn⟩⟩

theorem seen_sound (ht : Fair L t) (n : Nat) : Incl (Seen (cut t n)) L := by
  rintro x ⟨i, hi⟩
  exact (ht x).mpr ⟨i.val, hi⟩

theorem pointwise (ht : Fair L t) (x : α) :
    ∃ b, ∀ n, b ≤ n → (Seen (cut t n) x ↔ L x) := by
  by_cases hx : L x
  · obtain ⟨i, hi⟩ := (ht x).mp hx
    exact ⟨i+1, fun n hn => ⟨seen_sound ht n x, fun _ => ⟨⟨i, hn⟩, hi⟩⟩⟩
  · exact ⟨0, fun n _ => ⟨seen_sound ht n x, fun h => False.elim (hx h)⟩⟩

-- A finite set is represented by the content of the first m slots of u.
-- The rest of u has no role, and no order or multiplicity enters the test.
def Tell (A : Family α) (K : Target α) : Prop :=
  ∃ (m : Nat) (u : Feed α), Incl (Seen (cut u m)) K ∧
    ∀ J, A J → Incl (Seen (cut u m)) J → J = K

theorem capture (ht : Fair L t) (u : Feed α) (m : Nat)
    (h : Incl (Seen (cut u m)) L) :
    ∃ b, ∀ n, b ≤ n → Incl (Seen (cut u m)) (Seen (cut t n)) := by
  induction m with
  | zero =>
    refine ⟨0, ?_⟩
    rintro n hn x ⟨i, _⟩
    exact Fin.elim0 i
  | succ m ih =>
    have inc : Incl (Seen (cut u m)) (Seen (cut u (m+1))) := by
      rintro x ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    obtain ⟨b, hb⟩ := ih (fun x hx => h x (inc x hx))
    have step : ∃ k, ∀ n, k ≤ n → ∀ x, u m = some x → Seen (cut t n) x := by
      cases e : u m with
      | none => exact ⟨0, by simp⟩
      | some y =>
        obtain ⟨j, hj⟩ := (ht y).mp (h y ⟨⟨m, Nat.lt_succ_self m⟩, e⟩)
        refine ⟨j+1, ?_⟩
        intro n hn x he
        exact ⟨⟨j, hn⟩, hj.trans he⟩
    obtain ⟨k, hk⟩ := step
    refine ⟨max b k, ?_⟩
    rintro n hn x ⟨i, hi⟩
    change u i.val = some x at hi
    by_cases q : i.val < m
    · exact hb n (by omega) x ⟨⟨i.val, q⟩, hi⟩
    · have ilt := i.isLt
      have eq : i.val = m := by omega
      rw [eq] at hi
      exact hk n (by omega) x hi

-- Replay is an assumption on the protocol, not a consequence of eventual arrival.
def Replay (A : Family α) (R : Rule α) : Prop :=
  ∀ K, A K → ∀ (u : Feed α) (m : Nat), Incl (Seen (cut u m)) K →
    ∃ s, R K s ∧ cut s m = cut u m

theorem fair_replay (live : ∀ K, C K → ∃ s, Fair K s) : Replay C Fair := by
  intro K hK u m sub
  obtain ⟨s, hs⟩ := live K hK
  let v : Feed α := fun i => if i < m then u i else s (i-m)
  refine ⟨v, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (hs x).mp hx
      have hge : ¬ i+m < m := by omega
      exact ⟨i+m, by simp only [v, ite_eq_right hge, Nat.add_sub_cancel, hi]⟩
    · rintro ⟨i, hi⟩
      by_cases h : i < m
      · exact sub x ⟨⟨i, h⟩, by simpa only [cut, v, ite_eq_left h] using hi⟩
      · exact (hs x).mpr ⟨i-m, by simpa only [v, ite_eq_right h] using hi⟩
  · funext i
    simp only [cut, v, ite_eq_left i.isLt]

theorem sign_of_tells (fair : ∀ K, C K → ∀ s, M K s → Fair K s)
    (certs : ∀ K, C K → Tell C K) : CanSign C M := by
  apply prefix_iff.mpr
  intro K hK s hs
  obtain ⟨m, u, sub, unique⟩ := certs K hK
  obtain ⟨b, hb⟩ := capture (fair K hK s hs) u m sub
  refine ⟨b, ?_⟩
  rintro J ⟨hJ, v, hv, he⟩
  apply unique J hJ
  intro x hx
  apply seen_sound (fair J hJ v hv) b x
  rw [he]
  exact hb b (Nat.le_refl b) x hx

theorem tell_iff (fair : ∀ K, C K → ∀ s, M K s → Fair K s)
    (replay : Replay C M) : CanSign C M ↔ ∀ K, C K → Tell C K := by
  refine ⟨?_, sign_of_tells fair⟩
  intro ok K hK
  obtain ⟨s, hs, _⟩ := replay K hK (fun _ => none) 0 (by
    rintro x ⟨i, _⟩
    exact Fin.elim0 i)
  obtain ⟨n, hn⟩ := prefix_iff.mp ok K hK s hs
  exact ⟨n, s, seen_sound (fair K hK s hs) n,
    fun J hJ sub => hn J ⟨hJ, replay J hJ s n sub⟩⟩

theorem no_strict_superset {J : Target α} (cert : Tell C L)
    (hJ : C J) (sub : Incl L J) : J = L := by
  obtain ⟨_, _, hd, unique⟩ := cert
  exact unique J hJ (fun x hx => sub x (hd x hx))

-- No two distinct members are comparable, yet even one missing item is elusive.
def miss (k : Nat) : Target Nat := fun x => x ≠ k
def coSingle : Family Nat := fun K => ∃ k, K = miss k
def display (k : Nat) : Feed Nat := fun i => if i = k then none else some i

theorem antichain {j k : Nat} (h : Incl (miss j) (miss k)) : j = k := by
  apply Classical.byContradiction
  intro hne
  exact h k (Ne.symm hne) rfl

theorem display_fair (k : Nat) : Fair (miss k) (display k) := by
  intro x
  constructor
  · intro hx
    change x ≠ k at hx
    exact ⟨x, by simp only [display, ite_eq_right hx]⟩
  · rintro ⟨i, hi⟩
    unfold display at hi
    split at hi
    · contradiction
    · rename_i ne
      exact fun he => ne ((Option.some.inj hi).trans he)

theorem no_tell (k : Nat) : ¬ Tell coSingle (miss k) := by
  rintro ⟨m, u, sub, unique⟩
  obtain ⟨b, hb⟩ := capture (display_fair k) u m sub
  let j := b + k + 1
  have he : miss j = miss k := by
    apply unique (miss j) ⟨j, rfl⟩
    intro x hx
    obtain ⟨i, hi⟩ := hb b (Nat.le_refl b) x hx
    have ilt := i.isLt
    change display k i.val = some x at hi
    unfold display at hi
    split at hi
    · contradiction
    · have eq := Option.some.inj hi
      change x ≠ b + k + 1
      omega
  have bad : miss j j := by
    rw [he]
    change b + k + 1 ≠ k
    omega
  exact bad rfl

theorem no_sign : ¬ CanSign coSingle Fair := by
  have live : ∀ K, coSingle K → ∃ s, Fair K s := by
    rintro K ⟨k, rfl⟩
    exact ⟨display k, display_fair k⟩
  intro ok
  have eqv := tell_iff (C := coSingle) (M := Fair) (fun _ _ _ h => h) (fair_replay live)
  exact no_tell 0 (eqv.mp ok (miss 0) ⟨0, rfl⟩)

-- Guess all numbers except the least unseen one.
def guess (n : Nat) (p : Word Nat n) : Target Nat :=
  fun x => Seen p x ∨ ∃ y, y < x ∧ ¬ Seen p y

theorem limit_exact {K : Target Nat} {s : Feed Nat} (hK : coSingle K) (hs : Fair K s) :
    ∃ b, ∀ n, b ≤ n → guess n (cut s n) = K := by
  obtain ⟨k, rfl⟩ := hK
  have sub : Incl (Seen (cut (fun i => some i) k)) (miss k) := by
    rintro x ⟨i, hi⟩
    change some i.val = some x at hi
    have eq := Option.some.inj hi
    have ilt := i.isLt
    change x ≠ k
    omega
  obtain ⟨b, hb⟩ := capture hs (fun i => some i) k sub
  refine ⟨b, ?_⟩
  intro n hn
  have small : ∀ x, x < k → Seen (cut s n) x :=
    fun x hx => hb n hn x ⟨⟨x, hx⟩, rfl⟩
  funext x
  apply propext
  constructor
  · rintro (hx | ⟨y, hy, absent⟩)
    · exact seen_sound hs n x hx
    · intro he
      exact absent (small y (by omega))
  · intro hx
    change x ≠ k at hx
    by_cases h : x < k
    · exact Or.inl (small x h)
    · exact Or.inr ⟨k, by omega, fun hseen => seen_sound hs n k hseen rfl⟩

-- With a guaranteed slot for each index, the very same family can be signed.
def Scheduled (K : Target Nat) (s : Feed Nat) : Prop :=
  ∃ k, K = miss k ∧ s = display k

theorem scheduled_sign : CanSign coSingle Scheduled := by
  apply prefix_iff.mpr
  rintro K _ s ⟨k, rfl, rfl⟩
  refine ⟨k+1, ?_⟩
  rintro J ⟨_, v, ⟨j, rfl, rfl⟩, he⟩
  have h := congrFun he ⟨k, Nat.lt_succ_self k⟩
  change display j k = display k k at h
  by_cases eq : k = j
  · exact congrArg miss eq.symm
  · simp [display, eq] at h

end Tell57

#print axioms Tell57.issue_iff
#print axioms Tell57.prefix_iff
#print axioms Tell57.seen_sound
#print axioms Tell57.pointwise
#print axioms Tell57.capture
#print axioms Tell57.fair_replay
#print axioms Tell57.sign_of_tells
#print axioms Tell57.tell_iff
#print axioms Tell57.no_strict_superset
#print axioms Tell57.antichain
#print axioms Tell57.display_fair
#print axioms Tell57.no_tell
#print axioms Tell57.no_sign
#print axioms Tell57.limit_exact
#print axioms Tell57.scheduled_sign
