import CaseBridge

/- A trusted source can support several facts, and several proof sets may
   justify one fact. Withdrawing evidence removes factual constraints.
   It does not delete counterexamples from an independently specified domain. -/
namespace Revocation
open Frontier TargetIndex
variable {R F I W V : Type}
abbrev Evidence (F R : Type) := F → Family R
def active (p : Evidence F R) (off : Mask R) : Mask F := fun f => May (p f) off
def plus (a b : Mask R) : Mask R := fun r => a r ∨ b r
def Hits (x a : Mask R) := ∃ r, x r ∧ a r

theorem shrink (p : Evidence F R) {s r : Mask R} (h : Sub s r) :
    Sub (active p r) (active p s) := by
  rintro f ⟨a,l,k⟩
  exact ⟨a,l,Updates.tighten h k⟩

theorem finite_proofs (supply : F → List (Mask R)) (s : Mask R) :
    active (fun f => Rows (supply f)) s =
    active (fun f => Min (Rows (supply f))) s := by
  funext f
  exact propext (finite_exact (supply f) s)

-- The following test refers only to the supporters of literals which block m.
def Cut (p : Evidence F R) (off : Mask R) (m : Mask F) (x : Mask R) :=
  ∀ f, m f → ∀ a, p f a → Alive a off → Hits x a

theorem exposes (p : Evidence F R) (off : Mask R) (m : Mask F) (x : Mask R) :
    Alive m (active p (plus off x)) ↔ Cut p off m x := by
  constructor
  · intro surv f mf a k s
    apply Classical.byContradiction
    intro no
    apply surv f _ mf
    refine ⟨a,k,?_⟩
    rintro r (d|b) y
    · exact s r d y
    · exact no ⟨r,b,y⟩
  · rintro need f ⟨a,k,s⟩ mf
    obtain ⟨r,b,y⟩ := need f mf a k (fun j u => s j (.inl u))
    exact s r (.inr b) y

variable (b : Index I F) (p : Evidence F R) (off : Mask R) (permit : I → Prop) (i : I)
def Breaks (x : Mask R) := ∃ m, b.bad i m ∧ Cut p off m x

-- Fixed target table, anchor, domain and licence. Existence persists because
-- withdrawing an evidential restriction can only enlarge the fibre.
theorem cut_iff (old : Skip b permit (active p off) i) (x : Mask R) :
    ¬ Skip b permit (active p (plus off x)) i ↔ Breaks b p off i x := by
  have sub := shrink p (s:=off) (r:=plus off x) (fun _ z => .inl z)
  rw [Updates.withdraw_query b permit i sub old,Classical.not_not]
  constructor
  · rintro ⟨m,h,a,_⟩
    exact ⟨m,h,(exposes _ _ _ _).mp a⟩
  · rintro ⟨m,h,k⟩
    exact ⟨m,h,(exposes _ _ _ _).mpr k,fun a => old.2.2 ⟨m,h,a⟩⟩

-- Translate a failed index lookup into a necessary reopening only under
-- exactness. With an outer bad bound it is enough to flag further checks.
theorem exact_reopen (t : Safe46.Ticket W I V) (D : W → Prop) (ban : W → Mask F)
    (ok : Faithful t D ban b) (init : Safe46.Clear t (Fibre D ban (active p off)) i)
    (x : Mask R) :
    Safe46.Need t (Fibre D ban (active p (plus off x))) i ↔ Breaks b p off i x := by
  rw [Safe46.Need,← accurate t D ban ok]
  exact cut_iff b p off t.valid i ((accurate t D ban ok _ i).mpr init) x

theorem necessary_signal (t : Safe46.Ticket W I V) (D : W → Prop)
    (ban : W → Mask F) (ok : Conservative t D ban b)
    (grant : ∀ j, permit j → t.valid j) (init : Skip b permit (active p off) i)
    (x : Mask R) (need : Safe46.Need t (Fibre D ban (active p (plus off x))) i) :
    Breaks b p off i x :=
  (cut_iff b p off permit i init x).mp (fun h => need (sound t D ban ok grant h))

-- A threshold formulation includes the case of no allowed destructive cut.
-- A single shared root is charged just once by a set cost.
theorem budget (old : Skip b permit (active p off) i) (allowed : Mask R → Prop)
    (cost : Mask R → Nat) (k : Nat) :
    (∀ x, allowed x → cost x < k → Skip b permit (active p (plus off x)) i) ↔
      ∀ m, b.bad i m → ∀ x, allowed x → Cut p off m x → k ≤ cost x := by
  constructor
  · intro all m h x ok hit
    exact Nat.le_of_not_gt (fun less =>
      (cut_iff b p off permit i old x).mpr ⟨m,h,hit⟩ (all x ok less))
  · intro lower x ok cheap
    apply Classical.byContradiction
    intro n
    obtain ⟨m,h,cut⟩ := (cut_iff b p off permit i old x).mp n
    exact Nat.not_lt_of_ge (lower m h x ok cut) cheap

-- Keep the support identity when compressing positive witnesses.
-- Names live in disjoint types so a revoked source never asserts a fact.
def tagged (lit : Mask F) (sources : Mask R) : Mask (Sum F R) :=
  fun key => Sum.elim lit sources key

theorem both (lit s : Mask F) (needs x : Mask R) :
    Alive (tagged lit needs) (tagged s x) ↔ Alive lit s ∧ Alive needs x := by
  constructor
  · intro h
    exact ⟨fun f => h (.inl f),fun r => h (.inr r)⟩
  · rintro ⟨a,b'⟩ (f|r)
    · exact a f
    · exact b' r

-- Necessity in this representation requires all combinations of disclosures
-- and revocations to be available, not only those in a particular corpus.
theorem typed (A B : Family (Sum F R)) :
    (∀ s x, May A (tagged s x) → May B (tagged s x)) ↔ Below A B := by
  rw [← complete]
  constructor
  · intro h obs
    have e : tagged (fun f => obs (.inl f)) (fun r => obs (.inr r)) = obs := by
      funext a
      cases a <;> rfl
    simpa only [e] using h (fun f => obs (.inl f)) (fun r => obs (.inr r))
  · exact fun h s x => h (tagged s x)

end Revocation
