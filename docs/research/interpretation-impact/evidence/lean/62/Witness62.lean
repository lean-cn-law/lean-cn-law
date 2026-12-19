import Cases61
import Return62
import Bounded62
/-!
The actual R61 refund function is used unmodified. Inverting the *new*
receipt-retention label is a controlled mutant, not an upstream defect.
-/
namespace Witness62
open Cases61 Align62 Weak62 CnLaw.Semantics OnlineReturns
def full (X : Bool → Prop) := ∀ w, X w
def entire (_ : Bool) := True
def real (g k : Bool) := retention (sample k) = g
def swapped (g k : Bool) := (!retention (sample k)) = g
def old (k : Bool) := (args (sample k),upstream (sample k))

theorem refund (b : Bool) :
    upstream (sample b) = some ⟨8800,.consumer,.timely⟩ ∧
    Return62.status true true b true = (true,true,retention (sample b)) := by
  refine ⟨upstream_identical b,?_⟩
  have eq : ∀ g t k d, Return62.status g t k d = (g,g && d && t,g && d && k) :=
    Business61.pair_exact
  simp [eq,retained]

theorem detect {K : Type} (e : K → Bool → Prop) :
    Same full e entire real swapped ↔ ∀ k, e k true ↔ e k false := by
  constructor
  · intro h k
    have forward (w : Bool) : Follows e w (!w) := by
      have selfQ : real w w := retained w
      obtain ⟨v,_,_,f,x⟩ := h.1 entire (fun _ => trivial) w w trivial trivial selfQ
      have eq : v = !w := by
        simp only [swapped,retained] at x
        rw [← x]
        simp
      exact eq ▸ f
    exact ⟨forward true k,forward false k⟩
  · intro h
    have f (w : Bool) : Follows e w (!w) := by
      cases w
      · exact fun k => (h k).mpr
      · exact fun k => (h k).mp
    constructor
    · intro X x g w _ _ a
      exact ⟨!w,x _,trivial,f w,by simpa [swapped,retained] using
        (show w = g from (retained w).symm.trans a)⟩
    · intro X x g w _ _ a
      refine ⟨!w,x _,trivial,f w,?_⟩
      simpa [real,swapped,retained] using a

theorem old_blind {K Y : Type}
    (read : Bool → Y) (same : ∀ i j, old i = old j → read i = read j)
    (queries : K → Y → Prop) :
    Same full (fun k w => queries k (read w)) entire real swapped ∧
    ¬∀ w, real true w ↔ swapped true w := by
  refine ⟨(detect _).mpr (fun k => ?_),?_⟩
  · rw [same true false (by rfl)]
  · intro all
    have f := all true
    simp [real,swapped,retained] at f

theorem one_bit :
    ¬Same full (fun (_ : Unit) w => (sample w).kept = true) entire real swapped := by
  intro same
  have bad := (detect _).mp same ()
  simp [sample] at bad

theorem changed_scope :
    Cases61.oldScope orderOne = Cases61.oldScope orderTwo ∧
      settingOnOrder orderOne ≠ settingOnOrder orderTwo := by
  obtain ⟨_,_,a,b,c,d⟩ := setting_pair
  exact ⟨a.trans b.symm,by rw [c,d]; decide⟩

end Witness62
