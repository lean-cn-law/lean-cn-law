import Trace
import Resolution

namespace Residual29
open CnLaw CnLaw.Organization CnLaw.Findings.NationalAudit
open CnLaw.Semantics.Constitutional.PeopleAssessors
open Native29 Review29 Batch29 Trace29

variable {W O V M I G : Type}

-- A constructor over an observation can replace a new call exactly under this
-- condition. A mathematical choice of a function is not itself an algorithm.
theorem canDerive [Inhabited V] (D : W → Prop) (obs : W → O) (f : W → V) :
    (∃ get : O → V, ∀ w, D w → get (obs w) = f w) ↔
      ∀ w, D w → Resolution.Single
        (Resolution.Image (fun u => D u ∧ obs u = obs w) f) := by
  classical
  constructor
  · rintro ⟨get,g⟩ w a
    refine (Resolution.image_single _ _).mpr ⟨⟨w,a,rfl⟩,?_⟩
    rintro u v ⟨b,h⟩ ⟨c,k⟩
    rw [← g u b,← g v c,h,k]
  · intro h
    let atKey (o : O) := ∃ w, D w ∧ obs w = o
    let get := fun o => if ex : atKey o then f (Classical.choose ex) else default
    refine ⟨get,fun w a => ?_⟩
    have ex : atKey (obs w) := ⟨w,a,rfl⟩
    dsimp only [get]
    rw [dite_eq_left ex]
    exact ((Resolution.image_single _ _).mp (h w a)).2 _ w
      (Classical.choose_spec ex) ⟨a,rfl⟩

-- The cost of a batch is paid even if only one member still needs an oracle.
def called (rows : List I) (belongs : I → G → Bool) (a : I → Action) (g : G) :=
  rows.any fun i => belongs i g && decide (a i = .call)

theorem sharedMinimum (rows : List I) (belongs : I → G → Bool)
    (a b : I → Action) (groups : List G) (fee : G → Nat)
    (ab : ∀ i, a i = .call → b i = .call) :
    Carry.bill fee (called rows belongs a) groups ≤ Carry.bill fee (called rows belongs b) groups := by
  apply Carry.pool_monotone
  intro g h
  obtain ⟨i,m,v⟩ := List.any_eq_true.mp h
  obtain ⟨u,t⟩ := Bool.and_eq_true_iff.mp v
  exact List.any_eq_true.mpr ⟨i,m,Bool.and_eq_true_iff.mpr ⟨u,decide_eq_true (ab i (of_decide_eq_true t))⟩⟩

def group (q : Query) (g : Bool) :=
  match q with
  | .allowance _ _ _ => !g
  | .interval _ _ => g
def grant (q : Query) := choose true true (invariant q)
theorem twoBatches :
    called roster group grant false = true ∧ called roster group grant true = true ∧
    called roster group (fun _ => .call) false = true ∧
    called roster group (fun _ => .call) true = true := by decide

theorem batchFloor (b : Query → Action)
    (h : ∀ q, q ∈ roster → Legal true true (before q) (after q) (b q)) :
    ∀ g, called roster group b g = true := by
  intro g
  have avail : called roster group grant g = true := by
    cases g
    · exact twoBatches.1
    · exact twoBatches.2.1
  obtain ⟨q,m,u⟩ := List.any_eq_true.mp avail
  obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp u
  have force := (best (addressed := true) (permit := true) (precise q)).2 _ (h q m)
      (of_decide_eq_true c)
  exact List.any_eq_true.mpr ⟨q,m,Bool.and_eq_true_iff.mpr ⟨a,decide_eq_true force⟩⟩

-- A different instruction set: update the old first coordinate and supplied
-- expense state, or mask out the old left endpoint. Both require a NEW grant.
def repair30 (old : FactStatus × FactStatus) (e : FactStatus) := (old.1,e)
def repair82 (old : Prop) (h m : Nat) := old ∧ m ≠ h+1

theorem repair30OK (d e : FactStatus) (n : Nat) :
    repair30 (old30 d n e) e = new30 d n e := by
  unfold repair30
  rw [dayGate]
  unfold new30
  rw [RightsManagementAndGuarantees.art30_subsidy_status]

theorem repair82OK (h m : Nat) :
    repair82 (Social.inArt82DoubleWageWindow h m) h m = SocialTight.inArt82DoubleWageWindow h m := by
  apply propext
  unfold repair82 Social.inArt82DoubleWageWindow SocialTight.inArt82DoubleWageWindow
  omega

-- The prior result and even the exact yes/no invalidation bit do not determine
-- a three-valued new answer. The identifying expense field must survive.
theorem extraFact :
    old30 .negated 0 .undetermined = old30 .negated 0 .established ∧
    invariant (.allowance .negated 0 .undetermined) =
      invariant (.allowance .negated 0 .established) ∧
    new30 .negated 0 .undetermined ≠ new30 .negated 0 .established := by decide

theorem noDecoder :
    ¬ ∃ get : (FactStatus × FactStatus) → Bool → (FactStatus × FactStatus),
      ∀ d e n, get (old30 d n e) (invariant (.allowance d n e)) = new30 d n e := by
  rintro ⟨get,h⟩
  apply extraFact.2.2
  rw [← h .negated .undetermined 0,← h .negated .established 0,extraFact.1,extraFact.2.1]

def patch (q : Query) (v : Value) :=
  match q,v with
  | .allowance _ _ e, .inl old => Sum.inl (repair30 old e)
  | .interval h m, .inr old => Sum.inr (repair82 old h m)
  | _,v => v

theorem patchOK (q : Query) : patch q (before q) = after q := by
  cases q with
  | allowance d n e => exact congrArg Sum.inl (repair30OK d e n)
  | interval h m => exact congrArg Sum.inr (repair82OK h m)

-- This is a separate mathematical path, not permission to change what an
-- existing copy ticket means. A rejection evaluates the target normally.
def run (q : Query) (id rewrite : Bool) (old : Value) (info : M) :=
  if !id then none else if rewrite then some (patch q old,info) else some (after q,info)

theorem total (q : Query) (id rewrite : Bool) (old : Value) (info : M)
    (trusted : rewrite = true → old = before q) :
    run q id rewrite old info = full id (after q) info := by
  cases id <;> cases rewrite <;> simp [run,full] at trusted ⊢
  rw [trusted,patchOK]

end Residual29
