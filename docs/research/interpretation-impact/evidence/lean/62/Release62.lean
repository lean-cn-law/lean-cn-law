import PeerC62
import PeerA62
/-!
Unknown pool X between L and U. Every report has a witness somewhere in X.
A grant rules out worlds, it never creates facts. Answers are whole objects:
when simultaneous facts matter, instantiate G with tuples. Option.none is a
separate live-domain check, never a substantive negative answer.
-/
namespace Release62
open PeerC62

variable {W I K G : Type}

def Sub {A : Type} (s t : A → Prop) : Prop := ∀ i, s i → t i
def Pass (e : K → W → Prop) (s : K → Prop) (w : W) := ∀ k, s k → e k w

def Feasible (X : W → Prop) (e : K → W → Prop) (s : K → Prop) : Prop :=
  Hit X (Pass e s)

def Answers (X : W → Prop) (e : K → W → Prop) (q : G → W → Prop)
    (s : K → Prop) (g : G) : Prop := Hit X (fun w => Pass e s w ∧ q g w)

def Ready (L U : W → Prop) (F : I → W → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (s : K → Prop) : Prop :=
  ∀ X, Fits L U F X → Feasible X e s ∧ ∀ g, o g ↔ Answers X e q s g

def NoExtra (U : W → Prop) (e : K → W → Prop) (q : G → W → Prop)
    (o : G → Prop) (s : K → Prop) : Prop :=
  ∀ w, U w → Pass e s w → ∀ g, q g w → o g

def Retain (L U : W → Prop) (F : I → W → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (s : K → Prop) : Prop :=
  Forced L U F (Pass e s) ∧ ∀ g, o g → Forced L U F (fun w => Pass e s w ∧ q g w)

variable {L U : W → Prop} {F : I → W → Prop} {e : K → W → Prop}
    {q : G → W → Prop} {o : G → Prop} {s t u : K → Prop}

theorem split (hu : Fits L U F U) :
    Ready L U F e q o s ↔ NoExtra U e q o s ∧ Retain L U F e q o s := by
  constructor
  · intro h
    refine ⟨fun w hw hp g hg => ((h U hu).2 g).mpr ⟨w, hw, hp, hg⟩,
      (forced_iff hu _).mp (fun X hx => (h X hx).1), ?_⟩
    exact fun g ho => (forced_iff hu _).mp (fun X hx => ((h X hx).2 g).mp ho)
  · rintro ⟨ok, hl, hs⟩ X hx
    refine ⟨(forced_iff hu _).mpr hl X hx, fun g => ⟨fun ho =>
      (forced_iff hu _).mpr (hs g ho) X hx, ?_⟩⟩
    rintro ⟨w, hw, hp, hg⟩
    exact ok w (hx.2.1 w hw) hp g hg

/-- Enough to retain all answers under the larger plan. -/
theorem grow (h : Sub s t) (hn : NoExtra U e q o s) : NoExtra U e q o t :=
  fun w hw hp => hn w hw (fun k a => hp k (h k a))

/-- Semantic inclusion is relative to U. It covers implications between grants. -/
def Weaker (U : W → Prop) (e : K → W → Prop) (s t : K → Prop) :=
  ∀ w, U w → Pass e t w → Pass e s w

theorem transferHit {A B : W → Prop} (weaken : ∀ w, U w → A w → B w)
    (hu : Fits L U F U) (h : Forced L U F A) : Forced L U F B := by
  apply (forced_iff hu _).mp
  intro X hx
  obtain ⟨w, hw, ha⟩ := (forced_iff hu _).mpr h X hx
  exact ⟨w, hw, weaken _ (hx.2.1 w hw) ha⟩

theorem relax (hu : Fits L U F U) (h : Weaker U e s t)
    (r : Retain L U F e q o t) : Retain L U F e q o s :=
  ⟨transferHit h hu r.1, fun g ho =>
    transferHit (fun w hw a => ⟨h w hw a.1, a.2⟩) hu (r.2 g ho)⟩

theorem between (hu : Fits L U F U) (a : Weaker U e s t) (b : Weaker U e t u)
    (hs : Ready L U F e q o s) (hu' : Ready L U F e q o u) : Ready L U F e q o t :=
  (split hu).mpr ⟨fun w hw hp => ((split hu).mp hs).1 w hw (a w hw hp),
    relax hu b ((split hu).mp hu').2⟩

/-- Every sufficient test on plans entails this test, and this test suffices. -/
theorem weakest_test (hu : Fits L U F U) (P : (K → Prop) → Prop) :
    (∀ v, P v → Ready L U F e q o v) ↔
    (∀ v, P v → NoExtra U e q o v ∧ Retain L U F e q o v) :=
  ⟨fun h v a => (split hu).mp (h v a),fun h v a => (split hu).mpr (h v a)⟩

/-- Each rejected answer must witness failure of some real declaration. -/
theorem hit_iff :
    NoExtra U e q o s ↔ ∀ w, U w → (∃ g, q g w ∧ ¬o g) →
      ∃ k, s k ∧ ¬e k w := by
  constructor
  · rintro h w hw ⟨g, hg, no⟩
    apply Classical.byContradiction
    intro hn
    exact no (h w hw (fun k sk => Classical.byContradiction
      (fun he => hn ⟨k, sk, he⟩)) g hg)
  · intro h w hw hp g hg
    apply Classical.byContradiction
    intro no
    obtain ⟨k, sk, he⟩ := h w hw ⟨g,hg,no⟩
    exact he (hp k sk)

def Min {A : Type} (P : (A → Prop) → Prop) (v : A → Prop) :=
  P v ∧ ∀ s, Sub s v → P s → Sub v s

/-- Reject unsupported blocker sets. Strengthening one can never recover its support. -/
theorem minimal (hu : Fits L U F U) :
    Min (Ready L U F e q o) s ↔ Min (NoExtra U e q o) s ∧ Retain L U F e q o s := by
  constructor
  · rintro ⟨r, least⟩
    obtain ⟨a,b⟩ := (split hu).mp r
    refine ⟨⟨a, fun v h hv => least v h ((split hu).mpr ⟨hv, ?_⟩)⟩, b⟩
    exact relax hu (fun _ _ hp k i => hp k (h k i)) b
  · rintro ⟨⟨a, least⟩, b⟩
    exact ⟨(split hu).mpr ⟨a,b⟩, fun v h rv => least v h ((split hu).mp rv).1⟩

/-- A fixed report may be protected by multiple incomparable plans. -/
def WeakPlan (L U : W → Prop) (F : I → W → Prop) (e : K → W → Prop)
    (q : G → W → Prop) (o : G → Prop) (adm : (K → Prop) → Prop) (v : K → Prop) :=
  (adm v ∧ Ready L U F e q o v) ∧ ∀ t, adm t → Ready L U F e q o t → Weaker U e v t

/-- Keep worlds outside U out of semantic entailment; no assumption of independence. -/
def onU (e : K → W → Prop) (U : W → Prop) (k : K) (w : Subtype U) := e k w.val
def good (q : G → W → Prop) (o : G → Prop) (U : W → Prop) (w : Subtype U) :=
  ∀ g, q g w.val → o g

theorem admissibility (hu : Fits L U F U) (adm : (K → Prop) → Prop) :
    PeerA62.Valid (onU e U) (good q o U) (fun v => adm v ∧ Retain L U F e q o v) s ↔
      adm s ∧ Ready L U F e q o s := by
  constructor
  · rintro ⟨⟨a,b⟩,_,hs⟩
    exact ⟨a, (split hu).mpr ⟨fun w hw hp => hs ⟨w,hw⟩ hp,b⟩⟩
  · rintro ⟨a,r⟩
    obtain ⟨w, hw, hp⟩ := (r U hu).1
    obtain ⟨s₁,s₂⟩ := (split hu).mp r
    exact ⟨⟨a,s₂⟩,⟨⟨w,hw⟩,hp⟩, fun w => s₁ w.val w.property⟩

theorem semantic (hu : Fits L U F U) (adm : (K → Prop) → Prop) :
    WeakPlan L U F e q o adm s ↔ PeerA62.Weakest (onU e U) (good q o U)
      (fun v => adm v ∧ Retain L U F e q o v) s := by
  constructor
  · rintro ⟨h,r⟩
    refine ⟨(admissibility hu adm).mpr h, fun t ht w => ?_⟩
    obtain ⟨a,b⟩ := (admissibility hu adm).mp ht
    exact r t a b w.val w.property
  · rintro ⟨h,r⟩
    exact ⟨(admissibility hu adm).mp h,fun t a b w hw => r t ((admissibility hu adm).mpr ⟨a,b⟩) ⟨w,hw⟩⟩

end Release62
