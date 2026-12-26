import Std

namespace Adaptive56

variable {W A Q : Type} (ask : Q → W → Bool)
  (t : W → A → Prop) (ok : (A → Prop) → Prop)

def part (s : W → Prop) (q : Q) (b : Bool) (w : W) := s w ∧ ask q w = b

def gap (s : W → Prop) (a : A) :=
  (∃ w, s w ∧ t w a) ∧ ¬ (∀ w, s w → t w a)

def bad (s : W → Prop) := (∃ w, s w) ∧ ¬ ok (gap t s)

-- Only a reachable leaf needs a single reliable interval for its whole cell.
theorem leafIff (s : W → Prop)
    (down : ∀ u v : A → Prop, (∀ a, u a → v a) → ok v → ok u) :
    ¬ bad t ok s ↔ ((∃ w, s w) → ∃ l u : A → Prop,
      (∀ w, s w → ∀ a, (l a → t w a) ∧ (t w a → u a)) ∧
      ok (fun a => u a ∧ ¬ l a)) := by
  constructor
  · intro h live
    refine ⟨fun a => ∀ w, s w → t w a, fun a => ∃ w, s w ∧ t w a,
      fun w hw _ => ⟨fun p => p w hw, fun p => ⟨w,hw,p⟩⟩, ?_⟩
    exact Classical.byContradiction (fun k => h ⟨live,k⟩)
  · rintro report ⟨live,no⟩
    obtain ⟨l,u,b,e⟩ := report live
    refine no (down _ _ ?_ e)
    rintro a ⟨⟨x,hx,p⟩,k⟩
    exact ⟨(b x hx a).2 p,fun h => k (fun y hy => (b y hy a).1 h)⟩

inductive Tree (Q : Type) where
  | stop
  | node (q : Q) (no yes : Tree Q)

def depth : Tree Q → Nat
  | .stop => 0
  | .node _ l r => max (depth l) (depth r) + 1

def valid (f : Q → W → Bool) (T : W → A → Prop) (tol : (A → Prop) → Prop) :
    Tree Q → (W → Prop) → Prop
  | .stop, s => ¬ bad T tol s
  | .node q l r, s =>
      valid f T tol l (part f s q false) ∧ valid f T tol r (part f s q true)

def wins (s : W → Prop) (n : Nat) := ∃ x : Tree Q, depth x ≤ n ∧ valid ask t ok x s

def force (f : Q → W → Bool) (T : W → A → Prop) (tol : (A → Prop) → Prop) :
    Nat → (W → Prop) → Prop
  | 0, s => bad T tol s
  | n+1, s => bad T tol s ∧ ∀ q, ∃ b, force f T tol n (part f s q b)

theorem dual (s : W → Prop) (n : Nat) :
    wins ask t ok s n ↔ ¬ force ask t ok n s := by
  induction n generalizing s with
  | zero =>
    constructor
    · rintro ⟨x,h,v⟩
      cases x with
      | stop => exact v
      | node q l r => simp [depth] at h
    · exact fun h => ⟨.stop,Nat.le_refl _,h⟩
  | succ n ih =>
    rw [force]
    constructor
    · rintro ⟨x,h,v⟩ ⟨hbad,hstep⟩
      cases x with
      | stop => exact v hbad
      | node q l r =>
        change max (depth l) (depth r) + 1 ≤ n + 1 at h
        obtain ⟨b,hb⟩ := hstep q
        cases b
        · exact (ih (part ask s q false)).mp ⟨l,by omega,v.1⟩ hb
        · exact (ih (part ask s q true)).mp ⟨r,by omega,v.2⟩ hb
    · intro h
      by_cases hbad : bad t ok s
      · have cut : ∃ q, ∀ b, ¬ force ask t ok n (part ask s q b) := by
          apply Classical.byContradiction
          intro no
          refine h ⟨hbad,fun q => ?_⟩
          exact Classical.byContradiction (fun k => no ⟨q,fun b hb => k ⟨b,hb⟩⟩)
        obtain ⟨q,hq⟩ := cut
        obtain ⟨l,hl,vl⟩ := (ih _).mpr (hq false)
        obtain ⟨r,hr,vr⟩ := (ih _).mpr (hq true)
        refine ⟨.node q l r,?_,vl,vr⟩
        change max (depth l) (depth r) + 1 ≤ n + 1
        omega
      · exact ⟨.stop,Nat.zero_le _,hbad⟩

theorem unreachable (s : W → Prop) (empty : ¬ ∃ w, s w) (n : Nat) :
    wins ask t ok s n ∧ ¬ force ask t ok n s := by
  have w : wins ask t ok s n := ⟨.stop,Nat.zero_le _,fun h => empty h.1⟩
  exact ⟨w,(dual ask t ok s n).mp w⟩

theorem minimum (s : W → Prop) (n : Nat) :
    (wins ask t ok s n ∧ ∀ m, wins ask t ok s m → n ≤ m) ↔
    ¬ force ask t ok n s ∧ (0 < n → force ask t ok (n-1) s) := by
  constructor
  · rintro ⟨w,least⟩
    refine ⟨(dual ask t ok s n).mp w,fun pos => ?_⟩
    apply Classical.byContradiction
    intro h
    have := least _ ((dual ask t ok s (n-1)).mpr h)
    omega
  · rintro ⟨h,lo⟩
    refine ⟨(dual ask t ok s n).mpr h,?_⟩
    rintro m ⟨x,hx,v⟩
    apply Nat.le_of_not_gt
    intro lt
    exact (dual ask t ok s (n-1)).mp ⟨x,by omega,v⟩ (lo (by omega))

theorem unbounded (s : W → Prop) :
    (¬ ∃ n, wins ask t ok s n) ↔ ∀ n, force ask t ok n s := by
  constructor
  · exact fun h n => Classical.byContradiction (fun k => h ⟨n,(dual ask t ok s n).mpr k⟩)
  · rintro h ⟨n,w⟩
    exact (dual ask t ok s n).mp w (h n)

-- One invariant suffices at all horizons. No limit world is needed.
theorem trap (s : W → Prop) :
    (¬ ∃ n, wins ask t ok s n) ↔
      ∃ R : (W → Prop) → Prop, R s ∧
        ∀ u, R u → bad t ok u ∧ ∀ q, ∃ b, R (part ask u q b) := by
  constructor
  · intro h
    refine ⟨fun u => ¬ ∃ n, wins ask t ok u n,h,?_⟩
    intro u hu
    refine ⟨(unbounded ask t ok u).mp hu 0,fun q => ?_⟩
    apply Classical.byContradiction
    intro no
    have solve (b : Bool) : ∃ n, wins ask t ok (part ask u q b) n :=
      Classical.byContradiction (fun k => no ⟨b,k⟩)
    obtain ⟨_,l,_,vl⟩ := solve false
    obtain ⟨_,r,_,vr⟩ := solve true
    exact hu ⟨depth (.node q l r),.node q l r,Nat.le_refl _,vl,vr⟩
  · rintro ⟨R,hs,hstep⟩
    apply (unbounded ask t ok s).mpr
    intro n
    induction n generalizing s with
    | zero => exact (hstep s hs).1
    | succ n ih =>
      refine ⟨(hstep s hs).1,fun q => ?_⟩
      obtain ⟨b,hb⟩ := (hstep s hs).2 q
      exact ⟨b,ih _ hb⟩

-- Equality questions on Nat. Even an adaptive strategy can be answered "no".
def eqQ (q w : Nat) := decide (w = q)

theorem tailLower (tol : (Nat → Prop) → Prop)
    (down : ∀ u v : Nat → Prop, (∀ a, u a → v a) → tol v → tol u)
    (reject : ∀ k : Nat, ¬ tol (fun a => k ≤ a)) :
    ¬ ∃ n, wins eqQ (fun w a => w = a) tol (fun _ => True) n := by
  apply (trap eqQ (fun w a => w = a) tol (fun _ => True)).mpr
  refine ⟨fun s => ∃ k : Nat, ∀ w, k ≤ w → s w,⟨0,fun _ _ => trivial⟩,?_⟩
  rintro s ⟨k,h⟩
  constructor
  · refine ⟨⟨k,h k (Nat.le_refl _)⟩,fun g => reject k (down _ _ ?_ g)⟩
    intro a ha
    exact ⟨⟨a,h a ha,rfl⟩,fun p => Nat.succ_ne_self a (p (a+1) (h _ (by omega)))⟩
  · intro q
    refine ⟨false,k+q+1,fun w hw => ⟨h w (by omega),?_⟩⟩
    have ne : w ≠ q := by omega
    simp [eqQ,ne]

end Adaptive56

#print axioms Adaptive56.leafIff
#print axioms Adaptive56.dual
#print axioms Adaptive56.unreachable
#print axioms Adaptive56.minimum
#print axioms Adaptive56.unbounded
#print axioms Adaptive56.trap
#print axioms Adaptive56.tailLower
