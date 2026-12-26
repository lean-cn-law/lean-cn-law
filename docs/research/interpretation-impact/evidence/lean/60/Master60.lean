import Forest60
import Identity60
import Finite60
import Block60
namespace Master60
open Forest60 Scope60
variable {W O K V : Type}
-- A world includes the full role assignment. Licensing and the atom map are explicit inputs.
structure Frame (W : Type) where
  tokens : Word
  license : W → Tree → Bool
  atoms : W → Nat → Bool

def semantic (f : Frame W) (w : W) (b : Bool) : Prop :=
  ∃ t, dump t = f.tokens ∧ f.license w t = true ∧ eval (f.atoms w) t = b
def sweep (f : Frame W) (w : W) (b : Bool) :=
  (parse f.tokens).any fun t =>
    f.license w t && decide (run (f.atoms w) (compile .pos t) = b)
def code (f : Frame W) (w : W) := (sweep f w false,sweep f w true)

theorem exactBit (f : Frame W) (w : W) (b : Bool) :
    sweep f w b = true ↔ semantic f w b := by
  simp only [sweep,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    allParses,compile_exact,signed,semantic]
theorem whole (f : Frame W) (x y : W) :
    code f x = code f y ↔ semantic f x = semantic f y := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := Prod.mk.inj h
    funext v
    apply propext
    rw [← exactBit,← exactBit]
    cases v
    · rw [a]
    · rw [b]
  · intro h
    have e (b : Bool) : sweep f x b = sweep f y b := by
      have u : sweep f x b = true ↔ sweep f y b = true := by rw [exactBit,exactBit,h]
      cases l : sweep f x b <;> cases r : sweep f y b <;> simp_all
    exact Prod.ext (e false) (e true)

theorem noCandidate (f : Frame W) (x : W) :
    code f x = (false,false) ↔ ¬∃ t, dump t = f.tokens ∧ f.license x t = true := by
  constructor
  · rintro h ⟨t,d,l⟩
    obtain ⟨n,y⟩ := Prod.mk.inj h
    have u := (exactBit f x (eval (f.atoms x) t)).mpr ⟨t,d,l,rfl⟩
    cases e : eval (f.atoms x) t with
    | false => rw [e,n] at u; contradiction
    | true => rw [e,y] at u; contradiction
  · intro no
    have e (b : Bool) : sweep f x b = false := by
      cases h : sweep f x b with
      | false => rfl
      | true =>
        obtain ⟨t,d,l,_⟩ := (exactBit _ _ _).mp h
        exact False.elim (no ⟨t,d,l⟩)
    exact Prod.ext (e false) (e true)

def law (f : Frame W) (checks : List (Identity60.Check W)) (obs : W → O)
    (test : K → W → V) (ks : List K) :=
  Residual60.Safe (Identity60.Valid checks) obs (semantic f) test ks
theorem adequate (f : Frame W) (checks : List (Identity60.Check W)) (obs : W → O)
    (test : K → W → V) (ks : List K) :
    law f checks obs test ks ↔ Residual60.Safe (Identity60.Valid checks) obs (code f) test ks :=
  ⟨fun h x y p q e m => (whole f x y).mpr (h x y p q e m),
   fun h x y p q e m => (whole f x y).mp (h x y p q e m)⟩

def compute [DecidableEq O] [DecidableEq V] (f : Frame W) (checks : List (Identity60.Check W))
    (pool : List W) (obs : W → O) (test : K → W → V) (cat : List K) (cost : List K → Nat) :=
  Missing60.solve (Identity60.enumerate pool checks) obs (code f) test cat cost

theorem certificate [DecidableEq O] [DecidableEq V] (f : Frame W)
    (checks : List (Identity60.Check W)) (pool : List W) (obs : W → O)
    (test : K → W → V) (cat ks : List K) (cost : List K → Nat)
    (cover : Residual60.Reduces (Identity60.Valid checks) (Identity60.enumerate pool checks)
      obs (code f) test cat)
    (ok : compute f checks pool obs test cat cost = .ok ks) :
    List.Sublist ks cat ∧ law f checks obs test ks ∧
    ∀ q, List.Sublist q cat → law f checks obs test q → cost ks ≤ cost q := by
  have sub : ∀ x ∈ Identity60.enumerate pool checks, Identity60.Valid checks x :=
    fun x m => ((Identity60.enumerateSpec _ _ _).mp m).2
  obtain ⟨m,s,p⟩ := Residual60.optimum sub cover (cost := cost) (ks := ks) ok
  exact ⟨m,(adequate _ _ _ _ _).mpr s,fun q h l => p q h ((adequate _ _ _ _ _).mp l)⟩

theorem refutation [DecidableEq O] [DecidableEq V] (f : Frame W)
    (checks : List (Identity60.Check W)) (pool : List W) (obs : W → O)
    (test : K → W → V) (cat : List K) (cost : List K → Nat) (z : W × W)
    (err : compute f checks pool obs test cat cost = .error z) :
    Identity60.Valid checks z.1 ∧ Identity60.Valid checks z.2 ∧ obs z.1 = obs z.2 ∧
    semantic f z.1 ≠ semantic f z.2 ∧ (∀ k ∈ cat, test k z.1 = test k z.2) ∧
    ∀ q : List K, q ⊆ cat → ¬ law f checks obs test q := by
  have sub : ∀ x ∈ Identity60.enumerate pool checks, Identity60.Valid checks x :=
    fun x m => ((Identity60.enumerateSpec _ _ _).mp m).2
  unfold compute at err
  obtain ⟨x,y,o,d,e,u⟩ := Residual60.impossible sub err
  exact ⟨x,y,o,fun z => d ((whole _ _ _).mpr z),e,fun q h s => u q h ((adequate _ _ _ _ _).mp s)⟩

theorem witnessExists (f : Frame W) (checks : List (Identity60.Check W)) (obs : W → O)
    (test : K → W → V) (cat : List K) :
    ∃ xs : List W, xs.length ≤ 2 * 2 ^ cat.length ∧
      Residual60.Reduces (Identity60.Valid checks) (Identity60.enumerate xs checks)
        obs (code f) test cat := by
  obtain ⟨xs,sub,n,c⟩ := Finite60.finiteWitness (Identity60.Valid checks) obs (code f) test cat
  refine ⟨xs,n,?_⟩
  intro x y rx ry o d
  obtain ⟨a,b,⟨ma,mb,e,u⟩,s⟩ := c x y rx ry o d
  have put (i : W) (m : i ∈ xs) := (Identity60.enumerateSpec xs checks i).mpr ⟨m,sub i m⟩
  exact ⟨a,b,⟨put _ ma,put _ mb,e,u⟩,s⟩
end Master60

#print axioms Master60.exactBit
#print axioms Master60.whole
#print axioms Master60.noCandidate
#print axioms Master60.adequate
#print axioms Master60.certificate
#print axioms Master60.refutation
#print axioms Master60.witnessExists
