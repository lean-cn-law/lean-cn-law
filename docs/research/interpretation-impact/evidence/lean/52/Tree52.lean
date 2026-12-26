import Prior48
namespace Tree52
open Adaptive
variable {X Q Y : Type}
variable (read : X → Q → Bool) (out : X → Y) (price : Q → Nat) (qs : List Q)

def split (xs : List X) (q : Q) (b : Bool) := xs.filter fun x => read x q == b
def charge (x : X) : Tree Q Bool Y → Nat
  | .stop _ => 0
  | .ask q k => price q + charge x (k (read x q))
def allowed : Tree Q Bool Y → Prop
  | .stop _ => True
  | .ask q k => q ∈ qs ∧ ∀ b, allowed (k b)
def good (xs : List X) (budget : Nat) (t : Tree Q Bool Y) :=
  allowed qs t ∧ ∀ x ∈ xs, run read x t = out x ∧ charge read price x t ≤ budget
def doable (xs : List X) (budget : Nat) := ∃ t, good read out price qs xs budget t
def both (xs : List X) (q : Q) := ∀ b, ∃ x ∈ xs, read x q = b
def same (xs : List X) := ∀ x ∈ xs, ∀ y ∈ xs, out x = out y
def fork (q : Q) (l r : Tree Q Bool Y) := Tree.ask q fun b : Bool => if b then r else l

theorem mem (xs : List X) (q : Q) (b : Bool) (x : X) :
    x ∈ split read xs q b ↔ x ∈ xs ∧ read x q = b := by simp [split]

theorem smaller (xs : List X) (q : Q) (a : both read xs q) (b : Bool) :
    (split read xs q b).length < xs.length := by
  obtain ⟨x,m,e⟩ := a (!b)
  have miss : x ∉ split read xs q b := by
    intro h
    have := (mem read xs q b x).mp h
    cases b <;> simp_all
  have sub : (split read xs q b).Sublist xs := List.filter_sublist
  apply Nat.lt_of_le_of_ne sub.length_le
  intro eq
  exact miss ((sub.eq_of_length eq).symm ▸ m)

theorem constant (xs : List X) (y : Y) (h : ∀ x ∈ xs, out x = y) (budget : Nat) :
    good read out price qs xs budget (.stop y) :=
  ⟨trivial,fun x m => ⟨(h x m).symm,Nat.zero_le _⟩⟩

theorem assemble (xs : List X) (n : Nat) (q : Q) (m : q ∈ qs) (le : price q ≤ n)
    (l r : Tree Q Bool Y)
    (gl : good read out price qs (split read xs q false) (n-price q) l)
    (gr : good read out price qs (split read xs q true) (n-price q) r) :
    good read out price qs xs n (fork q l r) := by
  refine ⟨⟨m,?_⟩,?_⟩
  · intro b
    cases b
    · exact gl.1
    · exact gr.1
  · intro x hx
    simp only [fork,run,charge]
    cases e : read x q with
    | false =>
      obtain ⟨w,h⟩ := gl.2 x ((mem _ _ _ _ _).mpr ⟨hx,e⟩)
      change run read x l = out x ∧ price q + charge read price x l ≤ n
      exact ⟨w,by omega⟩
    | true =>
      obtain ⟨w,h⟩ := gr.2 x ((mem _ _ _ _ _).mpr ⟨hx,e⟩)
      change run read x r = out x ∧ price q + charge read price x r ≤ n
      exact ⟨w,by omega⟩

theorem branch (xs : List X) (n : Nat) (q : Q) (k : Bool → Tree Q Bool Y)
    (g : good read out price qs xs n (.ask q k)) (b : Bool) :
    good read out price qs (split read xs q b) (n-price q) (k b) := by
  refine ⟨g.1.2 b,?_⟩
  intro x m
  obtain ⟨mx,rfl⟩ := (mem _ _ _ _ _).mp m
  obtain ⟨hit,cost⟩ := g.2 x mx
  rw [charge] at cost
  exact ⟨hit,by omega⟩

/-- Prune every query constant on the current set of joint states. Prices
are nonnegative and may be zero. No independence of answers is assumed. -/
theorem firstSplit (xs : List X) (n : Nat) (varied : ¬same out xs)
    (possible : doable read out price qs xs n) :
    ∃ q ∈ qs, both read xs q ∧ price q ≤ n ∧
      ∀ b, doable read out price qs (split read xs q b) (n-price q) := by
  obtain ⟨t,g⟩ := possible
  induction t with
  | stop v =>
    exact (varied (fun x mx y my => (g.2 x mx).1.symm.trans (g.2 y my).1)).elim
  | ask q k ih =>
    by_cases h : both read xs q
    · obtain ⟨x,m,_⟩ := h true
      have pay := (g.2 x m).2
      rw [charge] at pay
      exact ⟨q,g.1.1,h,by omega,fun b => ⟨k b,branch _ _ _ _ _ _ _ _ g b⟩⟩
    · obtain ⟨b,none⟩ := Classical.not_forall.mp h
      apply ih (!b)
      refine ⟨g.1.2 _,?_⟩
      intro x m
      have e : read x q = !b := by
        have ne : read x q ≠ b := fun u => none ⟨x,m,u⟩
        cases b <;> cases f : read x q <;> simp_all
      obtain ⟨w,c⟩ := g.2 x m
      rw [run,e] at w
      rw [charge,e] at c
      exact ⟨w,by omega⟩

def sufficient (xs : List X) := ∀ x ∈ xs, ∀ y ∈ xs,
    (∀ q ∈ qs, read x q = read y q) → out x = out y

theorem onlyPool {t : Tree Q Bool Y} (ok : allowed qs t)
    (x : X) (q : Q) (m : used read x t q) : q ∈ qs := by
  induction t with
  | stop _ => cases m
  | ask j k ih =>
    rcases m with e|a
    · exact e.symm ▸ ok.1
    · exact ih _ (ok.2 _) a

theorem noBypass (xs : List X) (n : Nat) (possible : doable read out price qs xs n) :
    sufficient read out qs xs := by
  obtain ⟨t,h⟩ := possible
  intro x mx y my e
  have r := Adaptive.trace read t x y (fun q u => e q (onlyPool _ _ h.1 x q u))
  exact (h.2 x mx).1.symm.trans (r.trans (h.2 y my).1)
end Tree52

#print axioms Tree52.mem
#print axioms Tree52.smaller
#print axioms Tree52.constant
#print axioms Tree52.assemble
#print axioms Tree52.branch
#print axioms Tree52.firstSplit
#print axioms Tree52.onlyPool
#print axioms Tree52.noBypass
