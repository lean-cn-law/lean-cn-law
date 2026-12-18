namespace Probe35
open Forest35 Scope35 Run35
variable {F V T K : Type}

def distinguishes (v : T → F → V) (t : T) (alts : List T) (xs : List F) :=
  ∀ u ∈ alts, ∃ x ∈ xs, v u x ≠ v t x

/-- Each selected rival can only disagree on probes bearing its own color.
Consequently every separating list has at least as many probes as colors. -/
theorem packing (v : T → F → V) (t : T) (alts : List T)
    (colors : List K) (label : F → K) (uniq : colors.Nodup)
    (needs : ∀ k ∈ colors, ∃ u ∈ alts, ∀ x, v u x ≠ v t x → label x = k)
    (xs : List F) (h : distinguishes v t alts xs) : colors.length ≤ xs.length := by
  have sub : colors ⊆ xs.map label := by
    intro k hk
    obtain ⟨u,hu,only⟩ := needs k hk
    obtain ⟨x,hx,d⟩ := h u hu
    exact List.mem_map.mpr ⟨x,hx,only x d⟩
  simpa only [List.length_map] using uniq.length_le_of_subset sub

theorem certificate (v : T → F → V) (t : T) (alts : List T) (xs : List F) :
    distinguishes v t alts xs ↔
      ¬∃ u ∈ alts, ∀ x ∈ xs, v u x = v t x := by
  constructor
  · rintro h ⟨u,hu,ok⟩
    obtain ⟨x,hx,d⟩ := h u hu
    exact d (ok x hx)
  · intro no u hu
    apply Classical.byContradiction
    intro bad
    exact no ⟨u,hu,fun x hx => Classical.byContradiction fun d => bad ⟨x,hx,d⟩⟩

def guard (a b : Bool) := a && !b
theorem assocLoss (a b c : Bool) :
    guard a (guard b c) ≠ guard (guard a b) c ↔ a = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> decide

abbrev Fact := Bool × Bool × Bool × Bool
abbrev Expr := Tree Word
def a : Expr := .leaf ("A","甲")
def b : Expr := .leaf ("B","乙")
def c : Expr := .leaf ("C","丙")
def d : Expr := .leaf ("D","丁")
def pair (x y : Expr) : Expr := .fork ("unless","，除非") x y

def form : Nat → Expr
  | 0 => pair a (pair b (pair c d))
  | 1 => pair a (pair (pair b c) d)
  | 2 => pair (pair a b) (pair c d)
  | 3 => pair (pair a (pair b c)) d
  | _ => pair (pair (pair a b) c) d

def seven := emit (form 0)
def phrase := "甲，除非乙，除非丙，除非丁".toList

theorem spellingOK : licensed dict spelling phrase (form 0) := by
  unfold licensed Lex35.allowed
  constructor
  · simp only [form,pair,a,b,c,d,emit,List.cons_append,List.nil_append,List.forall_mem_cons]
    decide
  · rfl

theorem generated : ∀ k ∈ [0,1,2,3,4], form k ∈ build dict spelling phrase op cl := by
  have h : ∀ k ∈ [0,1,2,3,4], emit (form k) = seven ∧ check op cl false (form k) = true := by
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  intro k hk
  obtain ⟨e,good⟩ := h k hk
  apply (buildExact ..).mpr
  exact ⟨by unfold licensed; rw [e]; exact spellingOK,(checkExact ..).mp good⟩

def interp (x : Fact) : Expr → Bool
  | .leaf (key,_) =>
    if key == "A" then x.1 else if key == "B" then x.2.1 else
      if key == "C" then x.2.2.1 else x.2.2.2
  | .fork _ l r => guard (interp x l) (interp x r)
  | _ => false
def v (k : Nat) (x : Fact) := interp x (form k)
def rivals := [1,2,3,4]
def color (x : Fact) : Nat := if x.2.2.2 then (if x.2.1 then 1 else 3) else 2
def tests3 : List Fact :=
  [(true,false,false,true),(true,false,true,false),(true,true,false,true)]

theorem charge (k : Nat) (hk : k ∈ [1,2,3]) :
    ∀ x, v k x ≠ v 0 x → color x = k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rintro ⟨i,j,m,n⟩
  rcases hk with rfl|rfl|rfl <;> cases i <;> cases j <;> cases m <;> cases n <;> decide

theorem lower (xs : List Fact) (ok : distinguishes v 0 rivals xs) : 3 ≤ xs.length := by
  apply packing v 0 rivals [1,2,3] color (by decide) _ xs ok
  intro k hk
  exact ⟨k,by simp [rivals] at *; grind,charge k hk⟩

theorem upper : distinguishes v 0 rivals tests3 := by
  unfold distinguishes rivals tests3
  decide

theorem hidden (x y : Fact) :
    ∃ k ∈ rivals, v k x = v 0 x ∧ v k y = v 0 y := by
  apply Classical.byContradiction
  intro h
  have z : distinguishes v 0 rivals [x,y] := by
    rw [certificate]
    simpa using h
  exact (by decide : ¬ 3 ≤ 2) (lower [x,y] z)

theorem exposed : ¬∃ k ∈ rivals, ∀ x ∈ tests3, v k x = v 0 x :=
  (certificate ..).mp upper
end Probe35

#print axioms Probe35.packing
#print axioms Probe35.certificate
#print axioms Probe35.assocLoss
#print axioms Probe35.spellingOK
#print axioms Probe35.generated
#print axioms Probe35.charge
#print axioms Probe35.lower
#print axioms Probe35.upper
#print axioms Probe35.hidden
#print axioms Probe35.exposed
