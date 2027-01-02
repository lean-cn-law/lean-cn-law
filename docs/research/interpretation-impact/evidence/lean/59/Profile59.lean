import Envelope59
namespace Profile59
open Envelope59 Share59 Arms59 Surface59 Address59
-- All hidden splits are retained. The value 0 is witnessed by a rectangle.
variable {I J : Type}
def grid (a : I → Bool) (b : J → Bool) (i : I) (j : J) := a i || b j
def mixed (a : I → Bool) (b : J → Bool) := (∃ i, a i = false) ∧ (∃ j, b j = false)
noncomputable def signature (a : I → Bool) (b : J → Bool) : Option ((I → Bool) × (J → Bool)) :=
  open Classical in if mixed a b then some (a,b) else none

theorem box (a : I → Bool) (b : J → Bool) (i : I) (j : J) :
    grid a b i j = false ↔ a i = false ∧ b j = false := by simp [grid]

theorem constant (a : I → Bool) (b : J → Bool) :
    (∀ i j, grid a b i j = true) ↔ ¬ mixed a b := by
  constructor
  · rintro h ⟨⟨i,x⟩,⟨j,y⟩⟩
    have e := (box a b i j).mpr ⟨x,y⟩
    rw [h] at e
    contradiction
  · intro h i j
    cases t : grid a b i j with
    | true => rfl
    | false =>
      obtain ⟨d,e⟩ := (box a b i j).mp t
      exact False.elim (h ⟨⟨_,d⟩,⟨_,e⟩⟩)

theorem decode {a c : I → Bool} {b d : J → Bool} (live : mixed a b)
    (h : ∀ i j, grid a b i j = grid c d i j) :
    a = c ∧ b = d := by
  obtain ⟨⟨i,x⟩,⟨j,y⟩⟩ := live
  have wh := (box c d i j).mp ((h i j).symm.trans ((box a b i j).mpr ⟨x,y⟩))
  exact ⟨funext fun k => by simpa [grid,y,wh.2] using h k j,
    funext fun l => by simpa [grid,x,wh.1] using h i l⟩

theorem same (a c : I → Bool) (b d : J → Bool) :
    (∀ i j, grid a b i j = grid c d i j) ↔ signature a b = signature c d := by
  classical
  by_cases u : mixed a b
  · constructor
    · intro h
      obtain ⟨rfl,rfl⟩ := decode u h
      rfl
    · intro e
      by_cases w : mixed c d
      · simp [signature,u,w] at e
        rw [e.1,e.2]
        exact fun _ _ => rfl
      · simp [signature,u,w] at e
  · have l := (constant a b).mpr u
    rw [show (∀ i j, grid a b i j = grid c d i j) ↔ ∀ i j, grid c d i j = true from
      ⟨fun h i j => (h i j).symm.trans (l i j),fun h i j => (l i j).trans (h i j).symm⟩]
    rw [constant]
    by_cases v : mixed c d <;> simp [signature,u,v]

def byRow (l s r : Txt) (x : Env) := fun i : Fin l.length => x (east l s r i.val)
def byCol (l s r : Txt) (x : Env) := fun j : Fin r.length => x (west l s r j.val)
noncomputable def code (l s r : Txt) (x : Env) := signature (byRow l s r x) (byCol l s r x)
theorem atAddress (l s r : Txt) (x : Env) (i : Fin l.length) (j : Fin r.length) :
    grid (byRow l s r x) (byCol l s r x) i j = eval x (frame l s r i.val j.val) := by
  simp only [byRow,byCol,grid,eval,(factor l s r i.val j.val).1,(factor l s r i.val j.val).2,
    Bool.or_comm]

theorem unchosen (l s r : Txt) (x y : Env) :
    (∀ c, pool l s r c → ans x c = ans y c) ↔ code l s r x = code l s r y := by
  unfold code
  rw [← same]
  constructor
  · intro h i j
    have m := (coordinates l s r i j i.isLt j.isLt).1
    let f := frame l s r i j
    have e := h (fun u => u = f) ⟨⟨_,rfl⟩,fun u t => t.symm ▸ m⟩
    have z : ans x (fun u => u = f) (eval x f) := ⟨f,rfl,rfl⟩
    rw [e] at z
    obtain ⟨_,rfl,v⟩ := z
    rw [atAddress,atAddress]
    exact v.symm
  · intro h c allowed
    have eq (f : Frame) (v : c f) : eval x f = eval y f := by
      obtain ⟨a,b,t⟩ := allCoordinates (allowed.2 f v)
      have e := h ⟨_,a⟩ ⟨_,b⟩
      rw [atAddress,atAddress] at e
      simpa only [t] using e
    funext b
    apply propext
    exact ⟨fun ⟨f,v,e⟩ => ⟨_,v,(eq f v).symm.trans e⟩,
      fun ⟨f,v,e⟩ => ⟨_,v,(eq f v).trans e⟩⟩

theorem aggregateLoss :
    (∀ v, (∃ i j : Bool, grid id id i j = v) ↔ (∃ i j : Bool, grid Bool.not id i j = v)) ∧
    grid id id false false ≠ grid Bool.not id false false := by decide
end Profile59
#print axioms Profile59.box
#print axioms Profile59.constant
#print axioms Profile59.decode
#print axioms Profile59.same
#print axioms Profile59.atAddress
#print axioms Profile59.unchosen
#print axioms Profile59.aggregateLoss
