import JointSource
namespace Trace46
open Audit46
variable {X A W E V : Type} (f : Packet X A W E V)
abbrev Sheet (E V : Type) := V × (E → Bool)
def paper : Policy.Model (Sheet E V) E V := ⟨Prod.snd, Prod.fst,(tab f).menu,f.model.price⟩
def claim (m : Family E) (p : Policy.Plan E V) (b : Nat) :=
  ∀ x, f.domain x → ∀ r, mayRead f m x r → holds (paper f) (f.truth x,r) p b

theorem same {v : V} {r s : E → Bool} (eq : ∀ q, active f q → r q = s q)
    (p : Policy.Plan E V) (b : Nat) :
    holds (paper f) (v,r) p b → holds (paper f) (v,s) p b := by
  induction p generalizing b with
  | stop v => exact id
  | ask e l t il it =>
    have step (z : E → Bool) : holds (paper f) (v,z) (.ask e l t) b ↔
        active f e ∧ f.model.price e ≤ b ∧
        holds (paper f) (v,z) (if z e then l else t) (b-f.model.price e) := by
      unfold holds Policy.good
      rw [Policy.legal,Policy.run,Policy.cost]
      change ((active f e ∧ (if z e then _ else _)) ∧ (if z e then _ else _) = _) ∧
        f.model.price e + (if z e then _ else _) ≤ _ ↔ _
      split <;> constructor
      all_goals first
        | (rintro ⟨⟨⟨a,g⟩,h⟩,c⟩; exact ⟨a,by omega,⟨g,h⟩,by omega⟩)
        | (rintro ⟨a,k,⟨g,h⟩,c⟩; exact ⟨⟨⟨a,g⟩,h⟩,by omega⟩)
    rw [step,step]
    rintro ⟨a,u,h⟩
    refine ⟨a,u,?_⟩
    rw [← eq e a]
    cases z : r e <;> simp [z] at h ⊢
    · exact it _ h
    · exact il _ h

variable [DecidableEq E]
def allBits : List E → List (E → Bool)
  | [] => [fun _ => false]
  | e::tail => [false,true].flatMap fun b =>
      (allBits tail).map fun s i => if i = e then b else s i

theorem full (menu : List E) (r : E → Bool) :
    ∃ s ∈ allBits menu, ∀ e ∈ menu, s e = r e := by
  induction menu with
  | nil => exact ⟨_,List.mem_cons_self,fun _ h => nomatch h⟩
  | cons a t ih =>
    obtain ⟨s,m,h⟩ := ih
    refine ⟨fun i => if i = a then r a else s i, List.mem_flatMap.mpr
      ⟨r a,by cases r a <;> simp,List.mem_map.mpr ⟨s,m,rfl⟩⟩,?_⟩
    intro e he
    change (if e = a then r a else s e) = r e
    split
    · subst e; rfl
    · exact h e ((List.mem_cons.mp he).resolve_left (by assumption))

abbrev Filter (W E : Type) := W → (E → Bool) → Bool
variable (m : Family E) (test : Filter W E)
def correct := ∀ w ∈ f.rows, ∀ r, test w r = true ↔ compatible f m w r
def expand : List (Sheet E V) :=
  f.rows.flatMap fun w => ((allBits (tab f).menu).filter (test w)).map fun r => (f.model.target w,r)
theorem listedSheet (s : Sheet E V) : s ∈ expand f test ↔
    ∃ w ∈ f.rows, ∃ r ∈ allBits (tab f).menu, test w r = true ∧ (f.model.target w,r) = s := by
  simp only [expand,List.mem_flatMap,List.mem_map,List.mem_filter,and_assoc]

theorem materialize (c : Evidence f) (t : correct f m test)
    (p : Policy.Plan E V) (b : Nat) :
    claim f m p b ↔ Policy.fits (paper f) (expand f test) p b := by
  constructor
  · intro h s hs
    obtain ⟨w,hw,r,_,pass,rfl⟩ := (listedSheet f test s).mp hs
    obtain ⟨x,hx,u⟩ := (represent f c).2 w hw
    have z := h x hx r ((agree f u m r).2 ((t w hw r).1 pass))
    rw [u.1] at z
    exact z
  · intro h x hx r hr
    obtain ⟨w,hw,u⟩ := (represent f c).1 x hx
    obtain ⟨s,ms,eq⟩ := full (tab f).menu r
    obtain ⟨bad,ok,fit⟩ := (agree f u m r).1 hr
    have pass := (t w hw s).2 ⟨bad,ok,fun q a n => (eq q a).trans (fit q a n)⟩
    rw [u.1]
    exact same f eq p b (h _ ((listedSheet f test _).mpr ⟨w,hw,s,ms,pass,rfl⟩))

variable [DecidableEq V] [Inhabited V]
theorem solve (c : Evidence f) (t : correct f m test) (b : Nat) :
    Policy.can (paper f) (expand f test) b = true ↔ ∃ p, claim f m p b := by
  rw [Policy.certified]
  exact exists_congr fun p => (materialize f m test c t p b).symm

theorem decideAll (c : Evidence f) (t : correct f m test) :
    Policy.can (paper f) (expand f test)
      ((expand f test).length * ((tab f).menu.map f.model.price).sum) = true ↔ unique f m := by
  constructor
  · intro yes x y r dx dy a b
    obtain ⟨p,h⟩ := (solve f m test c t _).1 yes
    have left := (h x dx r a).1
    have right := (h y dy r b).1
    exact left.2.symm.trans ((Policy.indistinguishable (paper f) p _ (f.truth y,r) left.1
      (fun _ _ => rfl)).trans right.2)
  · intro ok
    apply (Policy.boundary (paper f) _ _ (bounded f)).2
    intro a ha b hb diff
    obtain ⟨x,hx,r,_,px,rfl⟩ := (listedSheet f test a).mp ha
    obtain ⟨y,hy,s,_,py,rfl⟩ := (listedSheet f test b).mp hb
    obtain ⟨d,l,u⟩ := (t x hx r).1 px
    obtain ⟨e,j,v⟩ := (t y hy s).1 py
    obtain ⟨q,hq,i,k,ne⟩ := (collisionTest f c m).mp ok x y hx hy diff d e l j
    exact ⟨q,hq,fun eq => ne ((u q hq i).symm.trans (eq.trans (v q hq k)))⟩
end Trace46
