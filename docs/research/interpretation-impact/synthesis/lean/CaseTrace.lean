import CompareCases
/- Justify a clause by a derivation from its primitive guards. The two
   origins are roles for evidence, not a finding of independence. A
   faulty origin removes a guarantee and reopens the corresponding bit. -/
namespace S5Trace
open S5Cases S5Ground S5Panel
structure Slot where
  word : Wording
  linked : Bool
  position : Nat
  leader : Nat
  bidder : Nat
  considered : Bool

namespace Slot
variable (w : Slot)
def first := w.leader == w.bidder
def next := w.considered && !trigger w.word w.linked w.leader w.bidder w.position
def pair := code w.first w.next
def premise := w.word = .th ∧ w.linked = true ∧ top w.position = true

theorem clause (h : w.premise) :
    w.next = (w.considered && !w.first) := by
  simp [next,trigger,S3Examples.blocked,h.1,h.2.1,h.2.2,first]
theorem exclusion (h : w.premise) : w.pair ≠ "11" := by
  rw [pair,w.clause h]
  cases w.first <;> cases w.considered <;> decide

-- This is the projected image of the one identified restriction,
-- without other vetoes, the ranking evidence or individual entitlements.
theorem image (x : String) :
    (∃ q : Slot, q.premise ∧ q.pair = x) ↔ x ∈ ["00","01","10"] := by
  constructor
  · rintro ⟨q,h,rfl⟩
    rw [pair,q.clause h]
    cases q.first <;> cases q.considered <;> decide
  · intro j
    simp at j
    rcases j with rfl|rfl|rfl
    · exact ⟨⟨.th,true,2,1,2,false⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    · exact ⟨⟨.th,true,2,1,2,true⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    · exact ⟨⟨.th,true,2,1,1,true⟩,⟨rfl,rfl,rfl⟩,rfl⟩

-- Freeze only the projection. This does not claim that each pair is
-- realized by a participant. The role-comparison probe is synthetic.
theorem readout (x : String) :
    (∃ q : Slot, q.premise ∧ q.pair = x) ↔
      ∃ e ∈ pTH_rule0.menu, e.id = "claim_scope" ∧ x ∈ e.allow := by
  rw [image]
  simp [pTH_rule0]

theorem ablation :
    (Slot.mk .th true 2 1 1 true).pair = "10" ∧
    (Slot.mk .spb true 2 1 1 true).pair = "11" ∧
    (Slot.mk .th false 2 1 1 true).pair = "11" ∧
    (Slot.mk .th true 3 1 1 true).pair = "11" := by decide
end Slot

inductive Root | text | identity
inductive Atom | clause | address | valid
def law : Rules Root Atom where
  fact i a := (i = .text ∧ a = .clause) ∨ (i = .identity ∧ a = .address)
  step l r a := l = .clause ∧ r = .address ∧ a = .valid

def means (w : Slot) : Atom → Prop
  | .clause => w.word = .th
  | .address => w.linked = true ∧ top w.position = true
  | .valid => w.pair ≠ "11"

theorem route : law.Trace .valid [.text,.identity] :=
  by
    have l : law.Trace .clause [Root.text] := .start (Or.inl ⟨rfl,rfl⟩)
    have h : law.Trace .address [Root.identity] := .start (Or.inr ⟨rfl,rfl⟩)
    have t : law.step .clause .address .valid := ⟨rfl,rfl,rfl⟩
    exact Rules.Trace.apply t l h

-- Neither a document alone nor a mapping alone certifies this purpose.
theorem binding (ok : Root → Prop) :
    law.Has ok .valid ↔ ok .text ∧ ok .identity := by
  constructor
  · intro h
    let need : Atom → Prop := fun a => match a with
      | .clause => ok .text
      | .address => ok .identity
      | .valid => ok .text ∧ ok .identity
    apply (law.independent ok .valid).mp h need
    constructor
    · rintro i a f (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> exact f
    · rintro a b c ⟨rfl,rfl,rfl⟩ x y
      exact ⟨x,y⟩
  · rintro ⟨x,y⟩
    exact ⟨_,route,by simp [Rules.Clear,x,y]⟩

-- Externalization: endorsements of the clause and address may fail
-- together. Do not infer either from a favorable administrative action.
def model (allowed : (Root → Prop) → Prop) : S5Trust.Model Slot Unit (Root → Prop) :=
  ⟨fun _ => True,allowed,fun ok _ => ok .text ∧ ok .identity,fun _ w => w.pair ≠ "11"⟩
variable (D : Slot → Prop) (allowed : (Root → Prop) → Prop)
theorem licensing (auth : ∀ w, D w → ∃ ok, allowed ok ∧
    (ok .text → w.word = .th) ∧ (ok .identity → w.linked = true ∧ top w.position = true)) :
    law.Licence (model allowed) (fun _ => True) D id (fun _ => .valid) means := by
  refine ⟨?_,fun _ _ h _ i => (binding h).mpr i,fun _ _ _ _ v => v⟩
  intro w f
  obtain ⟨ok,a,b,c⟩ := auth w f
  refine ⟨trivial,ok,a,?_,?_⟩
  · rintro i q l (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact b l
    · exact c l
  · rintro i j k ⟨rfl,rfl,rfl⟩ v u
    exact w.exclusion ⟨v,u⟩

theorem safe (auth : ∀ w, D w → ∃ ok, allowed ok ∧
    (ok .text → w.word = .th) ∧ (ok .identity → w.linked = true ∧ top w.position = true))
    (p : Slot → Prop) (h : (model allowed).Release (fun _ => True) p) : ∀ w, D w → p w :=
  law.external (model allowed) (fun _ => True) D id (fun _ => .valid) means p
    (licensing _ _ auth) h

end S5Trace
