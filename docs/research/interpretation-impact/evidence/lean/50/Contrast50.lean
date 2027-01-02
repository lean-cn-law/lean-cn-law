import Anchor50
namespace Contrast50
open Text31 Lex31 Syntax50 Anchor50 Basis50 Source40
def h : Head := ⟨"局部词义对照",.duty,.stop⟩
def a (b : Bool) : Tok Bool := ⟨'甲',[],.name b⟩
def c : Tok Bool := ⟨'且',[],.con⟩
def n : Tok Bool := ⟨'非',[],.neg⟩
def w (b : Bool) := [a b,c,n]
def proposal (d : List (List (Tok Bool))) : Rule Bool Bool :=
  ⟨h,"甲且非甲".toList,Text16.Phrase.atom,fun _ => true,d⟩
def joint := proposal [w false,w true]
def mixed := proposal [[a false,a true,c,n]]
def pair (x y : Bool) : Reading Bool :=
  ([a x,c,n,a y],.both (.fact x) (.negative (.fact y)))
def consistent (p : Reading Bool) := ∃ x, p = pair x x

theorem cross :
    contamination (form joint) Anchor50.uses consistent (pair true false) := by
  refine ⟨⟨⟨rfl,rfl,rfl⟩,?_⟩,?_⟩
  · intro t u
    simp only [Anchor50.uses,pair,List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl
    · exact ⟨pair true true,⟨true,rfl⟩,List.mem_cons_self⟩
    · exact ⟨pair true true,⟨true,rfl⟩,by simp [Anchor50.uses,pair]⟩
    · exact ⟨pair true true,⟨true,rfl⟩,by simp [Anchor50.uses,pair]⟩
    · exact ⟨pair false false,⟨false,rfl⟩,List.mem_cons_self⟩
  · rintro ⟨x,e⟩
    have eq := congrArg Prod.fst e
    cases x <;> cases eq

theorem impossibleOne (d : List (Tok Bool)) : generated (proposal [d]) ≠ consistent :=
  oneInsufficient _ _ ⟨_,cross⟩ d rfl

theorem surfaceFlip : run joint id = [] ∧ run mixed id = [h] := by decide

def narrow : Cue Bool := .both (.negative (.fact false)) (.fact true)
def broad : Cue Bool := .negative (.both (.fact false) (.fact true))
def t : List (Mark Bool) := [.neg,.name false,.con,.name true]
theorem ambiguity :
    narrow ∈ parse t.length t ∧ broad ∈ parse t.length t ∧
    ¬raw (fun _ => False) narrow ∧ raw (fun _ => False) broad :=
  ⟨(forest _ _).mpr rfl,(forest _ _).mpr rfl,fun x => x.2,fun x => x.1⟩

/-- Keeping a coherent reading profile is necessary even when each
individual head seems reproducible. -/
def law (x a : Bool) := x = a
def extra (i : Option Bool) (a : Bool) := ∀ b, i = some b → b = a

theorem sameMarginals :
    (∀ a, (∃ x, law x a) ↔ ∃ i, extra i a) ∧
    (∃ i, ∀ a, extra i a) ∧ ¬∃ x, ∀ a, law x a := by
  refine ⟨fun a => ⟨fun _ => ⟨none,by intro b e;cases e⟩,fun _ => ⟨a,rfl⟩⟩,
    ⟨none,by intro a b e;cases e⟩,?_⟩
  rintro ⟨x,hx⟩
  have p : x = false := hx false
  exact Bool.noConfusion (p.symm.trans (hx true))
end Contrast50

#print axioms Contrast50.cross
#print axioms Contrast50.impossibleOne
#print axioms Contrast50.surfaceFlip
#print axioms Contrast50.ambiguity
#print axioms Contrast50.sameMarginals
