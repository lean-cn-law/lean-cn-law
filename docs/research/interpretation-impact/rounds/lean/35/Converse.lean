namespace Converse35
open Probe35 Run35 Forest35 Scope35
theorem exactFive :
    build dict spelling phrase op cl = [form 0,form 1,form 2,form 3,form 4] := by
  rfl

/-- Audit arbitrary externally proposed trees against a fixed policy, independently
of how the external search produced them. Surface identity is a separate premise. -/
theorem requirements {K A : Type} [DecidableEq A] (d : List (Tok K))
    (w : Tok K → List A) (s : List A) (o c : K → Bool)
    (external : Tree K → Prop) :
    (∀ t, external t → t ∈ build d w s o c) ↔
    (∀ t, external t → Lex35.spell w (emit t) = s) ∧
    (∀ t, external t → starts o t = false ∧ edges o c t) ∧
    (∀ t, external t → ∀ z ∈ emit t, z ∈ d ∧ w z ≠ []) := by
  constructor
  · intro h
    exact ⟨fun t m => ((buildExact ..).mp (h t m)).1.2,
      fun t m => ((buildExact ..).mp (h t m)).2,fun t m => ((buildExact ..).mp (h t m)).1.1⟩
  · rintro ⟨surf,policy,tokens⟩ t m
    exact (buildExact ..).mpr ⟨⟨tokens t m,surf t m⟩, policy t m⟩
end Converse35

#print axioms Converse35.exactFive
#print axioms Converse35.requirements
