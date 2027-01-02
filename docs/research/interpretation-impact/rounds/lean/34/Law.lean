namespace Law34
open CnLaw.Semantics.TortLiabilityBoundaries CnLaw.Semantics.LiquidatedDamagesAdjustment
open CnLaw.Examples.GuidingCases CnLaw.Interpretation
open Delta34
def onGround (ex human property intent gross : Bool) :=
  ex && (human || (property && (intent || gross)))
theorem humanDelta (ex old new property intent gross : Bool) :
    onGround ex old property intent gross ≠ onGround ex new property intent gross ↔
      ex = true ∧ old ≠ new ∧ (property && (intent || gross)) = false := by
  cases ex <;> cases old <;> cases new <;> cases property <;>
    cases intent <;> cases gross <;> decide
theorem reusable {X : Type} (D : X → Prop) (e h k p i g : X → Bool) :
    (∀ x, D x → onGround (e x) (h x) (p x) (i x) (g x) =
                 onGround (e x) (k x) (p x) (i x) (g x)) ↔
    (∀ x, D x → e x = true → (p x && (i x || g x)) = false → h x = k x) := by
  constructor
  · intro eq x d en off
    exact Classical.byContradiction fun ne =>
      (humanDelta ..).mpr ⟨en,ne,off⟩ (eq x d)
  · intro keep x d
    apply Classical.byContradiction
    intro ne
    obtain ⟨en,sep,off⟩ := (humanDelta ..).mp ne
    exact sep (keep x d en off)
theorem maskedChange :
    onGround true false true false true = onGround true true true false true ∧
    onGround true false false false true ≠ onGround true true false false true := by decide
theorem ifBroader (e x y p i g : Bool) (inc : x = true → y = true)
    (a : onGround e x p i g = true) : onGround e y p i g = true := by
  simp [onGround] at a ⊢
  exact ⟨a.1,a.2.imp inc id⟩
def refusal16 (a b c d : Bool) := a && b && !(c || d)
def passes16 (a b c d : Bool) := nested a b (c || d)
theorem gate16 (a b c d : Bool) :
    passes16 a b c d = (a && !(refusal16 a b c d)) ∧
      (passes16 a b c d || refusal16 a b c d) = a ∧
      (passes16 a b c d && refusal16 a b c d) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem noVerdict (a b c d : Bool) (h : passes16 a b c d = true) :
    ∃ x y : Bool, (passes16 a b c d && x) ≠ (passes16 a b c d && y) :=
  ⟨false,true,by simp [h]⟩
def ground64 (invokes other : Bool) := invokes && !other
theorem exclusive (a b : Bool) : ground64 a b ≠ a ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide
def prohibited64 (a b outcome : Bool) := ground64 a b && outcome
theorem onlyAgainst (a b : Bool) :
    (prohibited64 a b true = false ∧ prohibited64 a b false = false) ↔
      ground64 a b = false := by cases a <;> cases b <;> decide
def risk (v r a i g : Bool) := selfRiskParticipantOutcome v r a i g == .noLiability
theorem riskBody (v r a i g : Bool) :
    risk v r a i g = (v && r && a && !i && !g) := by
  cases v <;> cases r <;> cases a <;> cases i <;> cases g <;> decide
def narrow (v r a i g : Bool) := risk (!v) r a i g
def wide (v r a i g : Bool) := !(v && r) && a && !i && !g
theorem parseGap (v r a i g : Bool) :
    narrow v r a i g ≠ wide v r a i g ↔
    r = false ∧ a = true ∧ i = false ∧ g = false := by
  cases v <;> cases r <;> cases a <;> cases i <;> cases g <;> decide
theorem movingGap (v r a i g : Bool) :
    risk v r a i g ≠ narrow v r a i g ↔
    r = true ∧ a = true ∧ i = false ∧ g = false := by
  cases v <;> cases r <;> cases a <;> cases i <;> cases g <;> decide
theorem widerGap (v r a i g : Bool) :
    risk v r a i g ≠ wide v r a i g ↔ a = true ∧ i = false ∧ g = false := by
  cases v <;> cases r <;> cases a <;> cases i <;> cases g <;> decide
theorem kept90 (m : Motion) (signal : Bool) :
    stopDuty ⟨m,signal⟩ = !signal := by cases m <;> cases signal <;> rfl
theorem scope90 (eligible : Bool) :
    ((eligible && !(stopDuty gc90)) ≠ (!(eligible && stopDuty gc90))) ↔
      eligible = false := by cases eligible <;> decide
theorem change189 (e : Stream189) (id₁ id₂ : String) (ne : id₁ ≠ id₂) :
    NodeObservation.compareKnown (some (route189 e)) (some (route189 e)) = .sameHere ∧
      (id₁,route189 e) ≠ (id₂,route189 e) := by
  simp [NodeObservation.compareKnown,ne]
theorem missingConsent :
    route189 {sample189 with consent := none} = .missing ∧
    route189 {sample189 with consent := some false} = .mayConsiderBenefit ∧
    route189 {sample189 with consent := some true} = .outside := by decide
end Law34

#print axioms Law34.humanDelta
#print axioms Law34.reusable
#print axioms Law34.maskedChange
#print axioms Law34.ifBroader
#print axioms Law34.gate16
#print axioms Law34.noVerdict
#print axioms Law34.exclusive
#print axioms Law34.onlyAgainst
#print axioms Law34.riskBody
#print axioms Law34.parseGap
#print axioms Law34.movingGap
#print axioms Law34.widerGap
#print axioms Law34.kept90
#print axioms Law34.scope90
#print axioms Law34.change189
#print axioms Law34.missingConsent
