import CnLaw.Kernel.Interpretation.Authority.Core
import CnLaw.Kernel.Interpretation.Model

/-! Exact typed citations attach authoritative instruments to one independently
registered target. Neither a title nor a proof about the instrument's authority
identifies a particular formalization of the cited wording. -/
namespace CnLaw.InterpretiveAuthority
open CnLaw.LawSource CnLaw.LegalModel

/-- Coordinates in the exact, cited edition's compiled source. A token span
alone has no meaning outside that source. -/
structure ExactInterpretiveTarget where
  source : SourceText
  firstToken : Nat
  tokenCount : Nat

def ExactInterpretiveTarget.matches (citation : ExactInterpretiveTarget)
    (source : SourceText) (first count : Nat) : Bool :=
  citation.source.provision.registeredKey?.isSome && citation.tokenCount != 0 &&
    decide (citation.source = source) && citation.firstToken == first && citation.tokenCount == count

/-- Exact slice in the instrument quotation. Offsets count Unicode scalar values,
are zero-based, and the end is exclusive. They do not depend on tokenization. -/
structure VerifiedSourceExcerpt where
  text : String
  startCharacter : Nat
  endCharacter : Nat

/-- Authority is verified separately from the instrument's unresolved textual readings. -/
structure VerifiedInterpretiveCitation where
  basis : CnLaw.Interpretation.AuthorityBasis
  effectiveOn : Nat
  checkedOn : Nat
  excerpt : VerifiedSourceExcerpt

/-- AI: The instrument's own source tokens and the exact quoted slice. The
authoring adapter obtains the tokens from the compiled sentence, not the
target law, and compares the selected slice with the explicit exact fragment. -/
structure InterpretiveSourceSpan where
  tokens : List String
  excerpt : String

def InterpretiveSourceSpan.matches (span : InterpretiveSourceSpan) (source : SourceText)
    (first count : Nat) : Bool :=
  count != 0 && first + count ≤ span.tokens.length &&
    span.tokens.all (fun token => !token.isEmpty) &&
    String.join span.tokens == source.quotation &&
    !span.excerpt.trimAscii.isEmpty &&
    String.join ((span.tokens.drop first).take count) == span.excerpt

/-- Source-side adapter. The existing authority model checks competence and scope;
the typed citation ties the exact target to the instrument's own reading. -/
structure AuthoritativeTermCitation where
  instrument : LegalModel InterpretiveAuthorization
  target : ExactInterpretiveTarget
  /-- Coordinates in the instrument's quotation, not in the cited law. -/
  firstToken : Nat
  tokenCount : Nat
  sourceSpan : InterpretiveSourceSpan
  policy : CompetencePolicy
  checkedOn : Nat
  cited : ∃ support ∈ instrument.reading.supporting, support.source = target.source ∧
    support.role = .relatedProvision

/-- AI: Bound the origin independently of competence and target matching. -/
def AuthoritativeTermCitation.originMatches (citation : AuthoritativeTermCitation) : Bool :=
  let origin := citation.instrument.reading.source
  origin.provision.registeredKey?.isSome &&
    decide (origin ≠ citation.target.source) &&
    citation.sourceSpan.matches origin citation.firstToken citation.tokenCount

/-- Verification is for this recorded date and scope only. No decision about
current-case applicability or interpretation selection is made here. -/
def AuthoritativeTermCitation.verified? (citation : AuthoritativeTermCitation) :
    Option VerifiedInterpretiveCitation := do
  let authority := citation.instrument.expected
  guard citation.originMatches
  guard (bindingForConclusion citation.policy authority citation.checkedOn)
  let start := (String.join (citation.sourceSpan.tokens.take citation.firstToken)).length
  let text := citation.sourceSpan.excerpt
  return ⟨authority.basis, authority.publication.effectiveOn, citation.checkedOn,
    ⟨text, start, start + text.length⟩⟩

end CnLaw.InterpretiveAuthority
