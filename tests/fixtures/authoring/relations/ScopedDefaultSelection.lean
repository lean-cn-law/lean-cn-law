import CnLaw.Kernel.Interpretation.Authority.DefaultSelection

namespace CnLaw.InterpretiveAuthority
open CnLaw.Interpretation

namespace ScopedDefaultRegression

-- Synthetic proof inputs. Neither the organization, text nor its readings are law.
private def issuer : CnLaw.Organization.OrgId := ⟨"fixture-issuer"⟩

private def policy : CompetencePolicy := fun ref matter =>
  if ref = .organization issuer ∧ matter = .statuteMeaning then .established else .negated

private def source (document : String) (models : List Nat) : SourceReadings Nat :=
  { readings := models
    authorization :=
      { basis := { kind := .legislativeInterpretation, sourceTitle := "fixture",
                   documentNumber := document, effectiveDate := some 20300102 }
        issuer := .organization issuer
        matter := .statuteMeaning
        procedure := { publishedAsOfficialGazette := true, documentNumber := document,
                       documentNumberIssuer := some issuer, numberMatchesForm := true,
                       formIsRecognized := true }
        publication := ⟨20300101, 20300102, 20300102, none⟩
        issuerVerified := .established, textVerified := .established, factsVerified := .established } }

private def covers (_ : InterpretiveAuthorization) (_ : Nat) (exactQuestion : Bool) : Prop :=
  exactQuestion = true

private def classify (selection : DefaultSelection Nat Source Nat) : String × Nat :=
  match selection with
  | .localDecision n => ("local", n)
  | .fromSource _ n => ("applicable", n)
  | .unresolvedSourceText _ => ("text unresolved", 0)
  | .unresolvedSources _ _ _ => ("multiple sources", 0)
  | .pendingAuthorityOrCoverage _ _ => ("verification pending", 0)

example : classify (selectDefault 100 [
    (source "A" [200]).assess policy covers 20300101 true (.established rfl)]) = ("local", 100) := rfl

example : classify (selectDefault 100 [
    (source "A" [200]).assess policy covers 20300102 true (.established rfl)]) = ("applicable", 200) := rfl

example : classify (selectDefault 100 [
    (source "A" [200]).assess policy covers 20300102 false (.excluded (by intro h; cases h))]) = ("local", 100) := rfl

example : classify (selectDefault 100 [
    (source "A" [200]).assess policy covers 20300102 true .unknown]) = ("verification pending", 0) := rfl

example : classify (selectDefault 100 [
    (source "A" [200]).assess (fun _ _ => .undetermined) covers 20300102 true (.established rfl)]) =
      ("verification pending", 0) := rfl

example : classify (selectDefault 100 [
    (source "A" [200, 201]).assess policy covers 20300102 true (.established rfl)]) =
      ("text unresolved", 0) := rfl

example : classify (selectDefault 100 [
    (source "A" []).assess policy covers 20300102 true (.established rfl)]) = ("text unresolved", 0) := rfl

example : classify (selectDefault 100 [
    (source "A" [200]).assess policy covers 20300102 true (.established rfl),
    (source "B" [201]).assess policy covers 20300102 true (.established rfl)]) = ("multiple sources", 0) := rfl

example : selectForComparison "informal" [("informal", 100), ("model A", 200), ("model B", 201)] =
    some 100 := rfl

example : selectForComparison "same key" [("same key", 100), ("same key", 200)] = none := rfl

end ScopedDefaultRegression

end CnLaw.InterpretiveAuthority
