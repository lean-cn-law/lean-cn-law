import Lean
import CnLaw.Kernel.Metadata.Declarations
import CnLaw.Kernel.Temporal.Edition.Range

namespace CnLaw.Edition
open Lean

declare_syntax_cat editionIdentityRow
declare_syntax_cat editionHistoryAlias
syntax "legacy_suffix " str : editionHistoryAlias
syntax "| " ident " => " str (editionHistoryAlias)? : editionIdentityRow
syntax "edition_keys " ident " for " str (" deprecated_aliases " str)? " where " editionIdentityRow+ : command

/-- AI: Author each identity once. The type is open; the compiled registry, not
the existence of a key value, determines whether an edition is recorded. -/
macro_rules
  | `(edition_keys $kind:ident for $instrument:str $[deprecated_aliases $since:str]? where $rows:editionIdentityRow*) => do
    let mut commands : Array (TSyntax `command) :=
      #[← `(abbrev $kind := CnLaw.Edition.Key $instrument)]
    let mut entries : Array (TSyntax `term) := #[]
    let mut suffixes : Array (TSyntax `term) := #[]
    let legacy := mkIdentFrom kind (kind.getId.str "legacyReviewSuffixes")
    let registered := mkIdentFrom kind (kind.getId.str "registeredKeys")
    for row in rows do
      match row with
      | `(editionIdentityRow| | $aliasId:ident => $date:str $[$aliasMode:editionHistoryAlias]?) =>
        let key := mkIdentFrom aliasId (kind.getId ++ aliasId.getId)
        let aliasDecl ← match since with
          | some dateOfDeprecation => `(@[deprecated "Use the registered edition key instead of the legacy constructor-style alias." (since := $dateOfDeprecation)]
              abbrev $key : $kind := ⟨$date⟩)
          | none => `(abbrev $key : $kind := ⟨$date⟩)
        commands := commands.push aliasDecl
        entries := entries.push (← `(($key, (CnLaw.Edition.Key.value $key))))
        if let some mode := aliasMode then
          let suffix ← match mode with
            | `(editionHistoryAlias| legacy_suffix $custom:str) => pure custom
            | _ => Macro.throwErrorAt mode "unknown legacy alias policy"
          suffixes := suffixes.push (← `(($key, $suffix)))
      | _ => Macro.throwErrorAt row "expected an edition alias and its stable key"
    commands := commands.push (← `(set_option linter.deprecated false in def $registered : List ($kind × String) := [$entries,*]))
    commands := commands.push (← `(set_option linter.deprecated false in def $legacy : List ($kind × String) := [$suffixes,*]))
    return mkNullNode commands

declare_syntax_cat editionDatePair
declare_syntax_cat editionDateGroup
syntax "(" str ", " "_" ")" : editionDatePair
syntax "(" str ", " num ")" : editionDatePair
syntax ident editionDatePair+ : editionDateGroup
syntax (name := editionsCmd) "edition_family " "for " ident str
  &" titled " str " where " editionDateGroup+ : command

/-- AI: Declare quoted version keys in groups; an underscore keeps commencement unknown. -/
macro_rules
  | `(edition_family for $identity:ident $instrument:str
      titled $title:str where $groups:editionDateGroup*) => do
    unless identity.getId == `registered || identity.getId == `pending do
      Macro.throwErrorAt identity "expected registered or pending"
    let pending := identity.getId == `pending
    let family := mkIdentFrom identity (Name.mkSimple "editionFamily")
    let kind := mkIdentFrom identity (Name.mkSimple "Edition")
    if instrument.getString.trimAscii.isEmpty then
      Macro.throwErrorAt instrument "a catalog needs a nonempty law key"
    let mut keyRows : Array (TSyntax `editionIdentityRow) := #[]
    let mut catalogRows : Array (TSyntax `term) := #[]
    let mut counts : NameMap Nat := {}
    let mut canonicalNames : NameSet := {}
    let mut shortAliases : Array (Ident × Ident) := #[]
    let catalog := mkIdentFrom kind (kind.getId.str "catalog")
    let registered := mkIdentFrom kind (kind.getId.str "registeredKeys")
    let defaults := mkIdentFrom family (Name.mkSimple "articleEditionDefaults")
    let prepared := mkIdentFrom family (Name.mkSimple "articlePreparedWindows")
    for group in groups do
      match group with
      | `(editionDateGroup| $verb:ident $pairs:editionDatePair*) =>
        unless verb.getId == `enacted || verb.getId == `amended do
          Macro.throwErrorAt verb "expected enacted or amended"
        let label := verb.getId.getString!
        for pair in pairs do
          let (version, startDay) ← match pair with
            | `(editionDatePair| ($key:str, _)) => pure (key, none)
            | `(editionDatePair| ($key:str, $day:num)) => pure (key, some day)
            | _ => Macro.throwErrorAt pair "expected a pair (quoted version key, commencement or _)"
          let key := version.getString
          if key.trimAscii.isEmpty then
            Macro.throwErrorAt version "a version key cannot be empty"
          let keyLit : TSyntax `str := ⟨Syntax.mkStrLit key⟩
          let name := Name.mkSimple (label ++ key)
          let canonical := mkIdentFrom version (kind.getId ++ name)
          canonicalNames := canonicalNames.insert canonical.getId
          let start ← match startDay with
            | none => `(none)
            | some day =>
              let year := day.getNat / 10000
              let short := kind.getId.str (label ++ toString year)
              counts := counts.insert short ((counts.find? short).getD 0 + 1)
              shortAliases := shortAliases.push (mkIdentFrom version short, canonical)
              `(some $day)
          keyRows := keyRows.push (← `(editionIdentityRow| | $(mkIdentFrom version name) => $keyLit))
          catalogRows := catalogRows.push (← `(⟨$canonical, $start⟩))
      | _ => Macro.throwErrorAt group "expected an enacted or amended group"
    let aliases ← shortAliases.filterMapM fun (short, canonical) =>
      if counts.find? short.getId == some 1 && !canonicalNames.contains short.getId then
        return some (← `(abbrev $short : $kind := $canonical))
      else pure none
    let commands : Array (TSyntax `command) := #[
      ← `(edition_keys $kind for $instrument where $keyRows*),
      ← `(@[legal_auxiliary "AI: edition identities and declared commencement dates"]
        def $catalog : List (CnLaw.Edition.CatalogRow $instrument) := [$catalogRows,*])]
    let windows ← `((CnLaw.Edition.CatalogRow.compileSuccessive $catalog).get (by decide))
    let commands ← if pending then
      pure (commands.push (← `(@[legal_auxiliary "AI: version catalog with pending law identity"]
        def $family : CnLaw.LawSource.PendingEditionCatalog $instrument :=
          { title := $title, rows := $catalog, uniqueVersions := by decide, windows := $windows })))
    else
      pure (commands ++ #[
        ← `(@[legal_edition_family]
          def $family : CnLaw.Edition.Family $kind :=
            { instrument := $instrument
              registered := CnLaw.Edition.Family.namedRows $instrument $title $registered
              nonempty := by decide
              sameInstrument := by decide
              uniqueKeys := by decide
              uniqueValues := by decide }),
        ← `(@[legal_auxiliary "AI: article edition inputs derived from the instrument's catalog"]
          def $defaults : CnLaw.Edition.ArticleDefaults $kind := ⟨$family, $windows, []⟩),
        ← `(@[legal_auxiliary "Shared window evidence of the registered instrument"]
          def $prepared := CnLaw.Edition.ArticleDefaults.preparedWindows $defaults)])
    return mkNullNode (commands ++ aliases)

end CnLaw.Edition
