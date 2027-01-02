import CnLaw.Kernel.Source.LawSource
import CnLaw.Kernel.Syntax.Source.Aliases
import Lean.Parser.Command
import CnLaw.Kernel.Metadata.StaticTags
import CnLaw.Kernel.Temporal.Edition.Ordinals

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
declare_syntax_cat editionClockTime
syntax num : editionClockTime
syntax num ":" num : editionClockTime
syntax num ":" num ":" num : editionClockTime
syntax "(" str ", " "_" ")" : editionDatePair
syntax "(" str ", " num ")" : editionDatePair
syntax "(" str ", " num " at " editionClockTime ")" : editionDatePair
syntax "(" str ", " num " at_tick " num ident ")" : editionDatePair
syntax ident editionDatePair+ : editionDateGroup
syntax (name := editionsCmd) "edition_family " "for " ident str
  &" titled " str (&" time_basis " str)? " where " editionDateGroup+ : command

/-- Clock forms normalize hour/minute/second evidence to seconds in the
explicit legal timeline. The normalized-tick form is for source-authorized
coordinate precision or offsets that require an explicit choice. -/
private def clockTime (time : TSyntax `editionClockTime) :
    MacroM (Nat × TSyntax `term) := do
  let (h, m, s, precision) ← match time with
    | `(editionClockTime| $h:num) =>
      pure (h.getNat, 0, 0, ← `(CnLaw.TemporalValidity.SubdayPrecision.hour))
    | `(editionClockTime| $h:num : $m:num) =>
      pure (h.getNat, m.getNat, 0, ← `(CnLaw.TemporalValidity.SubdayPrecision.minute))
    | `(editionClockTime| $h:num : $m:num : $s:num) =>
      pure (h.getNat, m.getNat, s.getNat, ← `(CnLaw.TemporalValidity.SubdayPrecision.second))
    | _ => Macro.throwErrorAt time "unsupported commencement clock"
  if h >= 24 || m >= 60 || s >= 60 then
    Macro.throwErrorAt time "invalid commencement clock; use an independently evidenced normalized tick when needed"
  return (h * 3600 + m * 60 + s, precision)

private def sourcePrecision (p : Ident) : MacroM (TSyntax `term) := do
  match p.getId with
  | `hour => `(CnLaw.TemporalValidity.SubdayPrecision.hour)
  | `minute => `(CnLaw.TemporalValidity.SubdayPrecision.minute)
  | `second => `(CnLaw.TemporalValidity.SubdayPrecision.second)
  | `fractionalSecond => `(CnLaw.TemporalValidity.SubdayPrecision.fractionalSecond)
  | _ => Macro.throwErrorAt p "expected hour, minute, second or fractionalSecond"


/-- AI: Declare quoted version keys in groups; an underscore keeps commencement unknown. -/
private def expandFamily (input : Syntax) :
    MacroM (Syntax × Option (Ident × Ident × SourceAliases)) := do
  match input with
  | `(edition_family for $identity:ident $instrument:str
      titled $title:str $[time_basis $basis:str]? where $groups:editionDateGroup*) => do
    unless identity.getId == `registered || identity.getId == `pending do
      Macro.throwErrorAt identity "expected registered or pending"
    let pending := identity.getId == `pending
    let time ← match basis with
      | none => `(CnLaw.Edition.Day)
      | some basis =>
        if basis.getString.trimAscii.isEmpty then
          Macro.throwErrorAt basis "a legal time basis must be nonempty"
        else `(CnLaw.TemporalValidity.LegalBoundary $basis)

    let family := mkIdentFrom identity (Name.mkSimple "editionFamily")
    let kind := mkIdentFrom identity (Name.mkSimple "Edition")
    if instrument.getString.trimAscii.isEmpty then
      Macro.throwErrorAt instrument "a catalog needs a nonempty law key"
    let mut keyRows : Array (TSyntax `editionIdentityRow) := #[]
    let mut catalogRows : Array (TSyntax `term) := #[]
    let mut counts : NameMap Nat := {}
    -- The persisted index uses the same unqualified keys as source windows.
    let mut spellings : NameMap Nat := {}
    let mut shortAliases : Array (Ident × Ident × Nat) := #[]
    let catalog := mkIdentFrom kind (kind.getId.str "catalog")
    let registered := mkIdentFrom kind (kind.getId.str "registeredKeys")
    let defaults := mkIdentFrom family (Name.mkSimple "articleEditionDefaults")
    let ordinals := mkIdentFrom family (Name.mkSimple "articleOrdinals")
    let prepared := mkIdentFrom family (Name.mkSimple "articlePreparedWindows")
    for group in groups do
      match group with
      | `(editionDateGroup| $verb:ident $pairs:editionDatePair*) =>
        unless verb.getId == `enacted || verb.getId == `amended do
          Macro.throwErrorAt verb "expected enacted or amended"
        let label := verb.getId.getString!
        for pair in pairs do
          let (version, startDay, precise) ← match pair with
            | `(editionDatePair| ($key:str, _)) => pure (key, none, none)
            | `(editionDatePair| ($key:str, $day:num)) => pure (key, some day, none)
            | `(editionDatePair| ($key:str, $day:num at $time:editionClockTime)) =>
              let (tick, precision) ← clockTime time
              pure (key, some day, some (tick, precision))
            | `(editionDatePair| ($key:str, $day:num at_tick $tick:num $precision:ident)) =>
              let p ← sourcePrecision precision
              pure (key, some day, some (tick.getNat, p))
            | _ => Macro.throwErrorAt pair "expected quoted version key and commencement or _"
          if precise.isSome && basis.isNone then
            Macro.throwErrorAt pair "subday commencement requires an explicit legal time_basis"
          let key := version.getString
          if key.trimAscii.isEmpty then
            Macro.throwErrorAt version "a version key cannot be empty"
          let keyLit : TSyntax `str := ⟨Syntax.mkStrLit key⟩
          let name := Name.mkSimple (label ++ key)
          let canonical := mkIdentFrom version (kind.getId ++ name)
          if spellings.contains name then Macro.throwErrorAt version "duplicate canonical edition"
          let slot := keyRows.size
          spellings := spellings.insert name slot
          let start ← match startDay with
            | none => `(none)
            | some day =>
              -- Old day-only aliases are preserved for already authored laws;
              -- precise catalogs use their explicit quoted reference identities.
              if basis.isNone then
                let year := day.getNat / 10000
                let short := kind.getId.str (label ++ toString year)
                counts := counts.insert short ((counts.find? short).getD 0 + 1)
                shortAliases := shortAliases.push (mkIdentFrom version short, canonical, slot)
              match basis, precise with
              | none, _ => `(some $day)
              | some _, none => `(some (CnLaw.TemporalValidity.LegalBoundary.date $day))
              | some _, some (tick, precision) =>
                let tick : TSyntax `num := ⟨Syntax.mkNumLit (toString tick)⟩
                `(some (CnLaw.TemporalValidity.LegalBoundary.timed $day $tick $precision))
          keyRows := keyRows.push (← `(editionIdentityRow| | $(mkIdentFrom version name) => $keyLit))
          catalogRows := catalogRows.push (← `(⟨$canonical, $start⟩))
      | _ => Macro.throwErrorAt group "expected an enacted or amended group"
    let mut aliases : Array (TSyntax `command) := #[]
    for (short,canonical,slot) in shortAliases do
      let spelling := Name.mkSimple short.getId.getString!
      if counts.find? short.getId == some 1 && !spellings.contains spelling then
        spellings := spellings.insert spelling slot
        aliases := aliases.push (← `(abbrev $short : $kind := $canonical))
    let commands : Array (TSyntax `command) := #[
      ← `(edition_keys $kind for $instrument where $keyRows*),
      ← `(@[legal_auxiliary "AI: edition identities and declared commencements"]
        def $catalog : List (CnLaw.Edition.CatalogRow $instrument $time) := [$catalogRows,*])]
    let windows ← `((CnLaw.Edition.CatalogRow.compileSuccessive $catalog).get (by decide))
    let commands ← if pending then
      pure (commands.push (← `(@[legal_auxiliary "AI: version catalog with pending law identity"]
        def $family : CnLaw.LawSource.PendingEditionCatalog $instrument $time :=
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
          def $defaults : CnLaw.Edition.ArticleDefaults $kind $time := ⟨$family, $windows, []⟩),
        ← `(@[legal_auxiliary "One shared ordinal domain for static source windows"]
          def $ordinals := CnLaw.Edition.EditionOrdinals.from (($family).registered.map Prod.fst)),
        ← `(@[legal_auxiliary "Shared window evidence of the registered instrument"]
          def $prepared := CnLaw.Edition.ArticleDefaults.preparedWindows $defaults)])
    let expanded := mkNullNode (commands ++ aliases)
    if pending then return (expanded, none)
    return (expanded, some (ordinals,prepared,⟨instrument.getString,keyRows.size,spellings,.anonymous⟩))
  | _ => Macro.throwErrorAt input "expected edition family"

/-- The syntax-neutral author reader uses the very same registered spelling
order as the compiler; this is only a raw grammar inspection domain. -/
def sourceAliasesOfSyntax (input : Syntax) : MacroM (Option SourceAliases) := do
  let (_, entry) ← expandFamily input
  return entry.map (fun (_, _, aliases) => aliases)

open Lean.Elab Lean.Elab.Command

@[command_elab editionsCmd] private def registerFamily : CommandElab := fun input => do
  let (expanded, entry) ← liftMacroM (expandFamily input)
  elabCommand expanded
  if let some (id, prepared, aliases) := entry then
    let k ← resolveGlobalConstNoOverload id.raw
    if (sourceAliasIndex.getState (← getEnv)).contains k then
      throwErrorAt id "duplicate source alias index"
    let windows ← resolveGlobalConstNoOverload prepared.raw
    modifyEnv fun env => sourceAliasIndex.addEntry env (k, { aliases with prepared := windows })

end CnLaw.Edition
