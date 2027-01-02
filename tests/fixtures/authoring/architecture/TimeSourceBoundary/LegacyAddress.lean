import CnLaw.Kernel.Source.TextPosition

open CnLaw

-- Address compatibility keeps the pinned digest check and original proof API.
example (p : TextPosition) (d : TemporalValidity.Day) :
    p.resolveValidity (fun _ => none) [] [] d = .unknown .unverifiedDigest :=
  TextPosition.resolveValidity_unverified_digest (fun _ => none) [] [] p d (by simp)

example (p : TextPosition) : p.addr.path = p.path := rfl
example (p : TextPosition) : p.datedTarget? (fun _ => none) = none :=
  TextPosition.other_snapshot_not_resolved (fun _ => none) p (by simp)

#check TextPosition.ofLoc_hasPath
#check PinnedRef.validIn_sound
#check TextPosition.resolveValidityWith_inForce_ancestors_authorized

-- Arbitrary data, including any duplicate corpus/section and any invalid path.
-- The original independently recognizable predicate is unchanged.
example (statutes : List Statute) (p : TextPosition) :
    p.existsInStatutes statutes =
      statutes.any (fun st => st.id == p.corpusId &&
        st.sections.any (fun sec => sec.articleId == p.article && sec.hasPath p.path)) := by
  simp only [TextPosition.existsInStatutes, List.isSome_find?]

namespace ExistsInStatutesControl
private def good : Sec :=
  { id := "foreign#article1", lawId := "foreign", articleNo := 1, status := .inForce,
    subs := [("1", .inForce)], childPaths := [[1, 2]] }
private def noPath : Sec :=
  { good with childPaths := [] }
private def orphan : Sec :=
  { good with subs := [] }
private def wrongArticle : Sec :=
  { good with articleNo := 2 }
private def corpus (id : String) (sections : List Sec) : Statute :=
  { id, titleZh := "", titleEn := "", level := .nationalLaw, enactedDate := "",
    effectiveDate := "", chinaLawPath := "", sections }
private def pos : TextPosition := ⟨"foreign", "independent-digest", 1, [1, 2]⟩

example : pos.existsInStatutes [] = false := by decide
example : pos.existsInStatutes [corpus "other" [good]] = false := by decide
example : pos.existsInStatutes [corpus "foreign" [wrongArticle, noPath, orphan]] = false := by decide
example : pos.existsInStatutes [corpus "foreign" [noPath], corpus "foreign" [good]] = true := by decide
example : pos.existsInStatutes [corpus "foreign" [noPath, orphan, good]] = true := by decide
example : pos.existsInStatutes [corpus "foreign" [good], corpus "foreign" [noPath]] = true := by decide
example : ({ pos with path := [0, 2] }).existsInStatutes [corpus "foreign" [good]] = false := by decide
example : ({ pos with sha256 := "untrusted" }).existsInStatutes [corpus "foreign" [good]] = true := by decide
example : ({ pos with sha256 := "untrusted" }).verifiedIn (fun _ => some "expected")
    [corpus "foreign" [good]] = false := by decide

-- Scale stress beyond current registry, without selecting by corpus alone.
-- No maxRecDepth increase: all irrelevant rows follow the same ordinary search.
example : pos.existsInStatutes (List.replicate 300 (corpus "other" [good]) ++
    [corpus "foreign" [noPath], corpus "foreign" [good]]) = true := by decide
end ExistsInStatutesControl
