import CnLaw.Kernel.Source.Basic

namespace CnLaw

/-- Stable logical identity of a provision across editions.
Intentionally separate from verbatim text hashes and mutable printed numbering. -/
structure ProvisionId where
  key : String
  deriving DecidableEq, Repr, Inhabited

/-- Edition-local structural address: text edition, printed article number,
and arbitrary-depth 1-based structural path (without binding a text digest). -/
structure ProvisionAddr where
  corpusId : String
  article : ArticleId
  path : StructuralPath
  deriving DecidableEq, Repr, Inhabited

/-- Generic, versionable codec interface for mapping edition-local addresses
to and from external coding schemes (for example, independently formalized
versioned standards such as GB/T 47277-2026 or external URIs), without
hardcoding any specific standard in the kernel. -/
structure ExternalCodeScheme (Code : Type) where
  schemeId : String
  encode : ProvisionAddr → Option Code
  decode : Code → Option ProvisionAddr

def ExternalCodeScheme.RoundTrip {Code : Type} (s : ExternalCodeScheme Code)
    (a : ProvisionAddr) : Prop :=
  ∀ c, s.encode a = some c → s.decode c = some a

/-- A reference into a particular corpus snapshot. The digest is the SHA-256
recorded by the corpus manifest. The empty path denotes the article itself;
a component is the one-based ordinal of a child in its source structure. -/
structure TextPosition where
  corpusId : String
  sha256 : String
  article : ArticleId
  path : StructuralPath
  deriving DecidableEq, Repr

/-- A citation whose site and target are arbitrary-depth pinned positions
in verified corpus snapshots. -/
structure PinnedRef where
  site : TextPosition
  target : TextPosition
  words : String
  deriving DecidableEq, Repr

namespace TextPosition

/-- Project out the edition-local structural address without the verbatim hash. -/
def addr (p : TextPosition) : ProvisionAddr :=
  ⟨p.corpusId, p.article, p.path⟩

/-- Pin a valid article or numbered paragraph from the skeleton loaded with
this digest index. Historical (repealed) paragraphs have valid locations too. -/
def ofLoc? (digestFor : String → Option String) (l : Loc) : Option TextPosition := do
  let path ← l.structuralPath?
  let digest ← digestFor l.sec.lawId
  return ⟨l.sec.lawId, digest, l.sec.articleId, path⟩

/-- Validate an article-relative arbitrary-depth path against the edition's actual source structure. -/
def ofPath? (digestFor : String → Option String) (sec : Sec) (path : StructuralPath) :
    Option TextPosition :=
  if sec.hasPath path then
    match digestFor sec.lawId with
    | some digest => some ⟨sec.lawId, digest, sec.articleId, path⟩
    | none => none
  else
    none

/-- Check whether `p` structurally exists in one of the loaded statutes
(independent of whether its digest matches). Use the standard tail-position
first-match search at both levels; a match requires the complete predicate,
so an earlier duplicate corpus or article without the path cannot hide a
later valid structural position. `List.isSome_find?` proves the same existence
condition as the ordinary Boolean scan. -/
def existsInStatutes (statutes : List Statute) (p : TextPosition) : Bool :=
  (statutes.find? (fun st =>
    st.id == p.corpusId &&
      (st.sections.find? (fun sec => sec.articleId == p.article && sec.hasPath p.path)).isSome)).isSome

/-- Searching for a witness preserves the existential test, including for duplicate IDs. -/
theorem existsInStatutes_eq_any (statutes : List Statute) (p : TextPosition) :
    p.existsInStatutes statutes =
      statutes.any (fun st => st.id == p.corpusId &&
        st.sections.any (fun sec => sec.articleId == p.article && sec.hasPath p.path)) := by
  simp only [existsInStatutes, List.isSome_find?]

/-- Check both verbatim text digest verification and structural existence in `statutes`. -/
def verifiedIn (digestFor : String → Option String) (statutes : List Statute)
    (p : TextPosition) : Bool :=
  (digestFor p.corpusId == some p.sha256) && p.existsInStatutes statutes

theorem ofLoc_hasPath {digestFor : String → Option String} {l : Loc} {p : TextPosition}
    (h : ofLoc? digestFor l = some p) :
    l.sec.hasPath p.path = true ∧ digestFor p.corpusId = some p.sha256 := by
  unfold ofLoc? at h
  cases hpath : l.structuralPath? with
  | none => simp [hpath] at h
  | some path =>
    cases hdig : digestFor l.sec.lawId with
    | none => simp [hpath, hdig] at h
    | some digest =>
      simp [hpath, hdig] at h
      subst h
      exact ⟨Loc.structuralPath_hasPath hpath, hdig⟩

theorem ofPath_hasPath {digestFor : String → Option String} {sec : Sec}
    {path : StructuralPath} {p : TextPosition}
    (h : ofPath? digestFor sec path = some p) :
    sec.hasPath p.path = true ∧ digestFor p.corpusId = some p.sha256 := by
  unfold ofPath? at h
  cases hp : sec.hasPath path with
  | false => simp [hp] at h
  | true =>
    cases hdig : digestFor sec.lawId with
    | none => simp [hp, hdig] at h
    | some digest =>
      simp [hp, hdig] at h
      subst h
      exact ⟨hp, hdig⟩

end TextPosition

namespace PinnedRef

def validIn (digestFor : String → Option String) (statutes : List Statute)
    (r : PinnedRef) : Bool :=
  r.site.verifiedIn digestFor statutes && r.target.verifiedIn digestFor statutes

theorem validIn_sound {digestFor : String → Option String} {statutes : List Statute}
    {r : PinnedRef} (h : r.validIn digestFor statutes = true) :
    r.site.existsInStatutes statutes = true ∧ r.target.existsInStatutes statutes = true := by
  unfold validIn TextPosition.verifiedIn at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.2, h.2.2⟩

end PinnedRef
end CnLaw
