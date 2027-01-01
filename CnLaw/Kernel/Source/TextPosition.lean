import CnLaw.Kernel.Source.TextPosition.Address
import CnLaw.Kernel.Temporal.TemporalValidity

/-! Validate one independently pinned address against the actual source and
resolve its legally authoritative provision window. Address alone carries
no validity judgment. -/
namespace CnLaw
namespace TextPosition

/-- Unified provision-level text validity query for arbitrary-depth positions with an
independently verified boundary-exception layer (`verify`, `exceptions`).
Verifies the snapshot digest and structural existence first, then resolves validity
via `TemporalValidity.resolveProvisionWith` without silently degrading to parent scopes. -/
def resolveValidityWith (digestFor : String → Option String) (statutes : List Statute)
    (verify : TemporalValidity.BoundaryException → Bool)
    (exceptions : List TemporalValidity.BoundaryException)
    (rows : List TemporalValidity.ProvisionWindow) (p : TextPosition)
    (d : TemporalValidity.Day) : TemporalValidity.ValidityAnswer :=
  if digestFor p.corpusId != some p.sha256 then
    .unknown .unverifiedDigest
  else if !p.existsInStatutes statutes then
    .unknown .nonexistentPosition
  else
    TemporalValidity.resolveProvisionWith verify exceptions rows p.corpusId p.article p.path d

/-- Unified provision-level text validity query with no boundary exceptions. -/
def resolveValidity (digestFor : String → Option String) (statutes : List Statute)
    (rows : List TemporalValidity.ProvisionWindow) (p : TextPosition)
    (d : TemporalValidity.Day) : TemporalValidity.ValidityAnswer :=
  p.resolveValidityWith digestFor statutes (fun _ => false) [] rows d

/-- Adapt a position to the legacy article/paragraph window lookup.
A different text, a deeper path, and an invalid paragraph cannot fall back
to a nearby row. A legacy target uses paragraph zero for the article root. -/
def datedTarget? (digestFor : String → Option String) (p : TextPosition) :
    Option TemporalValidity.Target := do
  guard (digestFor p.corpusId == some p.sha256)
  let paragraph ← match p.path with
    | [] => some 0
    | [n + 1] => some (n + 1)
    | _ => none
  let (base, suffix) ← p.article.numberedParts?
  return ⟨p.corpusId, base, suffix, paragraph⟩

theorem other_snapshot_not_resolved (digestFor : String → Option String) (p : TextPosition)
    (h : digestFor p.corpusId ≠ some p.sha256) : datedTarget? digestFor p = none := by
  simp [datedTarget?, h, guard]

theorem resolveValidity_unverified_digest (digestFor : String → Option String)
    (statutes : List Statute) (rows : List TemporalValidity.ProvisionWindow)
    (p : TextPosition) (d : TemporalValidity.Day)
    (h : digestFor p.corpusId ≠ some p.sha256) :
    p.resolveValidity digestFor statutes rows d = .unknown .unverifiedDigest := by
  unfold resolveValidity resolveValidityWith
  have hne : (digestFor p.corpusId != some p.sha256) = true := by
    simp [bne, h]
  simp [hne]

theorem resolveValidity_nonexistent_position (digestFor : String → Option String)
    (statutes : List Statute) (rows : List TemporalValidity.ProvisionWindow)
    (p : TextPosition) (d : TemporalValidity.Day)
    (hdig : digestFor p.corpusId = some p.sha256)
    (hmiss : p.existsInStatutes statutes = false) :
    p.resolveValidity digestFor statutes rows d = .unknown .nonexistentPosition := by
  unfold resolveValidity resolveValidityWith
  simp [hdig, hmiss]

theorem resolveValidityWith_determined_sound
    {digestFor : String → Option String} {statutes : List Statute}
    {verify : TemporalValidity.BoundaryException → Bool}
    {exceptions : List TemporalValidity.BoundaryException}
    {rows : List TemporalValidity.ProvisionWindow} {p : TextPosition}
    {d : TemporalValidity.Day} {st : TemporalValidity.ValidityStatus}
    {basis : TemporalValidity.ValidityBasis}
    (h : p.resolveValidityWith digestFor statutes verify exceptions rows d = .determined st basis) :
    digestFor p.corpusId = some p.sha256 ∧
    (∃ statute ∈ statutes, statute.id = p.corpusId ∧
      ∃ sec ∈ statute.sections, sec.articleId = p.article ∧ sec.hasPath p.path = true) ∧
    basis.window ∈ rows ∧
    basis.window.scope.covers p.corpusId p.article p.path = true ∧
    basis.window.statusAt d = st ∧
    basis.isDirect = basis.window.scope.isExact p.corpusId p.article p.path := by
  unfold resolveValidityWith at h
  cases hdig : (digestFor p.corpusId != some p.sha256) with
  | true => simp [hdig] at h
  | false =>
    cases hex : p.existsInStatutes statutes with
    | false => simp [hdig, hex] at h
    | true =>
      simp only [hdig, hex, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at h
      have hdigEq : digestFor p.corpusId = some p.sha256 := by
        simpa [bne] using hdig
      have hexStruct :
          ∃ statute ∈ statutes, statute.id = p.corpusId ∧
            ∃ sec ∈ statute.sections, sec.articleId = p.article ∧ sec.hasPath p.path = true := by
        unfold existsInStatutes at hex
        simp only [List.isSome_find?, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hex
        rcases hex with ⟨statute, hstMem, hstId, sec, hsecMem, hsecArt, hsecPath⟩
        exact ⟨statute, hstMem, hstId, sec, hsecMem, hsecArt, hsecPath⟩
      have hprov := TemporalValidity.resolveProvisionWith_determined_sound h
      exact ⟨hdigEq, hexStruct, hprov.1, hprov.2.1, hprov.2.2.1, hprov.2.2.2⟩

theorem resolveValidity_determined_sound
    {digestFor : String → Option String} {statutes : List Statute}
    {rows : List TemporalValidity.ProvisionWindow} {p : TextPosition}
    {d : TemporalValidity.Day} {st : TemporalValidity.ValidityStatus}
    {basis : TemporalValidity.ValidityBasis}
    (h : p.resolveValidity digestFor statutes rows d = .determined st basis) :
    digestFor p.corpusId = some p.sha256 ∧
    (∃ statute ∈ statutes, statute.id = p.corpusId ∧
      ∃ sec ∈ statute.sections, sec.articleId = p.article ∧ sec.hasPath p.path = true) ∧
    basis.window ∈ rows ∧
    basis.window.scope.covers p.corpusId p.article p.path = true ∧
    basis.window.statusAt d = st ∧
    basis.isDirect = basis.window.scope.isExact p.corpusId p.article p.path :=
  resolveValidityWith_determined_sound h

theorem resolveValidityWith_inForce_ancestors_authorized
    {digestFor : String → Option String} {statutes : List Statute}
    {verify : TemporalValidity.BoundaryException → Bool}
    {exceptions : List TemporalValidity.BoundaryException}
    {rows : List TemporalValidity.ProvisionWindow} {p : TextPosition}
    {d : TemporalValidity.Day} {basis : TemporalValidity.ValidityBasis}
    (h : p.resolveValidityWith digestFor statutes verify exceptions rows d = .determined .inForce basis) :
    ∀ anc ∈ rows, anc.scope.covers p.corpusId p.article p.path = true →
      ∃ a ∈ rows, a.scope = anc.scope ∧ (a.statusAt d = .inForce ∨
        ∃ ex ∈ exceptions, ex.authorizes verify a p.corpusId p.article p.path d = true) := by
  unfold resolveValidityWith at h
  cases hdig : (digestFor p.corpusId != some p.sha256) with
  | true => simp [hdig] at h
  | false =>
    cases hex : p.existsInStatutes statutes with
    | false => simp [hdig, hex] at h
    | true =>
      simp only [hdig, hex, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at h
      exact TemporalValidity.resolveProvisionWith_inForce_ancestors_authorized h

theorem resolveValidity_inForce_all_ancestors_inForce
    {digestFor : String → Option String} {statutes : List Statute}
    {rows : List TemporalValidity.ProvisionWindow} {p : TextPosition}
    {d : TemporalValidity.Day} {basis : TemporalValidity.ValidityBasis}
    (h : p.resolveValidity digestFor statutes rows d = .determined .inForce basis) :
    ∀ anc ∈ rows, anc.scope.covers p.corpusId p.article p.path = true →
      ∃ a ∈ rows, a.scope = anc.scope ∧ a.statusAt d = .inForce := by
  intro anc hrow hcov
  obtain ⟨a, ha, hscope, hst | ⟨ex, hmem, _⟩⟩ :=
    resolveValidityWith_inForce_ancestors_authorized h anc hrow hcov
  · exact ⟨a, ha, hscope, hst⟩
  · cases hmem

end TextPosition

end CnLaw
