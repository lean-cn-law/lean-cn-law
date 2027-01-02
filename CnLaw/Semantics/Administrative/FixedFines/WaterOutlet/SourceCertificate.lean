import CnLaw.Semantics.Administrative.FixedFines.WaterOutlet.Article67
import CnLaw.Generated.Corpus.National.cn_07_007
import CnLaw.Kernel.Syntax.Tree.Proof.SourceEvidence

/-! One proved local point of the independently registered historical source.
The proof separates local source/declaration checks from full registry
normalization, using the existing stable entry and selection theorems. -/
namespace CnLaw.Semantics.FixedFine.WaterOutlet.SourceCertificate
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Syntax.Static.Corpus

abbrev archive := CnLaw.Generated.Corpus.National.cn_07_007.archive
private def sources := [article67]
def sourceKey := article67.key `outletPenalty
private def templates := sources.mapM Article.entryTemplates
private def stableTemplate : Option (EntryTemplate Edition Label Bindings) := do
  let rows ← templates.toOption
  rows.flatten.find? (fun item => item.identity == sourceKey)


private theorem ownerRoster : ((Corpus.ownerEntries sources).map (·.1.key)).Nodup := by
  decide +kernel
private theorem instruments : sources.all (·.instrument == article67.instrument) = true := by
  decide +kernel
private theorem geometry : declarationGeometryValid sources = true := by
  decide +kernel
private theorem templateRoster : (templates.toOption.map fun rows =>
    decide ((rows.flatten.map (·.identity.key)).Nodup) &&
      rows.flatten.all (fun r => !r.identity.key.isEmpty)) = some true := by
  decide +kernel
private theorem templatePresent : stableTemplate.isSome = true := by
  decide +kernel
private theorem articleOwns :
    article67.sentences.any (fun sentence => article67.key sentence.owner == sourceKey) = true := by
  decide +kernel

private def template : EntryTemplate Edition Label Bindings := stableTemplate.get templatePresent
private theorem templateExact : stableTemplate = some template :=
  (Option.some_get templatePresent).symm

def localRecord : Except Failure (Record Label Bindings) :=
  (template.bindPin (Corpus.pin archive sources)).read .amended2016

private theorem recordReady : localRecord.toOption.isSome = true := by
  decide +kernel
def record : Record Label Bindings := localRecord.toOption.get recordReady
private theorem recordExact : localRecord = .ok record := exceptOkGet _ recordReady

private theorem refReady : (editionFamily.reference? .amended2016).isSome = true := by
  decide +kernel
def ref := (editionFamily.reference? .amended2016).get refReady
private theorem refExact : editionFamily.reference? .amended2016 = some ref :=
  (Option.some_get refReady).symm
private theorem siteMatch : record.site.matches sourceKey ref = true := by
  decide +kernel
private theorem pinned :
    (Corpus.corpus archive sources sourceKey ref == some record.site) = true := by
  decide +kernel
private theorem textMatch : (record.tree.index.text == record.site.source.quotation) = true := by
  decide +kernel
private theorem lawMatch : record.site.source.provision.law = .registered ref.instrument := by
  decide +kernel
private theorem versionMatch : record.site.source.provision.edition = ref.key := by
  decide +kernel
private def physicalProvision : LawSource.Provision :=
  ⟨.registered "cn_07_007","2016-07-02",.ordinary 67,"1"⟩

private theorem physicalExact : record.site.source.provision = physicalProvision := by
  decide +kernel

private def addressScope : Interval := ⟨0,0⟩
private def printedAddress : LawSource.ArticlePosition := .paragraph "1"
private def printedNumber : ArticleId := .ordinary 67
private def addressDeclaration : AddressDeclaration Edition :=
  ⟨"cn_07_007",sourceKey,article67.domain,addressScope,
    [(addressScope,printedNumber)],[(addressScope,printedAddress)]⟩

private theorem addressGeometryExact :
    addressDeclarations sources = [addressDeclaration] := by
  rfl

-- Only two actual interval cuts are processed. No annotated token trees
-- or registry/model callbacks enter this closed structural calculation.
private theorem addressRunExact :
    addressDeclaration.runs = .ok [(addressScope,printedNumber,printedAddress)] :=
  exceptOkOfToOption _ _ (by decide +kernel)

private theorem addressOrdinal :
    addressDeclaration.domain.ordinal? .amended2016 = some 0 := by
  decide +kernel

private theorem addressParsed :
    LawSource.ArticlePosition.parse? physicalProvision.paragraph = some printedAddress := by
  change LawSource.ArticlePosition.parse? "1" = some (.paragraph "1")
  -- Only a one-character physical address is computed here. The legacy
  -- well-founded String.splitOn recursion needs equation-based CBV rather
  -- than kernel definitional normalization of the entire parser call.
  decide_cbv

private theorem ownersMatch :
    (addressOwnerLookup sources .amended2016 record.site.source.provision).toOption =
      some [sourceKey] := by
  rw [physicalExact]
  unfold addressOwnerLookup
  simp only [Thunk.get,addressOwners,addressGeometryExact]
  rw [addressOwners_single addressDeclaration .amended2016 physicalProvision addressScope
    0 printedNumber printedAddress addressRunExact (by rfl) (by rfl)
    addressParsed addressOrdinal (by rfl) (by rfl) (by rfl)]
  rfl

/-- A verified actual source point together with independent exact printed
owner lookup. No caller-defined archive or model callback supplies the proof. -/
theorem selectedPoint :
    ∃ db, Corpus.registryFor archive editionFamily.reference? sources = .ok db ∧
      ∃ s : Selected db sourceKey, db.atEdition sourceKey .amended2016 = .ok s ∧
        s.record = record ∧ s.edition = .amended2016 ∧ s.ref = ref ∧
        db.exactSource (.unique s.edition s.ref) s.record.site.source = .ok s.record.site := by
  exact registryFor_selectedPoint archive editionFamily.reference? article67 []
    ownerRoster instruments geometry templateRoster sourceKey article67 template
    templateExact (by simp [sources,articleOwns]) .amended2016 ref record recordExact
    refExact (beq_iff_eq.mp pinned) siteMatch textMatch lawMatch versionMatch
    (exceptOkOfToOption _ _ ownersMatch)

end CnLaw.Semantics.FixedFine.WaterOutlet.SourceCertificate
