-- @audit-tag native-registry-lookup
import CnLaw.Kernel.Syntax.Source.Changes
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«098-LocalCongressTerms»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace Native106RegistryProof
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution

private def article := LocalCongressTerms.article98
private def archivePin := HistoricalCorpus.pin [article]
private def archiveCorpus := HistoricalCorpus.corpus [article]
private def reference := articlePreparedWindows.referenceFor?
private def noTargets (_ : ProvisionId) (_ : Edition) (_ : Lean.Name) :
    List (ProvisionId × Lean.Name) := []

-- Article.entries uses its actual declared windows/independent corpus pin.
-- This is the actual public low-level register input for Article98 alone,
-- not the full HistoricalCorpus.registryFor (whose model/term chain remains to prove).
private def entries98 : List (Entry Edition Label Bindings) :=
  (article.entries archivePin).toOption.get (by decide +kernel)

private theorem actualKeys :
    entries98.map (·.identity.key) =
      ([`originalFive, `originalThree, `revisedFive, `revisedThree, `uniformTerm].map
        (fun owner => (article.key owner).key)) := by decide +kernel

private theorem distinctKeys : (entries98.map (·.identity.key)).Nodup := by
  rw [actualKeys]
  decide +kernel

private theorem nonemptyKeys : ∀ entry ∈ entries98, ¬ entry.identity.key.isEmpty := by
  have h : (entries98.map (·.identity.key)).all (!·.isEmpty) = true := by
    rw [actualKeys]
    decide +kernel
  intro entry member
  have good := List.all_eq_true.mp h entry.identity.key (List.mem_map.mpr ⟨entry,member,rfl⟩)
  simpa using good

private def originalFiveEntry : Entry Edition Label Bindings :=
  entries98.get ⟨0, by decide +kernel⟩

private theorem originalFiveMember : originalFiveEntry ∈ entries98 :=
  List.get_mem entries98 ⟨0, by decide +kernel⟩

private theorem originalFiveKey : originalFiveEntry.identity = article.key `originalFive := by
  decide +kernel

-- Closed actual-source linkage to the ordinary public record/read API.
-- Uses generic register completeness; does not reduce registry construction.
theorem historicalEntryBridge :
    ∃ db, register reference archiveCorpus entries98 noTargets = .ok db ∧
      db.reference = reference ∧ db.corpus = archiveCorpus ∧
      (∀ e, db.record (article.key `originalFive) e = originalFiveEntry.read e) := by
  obtain ⟨db, hRegister, hReference, hCorpus, _, hRead, _⟩ :=
    register_lookup reference archiveCorpus entries98 noTargets distinctKeys nonemptyKeys
  refine ⟨db, hRegister, hReference, hCorpus, ?_⟩
  intro e
  rw [← originalFiveKey]
  exact hRead originalFiveEntry originalFiveMember e

-- Separate local certification, to be run independently before selecting.
-- Only one actual tree, never the full registry.
private def localVerified : Bool :=
  match reference .enacted1982, originalFiveEntry.read .enacted1982 with
  | some ref, .ok record =>
    record.site.matches (article.key `originalFive) ref &&
      archiveCorpus (article.key `originalFive) ref == some record.site &&
      record.tree.index.text == record.site.source.quotation
  | _, _ => false

private theorem localVerifiedTrue : localVerified = true := by decide +kernel

-- Actual registered source selection, not merely a provenance implication:
-- the success witness is constructed from actual source-program/edition
-- compatibility and local archive facts, so no whole register is reduced.
theorem historicalSelected :
    ∃ db, register reference archiveCorpus entries98 noTargets = .ok db ∧
      ∃ s : Selected db (article.key `originalFive),
        db.atEdition (article.key `originalFive) .enacted1982 = .ok s := by
  obtain ⟨db, hDb, hReference, hCorpus, hRead⟩ := historicalEntryBridge
  have verified := localVerifiedTrue
  cases hRef : reference .enacted1982 with
  | none => simp [localVerified, hRef] at verified
  | some ref =>
    cases hRec : originalFiveEntry.read .enacted1982 with
    | error issue => simp [localVerified, hRef, hRec] at verified
    | ok record =>
      have refExact : db.reference .enacted1982 = some ref := by rw [hReference]; exact hRef
      have readExact : db.record (article.key `originalFive) .enacted1982 = .ok record := by
        rw [hRead]; exact hRec
      have checked : verify db (article.key `originalFive) ref record = true := by
        simpa [verify, hCorpus, localVerified, hRef, hRec] using verified
      refine ⟨db, hDb, ⟨.enacted1982, ref, record, refExact, readExact, checked⟩, ?_⟩
      exact Archive.atEdition_fromRecord db (article.key `originalFive) .enacted1982 ref record
        refExact readExact checked

-- The same actual registered entry roster proves an unknown key remains absent
-- at every edition; no arbitrary key may borrow a source.
private theorem missingEntryBridge :
    ∃ db, register reference archiveCorpus entries98 noTargets = .ok db ∧
      ∀ e, db.record ⟨"test.unknown.provision"⟩ e = .error .absent := by
  obtain ⟨db, registered, _, _, _, _, missing⟩ :=
    register_lookup reference archiveCorpus entries98 noTargets distinctKeys nonemptyKeys
  refine ⟨db, registered, missing ⟨"test.unknown.provision"⟩ ?_⟩
  rw [actualKeys]
  decide +kernel

-- Same real entry; deliberate invalid variations must preserve first error.
private def emptyKey := { originalFiveEntry with identity := ⟨""⟩ }
#guard match register reference archiveCorpus [emptyKey, originalFiveEntry, originalFiveEntry] noTargets with
  | .error .wrongSource => true | _ => false
#guard match register reference archiveCorpus [originalFiveEntry, originalFiveEntry, emptyKey] noTargets with
  | .error .conflict => true | _ => false

end Native106RegistryProof
