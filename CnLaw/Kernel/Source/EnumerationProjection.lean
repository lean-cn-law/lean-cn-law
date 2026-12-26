import CnLaw.Kernel.Interpretation.Model

namespace CnLaw.LegalModel

/-- Apply one checked equality of representations to the independent entries
for a particular projection. The entries must still cover that exact model. -/
def EnumerationMapping.ofProjectedEquality {α β : Type}
    (reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText)
    (expected : β) (project : β → List α) (entries : List (String × List α)) {reviewed : β}
    (verified : reviewed = expected) (same : entries.flatMap Prod.snd = project reviewed)
    (present : entries.all (fun entry => !(entry.1 == "") && !entry.2.isEmpty) = true := by decide)
    (distinctTerms : (entries.map Prod.fst).Nodup := by decide)
    (distinctValues : (entries.flatMap Prod.snd).Nodup := by decide) :
    EnumerationMapping (CnLaw.LegalModel.mk reading (project expected)) :=
  { entries := entries
    termsPresent := present
    distinctTerms := distinctTerms
    distinctValues := distinctValues
    complete := List.Perm.of_eq (same.trans (congrArg project verified)) }

end CnLaw.LegalModel
