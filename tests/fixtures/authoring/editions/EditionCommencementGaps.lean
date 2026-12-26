import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Temporal.Edition.Index

open CnLaw

namespace EditionGapLast

edition_family for registered "fixture-edition-gap-last" titled "生效未知的后续版" where
  enacted ("A", 20200101)
  amended ("B", _)

#guard articleEditionDefaults.windows.isEmpty
#guard ((editionFamily.reference? .enacted2020).bind
  (editionFamily.windowFor? articleEditionDefaults.windows)).isNone

end EditionGapLast

namespace EditionGapBetween

edition_family for registered "fixture-edition-gap-between" titled "生效未知的中间版" where
  enacted ("A", 20200101)
  amended ("B", _) ("C", 20220101) ("D", 20230101)

#guard (articleEditionDefaults.windows.map (·.edition.value)) == ["C", "D"]
#guard ((editionFamily.reference? .amended2022).bind
  (editionFamily.windowFor? articleEditionDefaults.windows)).any
    (fun w => w.statusAt 20221231 == .inForce && w.statusAt 20230101 != .inForce)
#guard ((editionFamily.reference? .amended2023).bind
  (editionFamily.windowFor? articleEditionDefaults.windows)).any
    (fun w => w.statusAt 20300101 == .inForce)
#guard (Edition.CatalogRow.compileSuccessive
  [⟨Edition.amended2023, some 20230101⟩, ⟨Edition.«amendedB», none⟩,
    ⟨Edition.enacted2020, some 20200101⟩]).isNone

-- The point index must preserve the unknown commencement gap; it cannot
-- extend the known predecessor into the missing interval.
private def gapIndex := editionFamily.windowIndex articleEditionDefaults.windows
  [.enacted2020, .«amendedB», .amended2022, .amended2023]
#guard gapIndex.selectionAt 20210101 == .incompleteEvidence
#guard (gapIndex.activeAt 20221231).map Prod.fst == [.amended2022]
#guard (gapIndex.activeAt 20230101).map Prod.fst == [.amended2023]
#guard (gapIndex.queryAt? (fun e => some e) 20210101).isNone
#guard gapIndex.queryAt? (fun e => some e) 20230101 == some .amended2023

-- Duplicate evidence is rejected by the same verifier, not silently resolved
-- by the index. An actual overlapping pair is a conflict, not a newest win.
private def overlappingWindows := articleEditionDefaults.windows.map fun row =>
  if row.edition == .amended2022 then { row with window := { row.window with ending := none } }
  else row
private def overlappingIndex := editionFamily.windowIndex overlappingWindows [.amended2022,.amended2023]
#guard overlappingIndex.selectionAt 20230101 == .conflictingVersions
#guard (overlappingIndex.queryAt? (fun e => some e) 20230101).isNone
private def duplicateIndex := editionFamily.windowIndex
  (articleEditionDefaults.windows ++ articleEditionDefaults.windows) [.amended2022,.amended2023]
#guard duplicateIndex.selectionAt 20230101 == .incompleteEvidence
end EditionGapBetween
