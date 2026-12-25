import CnLaw.Kernel.Syntax.Source.EditionRegistry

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

end EditionGapBetween
