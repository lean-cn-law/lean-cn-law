import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Syntax.EditionRegistry

namespace CnLaw.Semantics.Constitution

edition_family for registered "cn_01_001" titled "中华人民共和国宪法" where
  enacted ("1954-09-20", 19540920) ("1975-01-17", 19750117) ("1978-03-05", 19780305)
  amended ("1979-07-01", 19790701) ("1980-09-10", 19800910)
  enacted ("1982-12-04", 19821204)
  amended ("1988-04-12", 19880412) ("1993-03-29", 19930329) ("1999-03-15", 19990315)
          ("2004-03-14", 20040314) ("2018-03-11", 20180311)

@[deprecated editionFamily (since := "2026-12-17")]
abbrev constitutionFamily := editionFamily

end CnLaw.Semantics.Constitution
