module
import CnLawTools.HeaderCache.ResidentFrontendCore

/-- Ordinary private resident entry. It does not link any author compiler. -/
public unsafe def main (args : List String) : IO Unit :=
  ResidentFrontend.main args
