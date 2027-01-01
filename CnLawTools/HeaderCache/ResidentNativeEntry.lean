import CnLawTools.HeaderCache.ResidentFrontendCore
import CnLaw.Kernel.Syntax.Compiler.Command

/-- Optional diagnostic only: use the same frontend with actual author
compiler native symbols linked into its interpreter. -/
unsafe def main (args : List String) : IO Unit :=
  ResidentFrontend.main args
