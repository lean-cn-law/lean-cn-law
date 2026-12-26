namespace CnLaw.Semantics.GiftRevocation
inductive Holder where
  | donor | heir | legalRepresentative | other
  deriving DecidableEq, Repr

structure Gift where
  delivered : Bool
  rightsTransferred : Bool
  notarized : Bool
  /-- 已认定属于依法不得撤销的公益、道德义务性质赠与。 -/
  protectedPurpose : Bool

def atWill (g : Gift) (h : Holder) : Bool :=
  h == .donor && !g.rightsTransferred && !g.notarized && !g.protectedPurpose
end CnLaw.Semantics.GiftRevocation
