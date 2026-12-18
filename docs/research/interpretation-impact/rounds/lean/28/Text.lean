namespace Text28
open Atom28
inductive Key where
  | voluntary | risky | participantHarm | intent | gross | covered | role | failed | harm | thirdParty | afterBearing | signal | exclusive | noConsent | similar | requested | lossHard | benefitProven
  deriving DecidableEq
def player : Expr Key := (.conj (.conj (.conj (.atom .voluntary) (.atom .risky)) (.atom .participantHarm)) (.neg (.alt (.atom .intent) (.atom .gross))))
def org : Expr Key := (.conj (.conj (.conj (.conj (.atom .covered) (.atom .role)) (.atom .failed)) (.atom .harm)) (.atom .thirdParty))
def stage : Expr Key := (.conj org (.atom .afterBearing))
def stop : Expr Key := (.neg (.atom .signal))
def income : Expr Key := (.conj (.conj (.conj (.conj (.conj (.atom .exclusive) (.atom .noConsent)) (.atom .similar)) (.atom .requested)) (.atom .lossHard)) (.atom .benefitProven))
end Text28
