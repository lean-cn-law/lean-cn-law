namespace Inputs32
structure Row where
  current : Bool
  high : Bool
  institution : Bool
  byRequest : Bool
  decrease : Bool
  deriving Repr, DecidableEq
def examples : List Row := [⟨false,false,false,false,false⟩,⟨false,true,false,false,true⟩,⟨true,false,true,true,false⟩,⟨true,true,true,true,true⟩]
def applied : List Nat := [114]
def crossRef : List Nat := [585]
def trafficRef : List Nat := [47]
def linked : List Nat := [585, 114]
def standing := true
def exceptionCue := true && true
def hasConsent := true
def hasIncome := true && true
def badFaith := true && true && true
def thresholdCue := true && true
end Inputs32
