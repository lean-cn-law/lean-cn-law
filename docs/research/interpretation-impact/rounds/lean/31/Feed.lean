namespace Feed31
open Text31
inductive Key where
  | clause | invoked | other | requested | malicious | over | excessiveLegal
  | moving | stationary | signal | exclusive | confirmedNoConsent | similar | lossHard
  deriving DecidableEq, Repr
def above (a l : Nat) : Bool := decide (10*a > 13*l)
def objection : Head × Cue Key := (⟨"64.3",.deniedGround,.objection⟩,.sole (.both (.fact .clause) (.fact .invoked)) (.fact .other))
def ordinary : Head × Cue Key := (⟨"65.3",.usualDenial,.reduction⟩,.both (.fact .requested) (.fact .malicious))
def threshold : Head × Cue Key := (⟨"65.2",.usualPermission,.excessFinding⟩,.fact .over)
def mayReduce : Head × Cue Key := (⟨"585.2",.permission,.reduction⟩,.both (.fact .requested) (.fact .excessiveLegal))
def stop : Head × Cue Key := (⟨"G90",.duty,.stop⟩,.exception (.either (.fact .moving) (.fact .stationary)) (.fact .signal))
def income : Head × Cue Key := (⟨"G189",.permission,.incomeReference⟩,.both (.both (.fact .exclusive) (.both (.fact .similar) (.fact .confirmedNoConsent))) (.both (.fact .requested) (.fact .lossHard)))
def rows := [objection,ordinary,threshold,mayReduce,stop,income]
end Feed31
