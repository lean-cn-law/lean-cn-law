namespace Codec34
open Scope34
variable {K : Type}
inductive Token (K : Type) where
  | lit (k : K)
  | no | andOp | unlessOp | allOp
deriving Repr, DecidableEq
def emit : F K → List (Token K)
  | .atom k => [.lit k]
  | .neg a => .no :: emit a
  | .both a b => .andOp :: (emit a ++ emit b)
  | .except a b => .unlessOp :: (emit a ++ emit b)
  | .box a => .allOp :: emit a
def step : Token K → List (F K) → Option (List (F K))
  | .lit k, s => some (.atom k :: s)
  | .no, a::s => some (.neg a :: s)
  | .allOp, a::s => some (.box a :: s)
  | .andOp, a::b::s => some (.both a b :: s)
  | .unlessOp, a::b::s => some (.except a b :: s)
  | _, _ => none
def run : List (Token K) → Option (List (F K))
  | [] => some []
  | t::ts => (run ts).bind (step t)
def parse (ts : List (Token K)) : Option (F K) :=
  match run ts with
  | some [a] => some a
  | _ => none
def render (s : List (F K)) := s.flatMap emit
theorem push (a : F K) (ts : List (Token K)) (s : List (F K)) (h : run ts = some s) :
    run (emit a ++ ts) = some (a::s) := by
  induction a generalizing ts s with
  | atom k => simp [emit,run,h,step]
  | neg a ih => simp [emit,run,ih ts s h,step]
  | box a ih => simp [emit,run,ih ts s h,step]
  | both a b i j => simp [emit,run,List.append_assoc,i _ _ (j ts s h),step]
  | except a b i j => simp [emit,run,List.append_assoc,i _ _ (j ts s h),step]
theorem roundtrip (a : F K) : parse (emit a) = some a := by
  have t := push a [] [] rfl
  rw [List.append_nil] at t
  simp [parse,t]
theorem stepExact (t : Token K) (s u : List (F K)) (h : step t s = some u) :
    render u = t::render s := by
  cases t <;> cases s with
  | nil => simp [step] at h <;> subst u <;> simp [render,emit]
  | cons a xs =>
    cases xs <;> simp [step] at h <;> subst u <;> simp [render,emit,List.append_assoc]
theorem consumes (ts : List (Token K)) (s : List (F K)) (h : run ts = some s) :
    render s = ts := by
  induction ts generalizing s with
  | nil =>
    simp [run] at h
    subst s
    rfl
  | cons t ts ih =>
    rw [run] at h
    cases p : run ts with
    | none => simp [p] at h
    | some u =>
      rw [p] at h
      exact (stepExact t u s h).trans (congrArg (List.cons t) (ih u p))
theorem precise (ts : List (Token K)) (a : F K) :
    parse ts = some a ↔ ts = emit a := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · rename_i p e
      have u := consumes _ _ e
      simp only [Option.some.injEq] at h
      subst p
      simpa [render] using u.symm
    · contradiction
  · rintro rfl
    exact roundtrip a
theorem injective (x y : F K) : emit x = emit y ↔ x = y := by
  constructor
  · intro h
    have q := congrArg parse h
    rw [roundtrip,roundtrip] at q
    exact Option.some.inj q
  · rintro rfl
    rfl
theorem missingOperand : parse ([.unlessOp,.lit ()] : List (Token Unit)) = none := rfl
theorem surplusOperand : parse ([.lit (),.lit ()] : List (Token Unit)) = none := rfl
end Codec34

#print axioms Codec34.push
#print axioms Codec34.roundtrip
#print axioms Codec34.stepExact
#print axioms Codec34.consumes
#print axioms Codec34.precise
#print axioms Codec34.injective
#print axioms Codec34.missingOperand
#print axioms Codec34.surplusOperand
