import Domain59
namespace Release59
open Surface59 Grammar59 Chart59 Leaf59 Local58 Refine59 Domain59
variable {F I W Y : Type}
def Preserves (p : Plan F) (kept : List F) :=
  ∀ u v, p.feasible u = true → p.feasible v = true → SameOn kept u v →
    ∀ f, OkRead p f → value p u f = value p v f
def Alive (p : Plan F) := (∃ f, OkRead p f) ∧ ∃ e, p.feasible e = true
inductive Result (F : Type) where
  | noReading
  | noFact
  | missing (u v : Env F)
  | ready (chosen : List F)

variable (p : Plan F) [DecidableEq F] (catalog : List F)

omit [DecidableEq F] in
theorem parseLive : (readings p).isEmpty = false ↔ ∃ f, OkRead p f := by
  simp only [← readIff]
  cases readings p <;> simp

def classify : Result F :=
  if (readings p).isEmpty then .noReading
  else if (domain p catalog).isEmpty then .noFact
  else
    let r := solve (problem p catalog)
    match r.witness with
    | none => .ready r.chosen
    | some (u,v) => .missing u v

theorem emit (fit : Consistent p) (xs : List F) :
    classify p catalog = .ready xs ↔
      Alive p ∧ Preserves p catalog ∧ xs = (solve (problem p catalog)).chosen := by
  have fact : (domain p catalog).isEmpty = false ↔ ∃ e, p.feasible e = true := by
    rw [← hasInput p catalog fit]
    simp
  unfold classify Alive Preserves
  rw [← parseLive,← fact,← identifies p catalog fit]
  cases (readings p).isEmpty <;> cases (domain p catalog).isEmpty <;>
    cases h : (solve (problem p catalog)).witness <;> simp [h,eq_comm]

theorem sound (fit : Consistent p) {xs : List F} (ok : classify p catalog = .ready xs) :
    Alive p ∧ xs ⊆ catalog ∧ xs.Nodup ∧ Preserves p xs := by
  obtain ⟨act,safe,rfl⟩ := (emit p catalog fit xs).mp ok
  have success := (identifies p catalog fit).mpr safe
  obtain ⟨inside,nodup,_⟩ := solve_spec (problem p catalog)
  have works := success_sound _ _ (cover p catalog fit) success
  refine ⟨act,fun _ m => inside _ m,nodup,?_⟩
  intro u v lu lv same f h
  have reports : report p u = report p v := works (u,v) ⟨lu,lv⟩ same
  exact Pattern59.mapIff.mp reports f ((readIff p f).mpr h)

theorem loss {u v : Env F} (fail : classify p catalog = .missing u v) :
    p.feasible u = true ∧ p.feasible v = true ∧ SameOn catalog u v ∧
    ∃ f, OkRead p f ∧ value p u f ≠ value p v f := by
  have bad : (solve (problem p catalog)).witness = some (u,v) := by
    unfold classify at fail
    split at fail
    · contradiction
    split at fail
    · contradiction
    cases t : (solve (problem p catalog)).witness with
    | none => simp [t] at fail
    | some x =>
      obtain ⟨a,b⟩ := x
      simp only [t,Result.missing.injEq] at fail
      obtain ⟨rfl,rfl⟩ := fail
      rfl
  obtain ⟨⟨a,b⟩,d,h⟩ := failure_certificate _ _ (valid p catalog) _ bad
  refine ⟨a,b,h,?_⟩
  apply Classical.byContradiction
  intro no
  apply d
  exact Pattern59.mapIff.mpr fun f m =>
    Classical.byContradiction fun ne => no ⟨f,(readIff p f).mp m,ne⟩

theorem selfGenerated (fit : Consistent p) :
    (∃ xs, classify p (covered p) = .ready xs) ↔ Alive p := by
  simp only [emit p _ fit]
  have yes : Preserves p (covered p) := (identifies p _ fit).mp (available p fit)
  exact ⟨fun ⟨_,h,_,_⟩ => h,fun h => ⟨_,h,yes,rfl⟩⟩

-- A common interpretation must explain all inputs, not merely one at a time.
def Represents (encode : I → W → Env F) (law : I → W → Y) :=
  ∀ i, (∀ w, p.feasible (encode i w) = true) ∧
      ∃ readOut : List Bool → Y, ∀ w, law i w = readOut (report p (encode i w))

theorem release (fit : Consistent p) {xs : List F} (ok : classify p catalog = .ready xs)
    (encode : I → W → Env F) (law : I → W → Y) (real : Represents p encode law) :
    ∀ i x y, SameOn xs (encode i x) (encode i y) → law i x = law i y := by
  have safe := (sound p catalog fit ok).2.2.2
  intro i x y eq
  obtain ⟨legalFact,readOut,r⟩ := real i
  rw [r,r]
  exact congrArg readOut (Pattern59.mapIff.mpr (fun f m =>
    safe _ _ (legalFact x) (legalFact y) eq f ((readIff p f).mp m)))

-- If all available observations coincide, a further hidden test cannot be inferred.
omit [DecidableEq F] in
theorem hidden (read : W → Env F) (law : W → Y)
    (x y : W) (eq : read x = read y) (d : law x ≠ law y) :
    ¬ ∃ decode : List Bool → Y, ∀ w, law w = decode (report p (read w)) := by
  rintro ⟨decode,h⟩
  exact d (by rw [h,h,eq])
end Release59
#print axioms Release59.parseLive
#print axioms Release59.emit
#print axioms Release59.sound
#print axioms Release59.loss
#print axioms Release59.selfGenerated
#print axioms Release59.release
#print axioms Release59.hidden
