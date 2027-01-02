import External

/- Post-reveal diagnostics. Only a binary encoding of two reported outcomes is used.
   No judicial conclusion or rule is extracted by Lean from prose. -/
namespace ReplayCases
open ModelsTest Joint Verdict CnLaw.Semantics
def rows := [false,true]

def exactLabel (x a : Bool) := decide (x = a)
def hideSecond (x a : Bool) := x || exactLabel x a
def entirelyOpen (_ _ : Bool) := true

/-- Two observed output classes, one tag each. A row is an observation in a
    finite comparison and has no independent authority as an identifier. -/
theorem twin (k : Bool → Bool) (hc : k false = k true) :
    classify k exactLabel rows rows = .forced ∧
    classify k hideSecond rows rows = .mixed ∧
    classify k entirelyOpen rows rows = .mixed ∧
    classify k (fun _ a => !a) rows rows = .safe := by
  have eq : k = fun _ => k true := by funext x; cases x <;> simp [hc]
  generalize he : k true = b at eq
  subst k
  cases b <;> decide

theorem food :
    classify foodKey exactLabel rows rows = .forced ∧
    classify foodKey hideSecond rows rows = .mixed ∧
    classify (fun x => FoodSafetyTenfold.increasedCompensationFen (sale (prices x)))
      exactLabel rows rows = .safe ∧
    classify foodKey (fun _ a => a) rows rows = .safe := by decide

theorem employment (cs : Bool → LaborNoncompete.Clause) (rs : Bool → Bool) :
    let k := fun x => LaborNoncompete.support (cs x) ⟨false,false⟩ (rs x)
    classify k exactLabel rows rows = .forced ∧
    classify k hideSecond rows rows = .mixed ∧
    classify k (fun _ a => a) rows rows = .safe := by
  have he : (fun x => LaborNoncompete.support (cs x) ⟨false,false⟩ (rs x)) =
      (fun _ : Bool => LaborNoncompete.Support.noConclusion) := by
    funext x
    exact no_requests _ _
  dsimp only
  rw [he]
  decide

/-- Under the same old observation, recording a nonempty OUTER set of possibilities
    cannot be treated as evidence that any particular new answer actually occurs. -/
theorem weakening :
    classify foodKey (fun _ a => a) rows rows = .safe ∧
    classify foodKey exactLabel rows rows = .forced ∧
    classify foodKey entirelyOpen rows rows = .mixed ∧
    classify foodKey (fun x a => x && a) rows rows = .inconsistent ∧
    classify (fun x : Fin 0 => x) (fun _ (_ : Bool) => true) [] rows = .empty := by
  decide

theorem correlated :
    classify (fun _ : Bool => ()) entirelyOpen rows rows = .mixed ∧
    (∀ h : Bool, Exact (fun _ : Bool => ()) (fun _ => h)) ∧
    (∀ h : Bool, ¬ Exact (fun _ : Bool => ()) (fun x => xor h x)) := by
  exact ⟨by decide,Joint.crossing.2⟩

theorem missing_question :
    let e := fun x q : Bool => x && q
    let low := fun q : Bool => q = false
    let high := fun _ : Bool => True
    Cover.Covers foodKey e low ∧ ¬ Cover.Covers foodKey e high ∧
    ¬ ∃ d : Prop, ∀ s, Cover.Between low high s → (d ↔ Cover.Covers foodKey e s) := by
  intro e l u
  have s : Cover.Covers foodKey e l := by
    intro q h x y _
    have eq : q = false := h
    simp [e,eq]
  have n : ¬ Cover.Covers foodKey e u := by
    intro h
    have bad : false = true := h true True.intro false true rfl
    cases bad
  exact ⟨s,n,Cover.no_verdict foodKey e l u (fun _ _ => True.intro) s n⟩

end ReplayCases

#print axioms ReplayCases.twin
#print axioms ReplayCases.food
#print axioms ReplayCases.employment
#print axioms ReplayCases.weakening
#print axioms ReplayCases.correlated
#print axioms ReplayCases.missing_question
