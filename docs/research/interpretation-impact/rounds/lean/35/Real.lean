namespace Real35
open Run35 Forest35 Scope35 Evidence35 Bridge35 CnLaw.Examples.GuidingCases
abbrev E := Tree Word
abbrev Input := Bool × Bool
def src := "未经直播平台同意在其他平台从事类似业务".toList
def x : E := .leaf ("consent","经直播平台同意")
def y : E := .leaf ("consent2","直播平台同意")
def lack : E → E := .front ("absent","未")
def whole : E → E := .front ("without","未经")
def act : E → E := .back ("elsewhere","在其他平台从事类似业务")
def original := build dict spelling src op cl
def cut := build (dict.filter fun t => (tag t).1 != "without") spelling src op cl

theorem raw : original = [lack (act x),act (lack x),whole (act y),act (whole y)] := by rfl
theorem reduced : cut = [lack (act x),act (lack x)] := by rfl

/-- Only interpreted on these four structures, with both consent spans mapped
to the same Boolean. It is not a general lexical semantics. -/
def view (e : E) (i : Input) : Bool :=
  match e with
  | .front _ _ => wide i.1 i.2
  | .back _ _ => narrow i.1 i.2
  | _ => false

theorem profiles (D : Input → Prop) (p : Input → Bool) :
    containsProfile (fun t => t ∈ cut) view D p ↔
      containsProfile (fun t => t ∈ original) view D p := by
  rw [raw,reduced]
  apply (sameProfile _ _ view D ?_).mpr
  · intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact ⟨lack (act x),by simp,fun _ _ => rfl⟩
    · exact ⟨act (lack x),by simp,fun _ _ => rfl⟩
    · exact ⟨lack (act x),by simp,fun _ _ => rfl⟩
    · exact ⟨act (lack x),by simp,fun _ _ => rfl⟩
  · intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at *
    rcases h with rfl|rfl <;> simp

theorem lostReason : act (whole y) ∈ original ∧ act (whole y) ∉ cut := by
  rw [raw,reduced]
  decide

theorem allMatches (t : E) (h : t ∈ original) :
    (∀ a b, route189 (fix189 a b) = .mayConsiderBenefit ↔ view t (a,b) = true) ↔
      t = act (lack x) ∨ t = act (whole y) := by
  rw [raw] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have bad : ¬ (∀ a b, route189 (fix189 a b) = .mayConsiderBenefit ↔ wide a b = true) := by
    intro eq
    have contra := (eq false false).mpr rfl
    rw [(separate189 false).1] at contra
    cases contra
  rcases h with rfl|rfl|rfl|rfl
  · exact iff_of_false bad (by decide)
  · exact iff_of_true model189 (Or.inl rfl)
  · exact iff_of_false bad (by decide)
  · exact iff_of_true model189 (Or.inr rfl)

theorem masked (t : E) (h : t ∈ original) (a : Bool) :
    route189 (fix189 a true) = .mayConsiderBenefit ↔ view t (a,true) = true := by
  rw [model189]
  rw [raw] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> cases a <;> decide
end Real35

#print axioms Real35.raw
#print axioms Real35.reduced
#print axioms Real35.profiles
#print axioms Real35.lostReason
#print axioms Real35.allMatches
#print axioms Real35.masked
