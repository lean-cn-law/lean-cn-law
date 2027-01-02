import Carry59
namespace Plan59
open Surface59 Grammar59 Chart59 Cache59 Refine59 Local58 Domain59 Release59
variable {F I W Y : Type}
def inventory (p : Plan F) := (cached p.lang p.text).map p.bindKey
theorem inventoryExact (p : Plan F) : inventory p = covered p := by
  simp only [inventory,same,covered]

variable (p : Plan F) [DecidableEq F] (catalog : List F)
def batch (xs : List F) (rs : List Form) : Problem (Env F) F Bool (List Bool) :=
  let keys := (xs ++ p.extra ++ catalog).eraseDups
  let facts := (Decide58.tables keys).filter p.feasible
  ⟨catalog,facts.flatMap (fun x => facts.map fun y => (x,y)),fun f e => e f,
    fun u => rs.map (value p u)⟩

def compute : Result F :=
  let rs := readings p
  let d := batch p catalog (inventory p) rs
  if rs.isEmpty then .noReading
  else if d.trials.isEmpty then .noFact
  else
    let r := solve d
    match r.witness with
    | none => .ready r.chosen
    | some (u,v) => .missing u v

theorem batchMatches : batch p catalog (inventory p) (readings p) = problem p catalog := by
  rw [inventoryExact]
  rfl

theorem computeExact : compute p catalog = classify p catalog := by
  have nz : (problem p catalog).trials.isEmpty = (domain p catalog).isEmpty := by
    change (tests p catalog).isEmpty = _
    unfold tests
    cases domain p catalog <;> simp
  unfold compute classify
  simp only [batchMatches,nz]
  cases (solve (problem p catalog)).witness <;> rfl

-- Any upper reading may have multiple outputs. Fix a single interpretation for an entire input family.
theorem generated (fit : Consistent p) :
    (∃ xs, compute p (inventory p) = .ready xs) ↔ Alive p := by
  simp only [computeExact,inventoryExact,selfGenerated p fit]

theorem forWorlds (fit : Consistent p) (live : Alive p)
    (encode : I → W → Env F) (law : I → W → Y) (real : Represents p encode law) :
    ∃ xs, compute p (inventory p) = .ready xs ∧ xs ⊆ inventory p ∧ xs.Nodup ∧
      ∀ i x y, SameOn xs (encode i x) (encode i y) → law i x = law i y := by
  obtain ⟨xs,ok⟩ := (generated p fit).mpr live
  have e := (computeExact p (inventory p)).symm.trans ok
  have s := Release59.sound p _ fit e
  exact ⟨xs,ok,s.2.1,s.2.2.1,release p _ fit e encode law real⟩

-- A decoder for the vector can be built from individual reading-level licenses.
omit [DecidableEq F] in
theorem buildsDecoder (encode : I → W → Env F) (law : I → W → Y)
    (fits : ∀ i w, p.feasible (encode i w) = true)
    (licensed : ∀ i, ∃ f, OkRead p f ∧ ∃ project : Bool → Y,
      ∀ w, law i w = project (value p (encode i w) f)) :
    Represents p encode law := by
  intro i
  obtain ⟨f,m,project,h⟩ := licensed i
  obtain ⟨a,b,eq⟩ := List.append_of_mem ((readIff p f).mpr m)
  refine ⟨fits i,fun bs => project (bs[a.length]?.getD false),?_⟩
  intro w
  simp [report,eq,h]
end Plan59
#print axioms Plan59.inventoryExact
#print axioms Plan59.batchMatches
#print axioms Plan59.computeExact
#print axioms Plan59.generated
#print axioms Plan59.forWorlds
#print axioms Plan59.buildsDecoder
