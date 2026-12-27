import Registered
import AgeCert

namespace ImpactDispatch
open AgeCert ImpactAge
inductive Address where | compensation | prevention

structure Item where
  row : State
  address : Address
  gate : Bool

def localAnswer (u : State → Bool) (i : Item) : Bool :=
  match i.address with
  | .compensation => via19 i.gate (u i.row)
  | .prevention => via38 i.row.1 i.gate (u i.row)

def old := localAnswer fun w => before w.1 w.2
def fresh := localAnswer fun w => after w.1 w.2

-- No call to the two evaluations in this detector.
def signal (w : State) : Bool :=
  slot w .conduct && slot w .years && slot w .harm &&
  slot w .egregious && slot w .approval
def mark (i : Item) : Bool := i.gate && signal i.row

theorem signal_iff (w : State) : signal w = true ↔ GateCert.Win slot w := by
  simp only [signal,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨c,y⟩,h⟩,e⟩,a⟩ i
    cases i with
    | years => exact y
    | conduct => exact c
    | harm => exact h
    | egregious => exact e
    | approval => exact a
  · intro win
    exact ⟨⟨⟨⟨win .conduct,win .years⟩,win .harm⟩,win .egregious⟩,win .approval⟩

theorem correct (i : Item) : mark i = true ↔ old i ≠ fresh i := by
  rw [mark,Bool.and_eq_true,signal_iff,← bitMeaning,band]
  rcases i with ⟨w,q,g⟩
  cases q with
  | compensation => exact (mask19 w.1 w.2 g).symm
  | prevention => exact (mask38 w.1 w.2 g).symm

variable (trusted permit : Item → Prop)
def plan : Registered.Plan Item := ⟨old,mark,trusted,permit⟩
def openItem (i : Item) := ¬ permit i ∨ ¬ trusted i ∨ mark i = true

theorem aligned :
    Signed.Fits (Registered.Known (plan trusted permit))
      (Registered.record (plan trusted permit) fresh) :=
  (Registered.actual _ _).mpr (fun i _ => correct i)

-- Both a lower bound against all completions of the registered graph,
-- and extensional equality to full replay for the aligned legal slice.
theorem endToEnd :
    (∀ s, Safe46.Correct (Routing.Ticket (Registered.job (plan trusted permit)))
          (Signed.Fits (Registered.Known (plan trusted permit))) s ↔
          ∀ i, openItem trusted permit i → s i) ∧
    Safe46.replay (Routing.Ticket (Registered.job (plan trusted permit)))
      (openItem trusted permit) (Registered.record (plan trusted permit) fresh) = fresh :=
  ⟨Registered.minimal _, Registered.output _ _ (aligned trusted permit) _ (fun _ h => h)⟩

theorem noOpinionRelease (i : Item) (p : ¬ permit i) : openItem trusted permit i := .inl p

-- Holding the age value constant cannot justify reuse after an unseen
-- change of another condition, even in this exact same implementation.
theorem hiddenGate (w : State) (a : before w.1 w.2 = true) (b : after w.1 w.2 = true) :
    mark ⟨w,.compensation,true⟩ = false ∧
    old ⟨w,.compensation,true⟩ ≠ fresh ⟨w,.compensation,false⟩ := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro m
    apply (correct _).mp m
    simp [old,fresh,localAnswer,a,b]
  · simp [old,fresh,localAnswer,via19,a]

end ImpactDispatch
