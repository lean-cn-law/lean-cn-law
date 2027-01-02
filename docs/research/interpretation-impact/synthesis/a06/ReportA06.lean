import TraceA06

namespace A06
open S7.Finite

/-- All subsets in a stable order. Each name is charged at most once in the
    event model, even if a caller repeats a name. -/
def choices : Row → Bank
  | [] => [[]]
  | i :: is => let tail := choices is; tail ++ tail.map (i :: ·)

/-- Every membership pattern occurs; no exhaustiveness by cardinality alone. -/
theorem represented (u : Row) (s : String → Prop) :
    ∃ p ∈ choices u, ∀ i, i ∈ p ↔ i ∈ u ∧ s i := by
  induction u with
  | nil => exact ⟨[],by simp [choices],by simp⟩
  | cons i is ih =>
    obtain ⟨p,m,c⟩ := ih
    by_cases h : s i
    · refine ⟨i::p, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,m,rfl⟩)), ?_⟩
      intro j
      simp only [List.mem_cons,c]
      grind
    · refine ⟨p,List.mem_append.mpr (.inl m),?_⟩
      intro j
      simp only [List.mem_cons,c]
      grind

/-- A candidate's known names may justify a narrower plan, without
    authenticating removal of a name from everyone's inventory. -/
theorem perCandidate (p : Row) (old : check oldBank p = true)
    (none : "n" ∉ p) : check newBank p = true := by
  obtain ⟨o,h⟩ := (oldTrue p).mp old
  exact (newTrue p).mpr ⟨o,h.resolve_left none⟩

def menuNames : Row := ["mention","n","original","p","transcript"]
def before : Bank := (choices menuNames).filter (check oldBank)
def eligible (u : Row) : Bank := before.filter (fun p => within p u)
def winners (e : Event) : Bank :=
  (choices menuNames).filter fun p =>
    within p (ids e) && check (challenges e) p && fee e p == 3

theorem inventoryTable :
    within wide menuNames = true ∧ within menuNames wide = true ∧
    (choices menuNames).length = 32 ∧ (choices menuNames).Nodup := by decide

theorem counts :
    before.length = 12 ∧ (eligible wide).length = 12 ∧ (eligible tight).length = 4 ∧
    ((eligible wide).filter (check newBank)).length = 8 ∧
    ((eligible tight).filter (check newBank)).length = 4 := by decide

theorem priceFloorOld :
    ∀ p ∈ choices menuNames, check oldBank p = true → 3 ≤ fee a05 p := by decide

theorem priceFloorNew :
    ∀ p ∈ choices menuNames, within p tight = true → check newBank p = true →
      3 ≤ fee a06 p := by decide

theorem ties :
    winners a05 = priorWinners ∧ winners a06 = priorWinners := by decide

/-- Unlike arbitrary candidates, the two old winners need no extra probe,
    even before any exclusion evidence is brought in. -/
theorem noExtraForWinners (p : Row) (h : p ∈ priorWinners) :
    check [] p = check newBank p := by rw [(fixedWinners p h).2.1]; rfl

def gateKey := "S7.1/common/A/formed/A05-A06/exit-n"
def missing : Ledger := ⟨gateKey,0,false⟩
def granted : Ledger := ⟨gateKey,1,true⟩
def revoked : Ledger := ⟨gateKey,2,false⟩
def token : Token := ⟨gateKey,1,true⟩
def history : List (Ledger × Option Token) :=
  [(missing,none), (granted,some token), (revoked,none), (revoked,some token)]

theorem cycle :
    (history.map fun x => (probes x.1 x.2).length) = [1,0,1,1] ∧
    (history.map fun x => (eligible (permitted x.1 x.2)).length) = [12,4,12,12] ∧
    live granted (some ⟨"wrong",1,true⟩) = false ∧
    live granted (some ⟨gateKey,1,false⟩) = false ∧
    live granted (some ⟨gateKey,0,true⟩) = false := by decide

def subject (p : Row) (h : Ledger) (t : Option Token) : Bool :=
  check oldBank p && within p (permitted h t)
def resultFrom (tagged : List Challenge) (p : Row) : Row :=
  if (pending Challenge.choices p tagged).isEmpty then ["0"] else ["0","1"]

theorem fullTrace (p : Row) :
    resultFrom target p = answers a06 p := by
  have asList : target.map Challenge.choices = newBank := by decide
  have probe : ∀ l : List Challenge,
      (pending Challenge.choices p l).isEmpty = check (l.map Challenge.choices) p := by
    intro l
    induction l with
    | nil => rfl
    | cons h t ih =>
      unfold pending at ih ⊢
      unfold check at ih ⊢
      cases v : marked p h.choices <;> simp [v,ih]
  rw [resultFrom,probe,asList,exactImage]

/-- Joint witnesses and certified image are preserved; the catalog decision
    is distinct. Signing authority is not inferred by this theorem. -/
theorem integration (h : Ledger) (t : Option Token) (p : Row)
    (ok : subject p h t = true) :
    pending Challenge.choices p (probes h t) = pending Challenge.choices p target ∧
    resultFrom (probes h t) p = answers a06 p ∧
    (∀ z : Bank, Joint637.Scope.rowsIn (bank z) (bank newBank) →
       Joint637.Scope.good (bank oldBank) (bank newBank) (bank z) (holds (permitted h t)) →
       (probes h t).length ≤ z.length) := by
  rw [subject,Bool.and_eq_true] at ok
  have eq := exactDiagnostics h t p ok.1 ok.2
  exact ⟨eq,by rw [← fullTrace];unfold resultFrom;rw [eq],minimumCount h t⟩

end A06
