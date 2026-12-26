import ReviewScope

/- Document continuity, deliberately separate from a procurement award.
   A case key is a scoped internal ID. Digits here are labels, not statutory
   interpretation, proof of jurisdiction, or an authenticity oracle. -/
namespace S3Decision

structure Key where
  project : Nat
  roundId : Nat
  lot : Nat
  complaint : Nat
  deriving DecidableEq, Repr

inductive Act where
  | dismiss | invalidateRestart | invalidateSelect | rescindRestart | rescindSelect
  deriving DecidableEq, Repr
structure File where
  key : Key
  uid : Nat
  action : Act
  reportedReasons : Option (List Nat)
  deriving DecidableEq, Repr

inductive State where
  | live (doc : File)
  | waiting (old : File) (byId : Nat)
  deriving DecidableEq, Repr

def current : State → Option File
  | .live d => some d
  | .waiting .. => none

def revoke (s : State) (key : Key) (fromId byId : Nat) : Option State :=
  match s with
  | .live d =>
    if d.key = key ∧ d.uid = fromId ∧ byId ≠ fromId then
      some (.waiting d byId)
    else none
  | .waiting .. => none

def renew (s : State) (fromId byId : Nat) (d : File) : Option State :=
  match s with
  | .live _ => none
  | .waiting old rev =>
    if old.key = d.key ∧ old.uid = fromId ∧ rev = byId ∧ d.uid ≠ fromId ∧ d.uid ≠ byId
    then some (.live d) else none

theorem suspended (s : State) (k : Key) (o r : Nat) (t : State)
    (ok : revoke s k o r = some t) : current t = none := by
  cases s with
  | live d =>
    simp only [revoke] at ok
    split at ok
    · cases ok
      rfl
    · contradiction
  | waiting _ _ => simp [revoke] at ok

theorem renewal (a b : File) (r : Nat) :
    (∃ t, revoke (.live a) a.key a.uid r = some t ∧
      renew t a.uid r b = some (.live b)) ↔
      r ≠ a.uid ∧ a.key = b.key ∧ b.uid ≠ a.uid ∧ b.uid ≠ r := by
  by_cases h : r = a.uid
  · simp [revoke,h]
  · simp [revoke,renew,h]

-- Reported action, its legal basis and its authority are not one bit.
-- The old review's own policy has already barred it at revocation.
theorem retired (old : File) (r : Nat) (fresh : File) (t : State)
    (withdraw : revoke (.live old) old.key old.uid r = some t)
    (before after : List (S3Scope.Checkpoint Unit Act)) :
    ¬ S3Scope.pathSafe (fun _ => old.action)
      (before ++ ⟨fun _ => fresh.action,fun _ => current t = some old⟩ :: after) () := by
  apply S3Scope.revoked
  change ¬current t = some old
  rw [suspended _ _ _ _ _ withdraw]
  simp

-- A target-specific comparison of a partial descriptive projection.
-- Unknown/unknown and known/unknown both require review if asked.
def witnessed {A : Type} (x y : Option A) := ∃ a, x = some a ∧ y = some a

theorem unknown {A : Type} (x : Option A) : ¬ witnessed none x ∧ ¬ witnessed x none := by
  simp [witnessed]

inductive Edition where
  | old28 | new64
  deriving DecidableEq
-- The single repeat-on-same-basis prohibition, not lawfulness as a whole.
-- ordered = competent reconsideration authority required a new decision.
def sameBasisBar (ed : Edition) (ordered procedural sameFactsReasons sameOrSimilar : Bool) :=
  ordered && sameFactsReasons && sameOrSimilar && !(decide (ed = .new64) && procedural)

theorem edition_edge (o p f a : Bool) :
    sameBasisBar .old28 o p f a ≠ sameBasisBar .new64 o p f a ↔
    o = true ∧ p = true ∧ f = true ∧ a = true := by
  cases o <;> cases p <;> cases f <;> cases a <;> decide

-- HN: stable project and action, new supporting findings, new document.
-- Local tokens 1/2 = two stated bases, 3/4 = two additional stated bases.
def hn : Key := ⟨66,1,1,1⟩
def oldHN : File := ⟨hn,1532,.invalidateRestart,some [1,2]⟩
def newHN : File := ⟨hn,4216,.invalidateRestart,some [1,2,3,4]⟩
theorem hnReplay :
    revoke (.live oldHN) hn 1532 1 = some (.waiting oldHN 1) ∧
    renew (.waiting oldHN 1) 1532 1 newHN = some (.live newHN) ∧
    oldHN.action = newHN.action ∧ oldHN.reportedReasons ≠ newHN.reportedReasons ∧
    oldHN.uid ≠ newHN.uid ∧ sameBasisBar .old28 true false false true = false := by
  decide

-- FJ: same project, a second procurement round and a different complaint.
def fj : Key := ⟨9,1,1,2024012⟩
-- 0 marks a lot not supplied here. No factual lot number is assigned.
def fjOther : Key := ⟨9,2,0,2024011⟩
def oldFJ : File := ⟨fj,18,.dismiss,none⟩
def newFJ : File := ⟨fj,24,.invalidateSelect,none⟩
def otherFJ : File := ⟨fjOther,19,.dismiss,none⟩

theorem fjReplay :
    fj.project = fjOther.project ∧
    revoke (.live oldFJ) fj 18 23 = some (.waiting oldFJ 23) ∧
    renew (.waiting oldFJ 23) 18 23 newFJ = some (.live newFJ) ∧
    oldFJ.action ≠ newFJ.action ∧
    revoke (.live otherFJ) fj 18 23 = none ∧
    renew (.waiting oldFJ 23) 18 23 otherFJ = none ∧
    renew (.waiting oldFJ 23) 18 23 oldFJ = none ∧
    renew (.live oldFJ) 18 23 newFJ = none := by
  decide

-- JY: the two masked IDs are local tokens. We do not invent a new decision.
def jy : File := ⟨⟨35,2,0,35⟩,1,.dismiss,none⟩
theorem jyReplay :
    revoke (.live jy) jy.key 1 2 = some (.waiting jy 2) ∧
      current (.waiting jy 2) = none := by decide

end S3Decision
