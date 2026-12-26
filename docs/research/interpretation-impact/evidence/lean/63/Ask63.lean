import Boundary63

/-!
Cost of separating the readings at fixed facts.  These are *external*
questions about a selected reading, never probes of the consumer.  Computing
the complete menu's answer SET requires no choice between the readings.
-/
namespace Ask63
open Cards63 Merits63 Boundary63
inductive Query where
  | modifier | procedure | channel
  deriving DecidableEq, Repr
def get : Query → Scheme → Bool
  | .modifier,r => r.narrow
  | .procedure,r => decide (r.way ≠ .substance)
  | .channel,r => decide (r.way = .channel)
def first (x : Facts) : Bool := !kind x false && kind x true
def second (x : Facts) (l : Bool) : Bool :=
  kind x true && x .active && !consent x (last l)
def test (x : Facts) := if proc x then Query.channel else Query.procedure
def ask (x : Facts) (l : Bool) :=
  (if first x then [Query.modifier] else []) ++ (if second x l then [test x] else [])
def code (x l) (r : Scheme) := (ask x l).map fun q => get q r

theorem localisation (x : Facts) :
    first x = true ↔ common x = false ∧ x .defect = true ∧ x .shownDefect = false := by
  simp [first,kind]
  grind

theorem split (x : Facts) (l) :
    second x l = true ↔ kind x true = true ∧ x .active = true ∧
      (proc x = false ∨ (l = true ∧ x .through = false)) := by
  cases l <;> simp [second,last,consent] <;> grind

theorem bits {x l} (r t) :
    code x l r = code x l t ↔
      (first x = true → r.narrow = t.narrow) ∧
      (second x l = true → get (test x) r = get (test x) t) := by
  cases a : first x <;> cases b : second x l <;> simp [code,ask,get,a,b]

theorem same_scope (x : Facts) (r t : Scheme)
    (e : first x = true → r.narrow = t.narrow) :
    kind x r.narrow = kind x t.narrow := by
  have p := lo x true
  unfold first at e
  cases u : r.narrow <;> cases v : t.narrow <;> grind

theorem select (x : Facts) (a : allowed x) (v) :
    consent x v = (x .active && !(get (test x) ⟨false,v⟩ &&
      (!proc x || !x .through))) := by
  unfold allowed at a
  cases v <;> cases q : proc x <;> simp [test,consent,get,q] <;> grind

theorem sufficient {x} (a : allowed x) {l r t} (mr : Menu l r) (mt : Menu l t)
    (h : code x l r = code x l t) : joint x r = joint x t := by
  obtain ⟨u,v⟩ := (bits r t).mp h
  have p := same_scope x r t u
  simp only [joint,output,p]
  by_cases k : kind x t.narrow = true
  · have j := hi _ _ k
    by_cases w : second x l = true
    · have eq : get (test x) ⟨false,r.way⟩ = get (test x) ⟨false,t.way⟩ := by
        have z := v w
        cases c : proc x <;> simp [test,c,get] at z ⊢ <;> exact z
      rw [select x a r.way,select x a t.way,eq]
    · have e (z) (m : Menu l z) : consent x z.way = x .active := by
        apply Bool.eq_iff_iff.mpr
        exact ⟨max_consent x a _,fun b => min_consent x a l m (by
          simp [second,j,b] at w
          exact w)⟩
      rw [e r mr,e t mt]
  · simp [k]

theorem length (x l) :
    (ask x l).length = (if first x then 1 else 0) + (if second x l then 1 else 0) := by
  cases u : first x <;> cases t : second x l <;> simp [ask,u,t]

theorem none_iff {x} (a : allowed x) (l) :
    (ask x l).length = 0 ↔ One x (Menu l) := by
  rw [length,stable a]
  have e := lo x true
  unfold first second
  cases p : kind x false <;> cases q : kind x true <;> simp_all <;> grind

def BitWorks (x l) (q : Scheme → Bool) :=
  ∀ r, Menu l r → ∀ t, Menu l t → q r = q t → joint x r = joint x t

theorem three {x} (a : allowed x) {l} (n : (ask x l).length = 2) :
    May x (Menu l) (false,false) ∧ May x (Menu l) (true,false) ∧
    May x (Menu l) (true,true) := by
  rw [off,clean a,blocked a]
  rw [length] at n
  unfold first second at n
  split at n <;> split at n <;> simp_all <;> grind

theorem collision (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem two_needed {x} (a : allowed x) {l} (n : (ask x l).length = 2) :
    ¬ ∃ q, BitWorks x l q := by
  obtain ⟨⟨r,m,f⟩,⟨s,h,g⟩,t,k,b⟩ := three a n
  rintro ⟨q,e⟩
  rcases collision (q r) (q s) (q t) with u|u|u
  · have z := e r m s h u
    rw [f,g] at z
    contradiction
  · have z := e r m t k u
    rw [f,b] at z
    contradiction
  · have z := e s h t k u
    rw [g,b] at z
    contradiction

theorem one_iff {x} (a : allowed x) (l) :
    (∃ q, BitWorks x l q) ↔ (ask x l).length ≤ 1 := by
  constructor
  · intro h
    have le : (ask x l).length ≤ 2 := by rw [length]; split <;> split <;> omega
    exact Nat.le_of_not_gt (fun e => two_needed a (l:=l) (by omega) h)
  · intro h
    cases z : ask x l with
    | nil =>
      exact ⟨fun _ => false, fun r m t n _ => (none_iff a l).mp (by simp [z]) r m t n⟩
    | cons q qs =>
      have : qs = [] := by simpa [z] using h
      subst qs
      exact ⟨get q,fun r m t n k => sufficient a m n (by simp [code,z,k])⟩
end Ask63
