import CasePort
import Selector

/- Independently formalize the engineering counterexample, including
   arbitrary nonnegative fees. State names list the available suppliers.
   In S3 bit order these are 6,14,3,7. Rank is not a hidden observation. -/
namespace S4Four
open RuleGauge.Contest S4Menu S4Tree S4Switch Pool52
inductive Row where
  | bc | bcd | ab | abc
  deriving DecidableEq, Repr
inductive Doc where
  | one | three | four
  deriving DecidableEq, Repr
def xs : List Row := [.bc,.bcd,.ab,.abc]
def allDocs : List Doc := [.one,.three,.four]
def mask : Row → Nat
  | .bc => 6
  | .bcd => 14
  | .ab => 3
  | .abc => 7
def idOf : Doc → Nat
  | .one => 1
  | .three => 3
  | .four => 4
def valid (w : Row) (i : Nat) := (mask w).testBit (i-1)
def read (w : Row) (q : Doc) := valid w (idOf q)
def port : S3Port.Input :=
  ⟨{findings := some true},.result,.named,.possible,⟨[1,2,3,4],3,1,[2],[]⟩,false⟩
def out (w : Row) := S3Raw.recalc port (valid w)
def selected (b : Bool) : Doc := if b then .three else .four
abbrev serves (b : Bool) (q : Doc) := q = selected b

theorem raw (w : Row) :
    valid w 2 = true ∧ out w = S3Port.run port (valid w) ∧
    out w = .upheld (if read w (selected (read w .one))
                     then .invalidateReplace else .invalidateRestart) := by
  refine ⟨?_,congrFun (S3Raw.full_equals_local port) _,?_⟩ <;> cases w <;> decide

-- Two changes must be necessary at ONE feasible row for each branch.
theorem left :
    foil read out xs .bc (fun q => q = .one) ∧
    foil read out xs .bc (serves false) := by
  refine ⟨⟨.abc,by decide,by decide,?_⟩,⟨.bcd,by decide,by decide,?_⟩⟩ <;>
    intro q <;> cases q <;> decide

theorem right :
    foil read out xs .abc (fun q => q = .one) ∧
    foil read out xs .abc (serves true) := by
  refine ⟨⟨.bc,by decide,by decide,?_⟩,⟨.ab,by decide,by decide,?_⟩⟩ <;>
    intro q <;> cases q <;> decide

theorem shape : Conditions read out xs .one serves := by
  refine ⟨⟨.bc,by decide⟩,?_,?_,?_⟩
  · intro b q eq
    rw [show q = selected b from eq]
    cases b <;> decide
  · intro x _ z _ same q eq agree
    have d : q = selected (read x .one) := eq
    rw [d] at agree
    rw [(raw x).2.2,(raw z).2.2,← same,agree]
  · intro w _
    cases e : read w .one
    · exact ⟨.bc,by decide,rfl,left⟩
    · exact ⟨.abc,by decide,rfl,right⟩

theorem exactFixed (s : List Doc) :
    batch read out xs s ↔ Doc.one ∈ s ∧ Doc.three ∈ s ∧ Doc.four ∈ s := by
  rw [fixed read out xs .one serves shape]
  constructor
  · rintro ⟨u,h⟩
    obtain ⟨a,i,e⟩ := h .abc (by decide)
    obtain ⟨b,j,f⟩ := h .bc (by decide)
    have a3 : a = Doc.three := e
    have b4 : b = Doc.four := f
    exact ⟨u,a3 ▸ i,b4 ▸ j⟩
  · rintro ⟨u,v,w⟩
    refine ⟨u,fun x _ => ?_⟩
    cases read x .one
    · exact ⟨.four,w,rfl⟩
    · exact ⟨.three,v,rfl⟩

theorem fixedPrice (c : Doc → Nat) :
    costed read out c allDocs xs (fun _ => true) allDocs := by
  refine ⟨List.Subset.refl _,(exactFixed _).mpr (by decide),?_⟩
  intro t _ h
  obtain ⟨p,q,u⟩ := (exactFixed t).mp h
  let f := fun i : Doc => decide (i ≠ .one)
  have pay1 := pay c Doc.one t p
  have pay34 := twoPrice Doc.three c (t.filter f) .four
    (List.mem_filter.mpr ⟨q,by decide⟩) (List.mem_filter.mpr ⟨u,by decide⟩) (by decide)
  exact Nat.le_trans (Nat.add_le_add_left (by simpa [total] using pay34 :
    total c [.three,.four] ≤ total c (t.filter f)) _) pay1

theorem adaptivePrice (c : Doc → Nat) (n : Nat) :
    wins read out c allDocs xs n ↔ c .one + max (c .three) (c .four) ≤ n := by
  rw [adaptive read out xs .one serves shape]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨a,_,e,v⟩ := h .abc (by decide)
    obtain ⟨b,_,f,w⟩ := h .bc (by decide)
    rw [show a = Doc.three from e] at v
    rw [show b = Doc.four from f] at w
    omega
  · intro h
    refine ⟨by decide,fun x _ => ?_⟩
    cases read x .one
    · exact ⟨.four,by decide,rfl,by omega⟩
    · exact ⟨.three,by decide,rfl,by omega⟩

theorem savings (c : Doc → Nat) :
    total c allDocs = c .one + max (c .three) (c .four) + min (c .three) (c .four) := by
  simp only [total,allDocs]
  omega

-- Same roster, same Q2 = true, no constraint on the three other statuses.
-- Reuse the old arbitrary-tree lower bound, now on the raw interface.
theorem independent :
    S3Port.advance port (valid .bc) [2] = [1,3,4] ∧
    S3Tree.solves (fun u => S3Ask.agree (valid .bc) u [2]) (S3Raw.recalc port) 3 ∧
    ∀ n, S3Tree.solves (fun u => S3Ask.agree (valid .bc) u [2]) (S3Raw.recalc port) n →
      3 ≤ n := by
  have p : S3Port.advance port (valid .bc) [2] = [1,3,4] := by decide
  have b := (S3Raw.both port (valid .bc) [2] (by decide)).2
  rw [p] at b
  exact ⟨p,b⟩

end S4Four
