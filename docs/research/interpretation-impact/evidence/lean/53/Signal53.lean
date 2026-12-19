import Ledger51
import Joint51
import Bridge52
namespace Signal53
open Anchor50 Syntax50 Text31 Books51 Lex31 Source48 Verify51 Grid49 Compact30 Limit49
open CnLaw.Examples.GuidingCases
def h : Head := ⟨"G90 · restricted encounter",.duty,.stop⟩
def dict : List (Tok Unit) := [⟨'非',[],.neg⟩,⟨'示',['意'],.name ()⟩]
def text := "非示意".toList
def cue : Cue Unit := .negative (.fact ())
def rule : Rule Unit Unit := ⟨h,text,Text16.Phrase.atom,fun _ => true,[dict]⟩
def source (p : Reading Unit) := p = (dict,cue)
def spec (x : Encounter) : Claim Unit := ⟨h,source,fun _ => x.signal = true⟩
def law (x : Encounter) (c : Claim Unit) := c = spec x
def book (x : Encounter) : Book Unit Unit := ⟨[rule],fun _ => x.signal⟩
def all (_ : Encounter) := True
def v (_ : Encounter) := ()
def R (x : Encounter) (t : Unit → Bool) := ∀ i, t i = x.signal
def live (_ : Unit) := True
def off (_ : Unit) := False

theorem independentParse (x : Encounter) :
    Ground rule source (fun _ => x.signal = true) (book x).facts := by
  constructor
  · intro p e
    change p = (dict,cue) at e
    subst p
    exact ⟨rfl,rfl,rfl⟩
  · intro p e
    change p = (dict,cue) at e
    subst p
    exact ⟨dict,List.mem_cons_self,fun _ => id⟩
  · rintro d m ⟨w,c⟩ ⟨s,e,_⟩ t
    have d0 : d = dict := List.mem_singleton.mp m
    subst d
    have ww : w ∈ paths dict text := (allParses _ _ _).mpr ⟨s,t⟩
    have ww' : paths dict text = [dict] := by decide
    rw [ww'] at ww
    have one := List.mem_singleton.mp ww
    subst w
    have tree := (forest (dict.map Token.sense) c).mpr e
    have unique : parse (dict.map Token.sense).length (dict.map Token.sense) = [cue] := rfl
    rw [unique] at tree
    have z := List.mem_singleton.mp tree
    subst c
    rfl
  · exact fun _ => Iff.rfl

theorem fit : ∀ x, all x → Fit (law x) (book x) := by
  intro x _
  constructor
  · rintro c e
    change c = spec x at e
    subst c
    exact ⟨rule,List.mem_cons_self,rfl,independentParse x⟩
  · intro r hr
    have e : r = rule := List.mem_singleton.mp hr
    subst r
    exact ⟨spec x,rfl,rfl,independentParse x⟩

theorem registered : ∀ x, all x → namesAll [h] (book x) := by
  intro x _ r m
  have e : r = rule := List.mem_singleton.mp m
  subst r
  exact List.mem_cons_self

theorem calibrated (x : Encounter) :
    (answer law x h ↔ stopDuty x = true) ∧ (h ∈ outputs (book x) ↔ stopDuty x = true) := by
  have eq : h ∈ outputs (book x) ↔ answer law x h :=
    Iff.of_eq (congrFun (bookExact _ _ (fit x trivial)) h)
  have old := Cases42.signalExact (fun _ => x.signal) x.motion
  have band : answer law x h ↔ ¬x.signal = true := by
    constructor
    · rintro ⟨c,e,_,p,u,g⟩
      change c = spec x at e
      subst c
      change p = (dict,cue) at u
      subst p
      exact g
    · intro v
      exact ⟨spec x,rfl,rfl,(dict,cue),rfl,v⟩
  have bot : answer law x h ↔ stopDuty x = true := by
    rw [band,← show Source42.eval (fun _ => x.signal) Cases42.stopRule = stopDuty x from old]
    change (¬x.signal = true) ↔ (!x.signal) = true
    cases x.signal <;> decide
  exact ⟨bot,eq.trans bot⟩

def motion (u : Stream) := if u 1 then Motion.waiting else
    if u 2 then Motion.haltedByCar else Motion.walking
def z (u : Stream) : Encounter × (Unit → Bool) := (⟨motion u,u 0⟩,fun _ => u 0)
def encode (x : Encounter) : Stream
  | 0 => x.signal
  | 1 => decide (x.motion = .waiting)
  | 2 => decide (x.motion = .haltedByCar)
  | _ => false
def p (_ : Nat) (_ : Stream) := true
def obs (_ : Nat) (u : Stream) := u 0
def hidden (_ : Nat) (_ : Stream) := false
def radius (_ : Nat) := 1

theorem onto : ∀ w, valid all R w → ∃ u, actual (domain p) u ∧ z u = w := by
  rintro ⟨⟨m,s⟩,t⟩ ⟨_,r⟩
  have e : t = (fun _ => s) := funext r
  subst t
  refine ⟨encode ⟨m,s⟩,fun _ => rfl,?_⟩
  cases m <;> rfl

theorem logged : Coding all v R live p z obs := by
  refine ⟨fun _ _ => ⟨trivial,fun _ => rfl⟩,onto,?_⟩
  intro x y _ _
  constructor
  · intro t
    exact (Separate47.sameKey _ _ _ _ _).mpr ⟨rfl,fun _ _ => t 0⟩
  · intro e _
    exact ((Separate47.sameKey _ _ _ _ _).mp e).2 () trivial

theorem missing : Coding all v R off p z hidden := by
  refine ⟨fun _ _ => ⟨trivial,fun _ => rfl⟩,onto,?_⟩
  intro x y _ _
  exact ⟨fun _ => (Separate47.sameKey _ _ _ _ _).mpr ⟨rfl,fun _ h => False.elim h⟩,
    fun _ _ => rfl⟩

theorem singleBit (u : Stream) : vector book z [h] u = [!(u 0)] := by
  have eq := (calibrated (z u).1).2
  have g : stopDuty (z u).1 = !(u 0) := by
    change stopDuty ⟨motion u,u 0⟩ = _
    cases motion u <;> rfl
  rw [g] at eq
  unfold vector bits
  rw [List.map_cons,List.map_nil]
  congr 1
  cases e : u 0
  · exact decide_eq_true (eq.mpr (by rw [e]; rfl))
  · exact decide_eq_false (fun a => by have k := eq.mp a; rw [e] at k; cases k)

theorem widths : ∀ n, width p (vector book z [h]) obs n (radius n) ∧
    width p (vector book z [h]) hidden n (radius n) := by
  intro n
  have g (x y : Stream) (e : matchTo (radius n) x y) :
      vector book z [h] x = vector book z [h] y := by
    rw [singleBit,singleBit,e 0 (Nat.zero_lt_succ 0)]
  exact ⟨fun x y e => ⟨rfl,g x y e,fun _ _ => e _ (Nat.zero_lt_succ 0)⟩,
    fun x y e => ⟨rfl,g x y e,fun _ _ => rfl⟩⟩
end Signal53

#print axioms Signal53.independentParse
#print axioms Signal53.fit
#print axioms Signal53.registered
#print axioms Signal53.calibrated
#print axioms Signal53.onto
#print axioms Signal53.logged
#print axioms Signal53.missing
#print axioms Signal53.singleBit
#print axioms Signal53.widths
