import Pilot53
import Engine53
namespace Acceptance53
open CnLaw.Examples.GuidingCases Signal53 Pilot53 Engine53
open Source48 Books51 Verify51 Receipt51 Ledger51 Admission53 Rank53 Spine53 Restart53
abbrev Z := Encounter × (Unit → Bool)
def idSignal (x : Z) := x.1.signal
def take (a : Bool) : Z := (⟨.waiting,a⟩,material a)
def queryH : Query [h] := ⟨h,List.mem_cons_self⟩

theorem allSix : ∀ z, z ∈ six ↔ valid Signal53.all R z := by
  rintro ⟨⟨m,s⟩,r⟩
  constructor
  · intro mx
    obtain ⟨m',_,j⟩ := List.mem_flatMap.mp mx
    obtain ⟨s',_,e⟩ := List.mem_map.mp j
    cases e
    exact ⟨trivial,fun _ => rfl⟩
  · rintro ⟨_,e⟩
    have same : r = material s := funext e
    rw [same]
    exact List.mem_flatMap.mpr ⟨m,by cases m <;> simp,
      List.mem_map.mpr ⟨s,by cases s <;> simp,rfl⟩⟩

theorem packets : corresponds v live six idSignal := by
  intro x mx y my
  have a := ((allSix _).mp mx).2
  have b := ((allSix _).mp my).2
  constructor
  · intro e
    exact (Separate47.sameKey _ _ _ _ _).mpr ⟨rfl,fun i _ =>
      (a i).trans (e.trans (b i).symm)⟩
  · intro k
    exact (a ()).symm.trans ((((Separate47.sameKey _ _ _ _ _).mp k).2 () trivial).trans (b ()))

theorem witness (a : Bool) : present v live six () (material a) :=
  ⟨take a,(allSix _).mpr ⟨trivial,fun _ => rfl⟩,rfl,fun _ _ => rfl⟩

theorem audit (a : Bool) :
    accepted Signal53.all law v R live [h] Pilot53.key false [] queryH () (material a) := by
  apply (gate _ _ _ _ _ _ _ _ _ _ _ _ fit registered allSix packets goodKeys _ _ _).mp
  exact ⟨(noFailure _ _ _).mpr ((oracle _ _ _ _ _ _ _ _ _ fit registered allSix packets).mpr
    known),witness a⟩

theorem comparisons :
    (edges idSignal six).length = 4 ∧
    (edges (fun _ : Z => ()) six).length = 5 ∧
    (edges (idSignal ∘ take) [false,true]).length = 0 := by decide

/-- Factor the output through the old model without assuming the global
reliability theorem or examining the other observation classes. -/
theorem project (x : Z) : value book [h] x = [!idSignal x] := by
  have a := (calibrated x.1).2
  have e : stopDuty x.1 = !idSignal x := by
    rcases x with ⟨⟨m,s⟩,t⟩
    cases m <;> rfl
  rw [e] at a
  unfold value bits
  rw [List.map_cons,List.map_nil]
  congr 1
  cases v : idSignal x
  · exact decide_eq_true (a.mpr (by rw [v];rfl))
  · exact decide_eq_false (fun p => by have y := a.mp p;rw [v] at y; cases y)

theorem carried : Contracts idSignal (value book [h]) six idSignal take [false,true] := by
  constructor
  · intro x _
    cases idSignal x <;> simp
  · exact fun a _ => (allSix _).mpr ⟨trivial,fun _ => rfl⟩
  · exact fun _ _ => rfl
  · intro x _
    rw [project,project]
    rfl

theorem afterReuse (a : Bool) :
    (fail (idSignal ∘ take) (value book [h] ∘ take) [false,true] = none ∧
       present v live six () (material a)) ↔
      accepted Signal53.all law v R live [h] Pilot53.key false [] queryH () (material a) :=
  reuse _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ carried fit registered allSix packets goodKeys _ _ _

theorem rejectLostKey :
    ∃ pair, fail (fun _ : Z => ()) (value book [h]) six = some pair ∧
      pair.1 ∈ six ∧ pair.2 ∈ six ∧ value book [h] pair.1 ≠ value book [h] pair.2 := by
  let k := fun _ : Z => ()
  have group : corresponds v off six k := by
    intro x _ y _
    exact ⟨fun _ => (Separate47.sameKey _ _ _ _ _).mpr ⟨rfl,fun _ g => False.elim g⟩,
      fun _ => rfl⟩
  cases e : fail k (value book [h]) six with
  | none =>
    exact (unknown ((oracle _ _ _ _ _ _ _ _ _ fit registered allSix group).mp
      ((noFailure _ _ _).mp e))).elim
  | some pair =>
    obtain ⟨l,r,_,d⟩ := localized _ _ _ pair e
    exact ⟨pair,rfl,l,r,d⟩

theorem optimalSignal :
    ∃ t, Bridge52.optimize book [h] [()] (fun _ => 1) six = some (1,t) ∧
      Tree52.good Prod.snd (Bridge52.answerBits book [h]) (fun _ => 1) [()] six 1 t ∧
      ∀ j, Tree52.doable Prod.snd (Bridge52.answerBits book [h]) (fun _ => 1) [()] six j → 1 ≤ j := by
  have k := minimum.1
  cases e : Bridge52.optimize book [h] [()] (fun _ => 1) six with
  | none => rw [e] at k; cases k
  | some p =>
    obtain ⟨n,t⟩ := p
    rw [e] at k
    have u : n = 1 := Option.some.inj k
    subst n
    exact ⟨t,rfl,Opt52.optimal _ _ _ _ _ _ _ _ e⟩
end Acceptance53

#print axioms Acceptance53.allSix
#print axioms Acceptance53.packets
#print axioms Acceptance53.witness
#print axioms Acceptance53.audit
#print axioms Acceptance53.comparisons
#print axioms Acceptance53.project
#print axioms Acceptance53.carried
#print axioms Acceptance53.afterReuse
#print axioms Acceptance53.rejectLostKey
#print axioms Acceptance53.optimalSignal
