import Std

namespace PeerA62

variable {D A : Type} (e : A → D → Prop) (G : D → Prop)
  (L : (A → Prop) → Prop)

def Sat (T : A → Prop) (w : D) : Prop :=
  ∀ a, T a → e a w

def Safe (T : A → Prop) : Prop :=
  ∀ w, Sat e T w → G w

def Valid (T : A → Prop) : Prop :=
  L T ∧ (∃ w, Sat e T w) ∧ Safe e G T

def Weakest (T : A → Prop) : Prop :=
  Valid e G L T ∧
    ∀ S, Valid e G L S → ∀ w, Sat e S w → Sat e T w

def Cover (w : D) : Prop :=
  ∃ T, Valid e G L T ∧ Sat e T w

def Common (a : A) : Prop :=
  ∀ w, Cover e G L w → e a w

theorem weakest_iff :
    (∃ T, Weakest e G L T) ↔
    (∃ w, Cover e G L w) ∧ Safe e G (Common e G L) ∧
    (∃ T, L T ∧ ∀ w, Sat e T w ↔ Sat e (Common e G L) w) := by
  constructor
  · rintro ⟨T, hv, hw⟩
    obtain ⟨w, hwt⟩ := hv.2.1
    have inc : ∀ v, Cover e G L v → Sat e T v := by
      rintro v ⟨S, hs, h⟩
      exact hw S hs v h
    have back : ∀ v, Sat e (Common e G L) v → Sat e T v :=
      fun v h a ha => h a (fun u hu => inc u hu a ha)
    exact ⟨⟨w, T, hv, hwt⟩, fun v h => hv.2.2 v (back v h),
      T, hv.1, fun v => ⟨fun h a ha => ha v ⟨T, hv, h⟩, back v⟩⟩
  · rintro ⟨⟨w, hw⟩, hs, T, ht, he⟩
    have inc : ∀ v, Cover e G L v → Sat e T v :=
      fun v h => (he v).mpr (fun a ha => ha v h)
    exact ⟨T, ⟨ht, ⟨w, inc w hw⟩, fun v h => hs v ((he v).mp h)⟩,
      fun S hv v h => inc v ⟨S, hv, h⟩⟩

theorem common_iff (hc : L (Common e G L)) :
    (∃ T, Weakest e G L T) ↔
    (∃ w, Cover e G L w) ∧ Safe e G (Common e G L) := by
  rw [weakest_iff e G L]
  exact ⟨fun h => ⟨h.1, h.2.1⟩,
    fun h => ⟨h.1, h.2, Common e G L, hc, fun _ => Iff.rfl⟩⟩

def free (_ : Bool → Prop) : Prop := True
def onlyA (a b : Bool) : Prop := b = a
def goodB (w : Bool) : Prop := w = true
def twins (_ : Bool) (w : Bool) : Prop := w = true

def rawMeet (a : Bool) : Prop :=
  ∀ T, Valid twins goodB free T → T a

theorem duplicate_counterexample :
    (∃ T, Weakest twins goodB free T) ∧ ¬ Safe twins goodB rawMeet := by
  have v (a : Bool) : Valid twins goodB free (onlyA a) :=
    ⟨trivial, ⟨true, fun _ _ => rfl⟩, fun _ h => h a rfl⟩
  refine ⟨⟨onlyA true, v true, fun _ hv w h _ _ => hv.2.2 w h⟩, ?_⟩
  intro hs
  have h : false = true := hs false (by
    intro a ha
    have ht : a = true := ha (onlyA true) (v true)
    have hf : a = false := ha (onlyA false) (v false)
    have bad : true = false := ht.symm.trans hf
    cases bad)
  cases h

def splitE (a : Bool) (w : Option Bool) : Prop := w = some a
def splitG (w : Option Bool) : Prop := ∃ a : Bool, w = some a

theorem split_no_weakest : ¬ ∃ T, Weakest splitE splitG free T := by
  rintro ⟨T, hv, hw⟩
  have hit (a : Bool) : Sat splitE (onlyA a) (some a) := by
    intro b hb
    change b = a at hb
    exact congrArg some hb.symm
  have v (a : Bool) : Valid splitE splitG free (onlyA a) :=
    ⟨trivial, ⟨some a, hit a⟩, fun _ h => ⟨a, h a rfl⟩⟩
  have covers (a : Bool) : Sat splitE T (some a) :=
    hw (onlyA a) (v a) (some a) (hit a)
  have hn : Sat splitE T none := by
    intro a ha
    have ht : some true = some a := covers true a ha
    have hf : some false = some a := covers false a ha
    have bad : some true = some false := ht.trans hf.symm
    cases bad
  obtain ⟨a, ha⟩ := hv.2.2 none hn
  cases ha

end PeerA62
