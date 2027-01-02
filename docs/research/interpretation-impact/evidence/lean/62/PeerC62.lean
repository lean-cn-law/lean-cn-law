import Std

namespace PeerC62

variable {W I D P : Type}

def Hit (X B : W → Prop) : Prop :=
  ∃ w, X w ∧ B w

def Fits (L U : W → Prop) (F : I → W → Prop) (X : W → Prop) : Prop :=
  (∀ w, L w → X w) ∧ (∀ w, X w → U w) ∧ ∀ i, Hit X (F i)

def Forced (L U : W → Prop) (F : I → W → Prop) (B : W → Prop) : Prop :=
  Hit L B ∨ ∃ i, ∀ w, U w → F i w → B w

variable {L U : W → Prop} {F : I → W → Prop}

theorem forced_iff (hu : Fits L U F U) (B : W → Prop) :
    (∀ X, Fits L U F X → Hit X B) ↔ Forced L U F B := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    let X : W → Prop := fun w => U w ∧ ¬ B w
    have hx : Fits L U F X := by
      refine ⟨fun w hw => ⟨hu.1 w hw,
        fun hb => hn (Or.inl ⟨w, hw, hb⟩)⟩, fun _ hw => hw.1, ?_⟩
      intro i
      apply Classical.byContradiction
      intro hi
      apply hn
      refine Or.inr ⟨i, ?_⟩
      intro w hw hf
      exact Classical.byContradiction (fun nb => hi ⟨w, ⟨hw, nb⟩, hf⟩)
    obtain ⟨w, hw, hb⟩ := h X hx
    exact hw.2 hb
  · intro h X hx
    rcases h with ⟨w, hw, hb⟩ | ⟨i, hi⟩
    · exact ⟨w, hx.1 w hw, hb⟩
    · obtain ⟨w, hw, hf⟩ := hx.2.2 i
      exact ⟨w, hw, hi w (hx.2.1 w hw) hf⟩

theorem uniform (hu : Fits L U F U) (B : P → W → Prop) (out : P → Prop) :
    (∀ X, Fits L U F X → ∀ p, out p ↔ Hit X (B p)) ↔
    (∀ w, U w → ∀ p, B p w → out p) ∧
    (∀ p, out p → Forced L U F (B p)) := by
  constructor
  · intro h
    exact ⟨fun w hw p hb => (h U hu p).mpr ⟨w, hw, hb⟩,
      fun p hp => (forced_iff hu (B p)).mp
        (fun X hx => (h X hx p).mp hp)⟩
  · rintro ⟨hc, hs⟩ X hx p
    refine ⟨fun hp => (forced_iff hu (B p)).mpr (hs p hp) X hx, ?_⟩
    rintro ⟨w, hw, hb⟩
    exact hc w (hx.2.1 w hw) p hb

def Fiber (bad : W → D → Prop) (Q : W → Prop) (s : D → Prop) (w : W) : Prop :=
  Q w ∧ ∀ d, s d → ¬ bad w d

def Cone (bad : W → D → Prop) (Q : W → Prop) (w v : W) : Prop :=
  Q v ∧ ∀ d, bad v d → bad w d

theorem transfer (bad : W → D → Prop) (Q X Y : W → Prop) :
    (∀ s, Hit X (Fiber bad Q s) → Hit Y (Fiber bad Q s)) ↔
    ∀ w, X w → Q w → Hit Y (Cone bad Q w) := by
  constructor
  · intro h w hw hq
    obtain ⟨v, hv, hqv, sv⟩ :=
      h (fun d => ¬ bad w d) ⟨w, hw, hq, fun _ hd => hd⟩
    exact ⟨v, hv, hqv, fun d hd =>
      Classical.byContradiction (fun hn => sv d hn hd)⟩
  · rintro h s ⟨w, hw, hq, sw⟩
    obtain ⟨v, hv, hqv, sub⟩ := h w hw hq
    exact ⟨v, hv, hqv, fun d hd hvd => sw d hd (sub d hvd)⟩

theorem robust (hu : Fits L U F U) (bad : W → D → Prop) (Q M : W → Prop) :
    (∀ X, Fits L U F X → ∀ s,
      Hit M (Fiber bad Q s) ↔ Hit X (Fiber bad Q s)) ↔
    (∀ w, U w → Q w → Hit M (Cone bad Q w)) ∧
    (∀ w, M w → Q w → Forced L U F (Cone bad Q w)) := by
  constructor
  · intro h
    refine ⟨(transfer bad Q U M).mp (fun s => (h U hu s).mpr), ?_⟩
    intro w hw hq
    apply (forced_iff hu (Cone bad Q w)).mp
    intro X hx
    exact (transfer bad Q M X).mp (fun s => (h X hx s).mp) w hw hq
  · rintro ⟨hc, hs⟩ X hx s
    exact ⟨(transfer bad Q M X).mpr (fun w hw hq =>
      (forced_iff hu (Cone bad Q w)).mpr (hs w hw hq) X hx) s,
      (transfer bad Q X M).mpr (fun w hw => hc w (hx.2.1 w hw)) s⟩

end PeerC62
