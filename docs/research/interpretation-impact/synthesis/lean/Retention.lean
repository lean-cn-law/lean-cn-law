import Version
import Future

/- Changes are certified replacements of the two summary coordinates, not
   unverified edits of a supplier record. A change to underlying suppliers
   can require BOTH coordinates to be recomputed. -/
namespace S2Future
open S2Route RuleGauge RuleGauge.Contest S1Future
abbrev Bits := Bool → Bool
abbrev Change := Bool → Option Bool
def plans : List (List Bool) := [[false,true]]
def both (v : Bits) : Bool := v false && v true
def bits (a : Alternatives) : Bits
  | false => a.meets
  | true => !a.pool.isEmpty

theorem sufficient_pair (v : Bits) :
    accepted plans v ↔ both v = true := by
  simp [accepted,plans,both]

theorem history_iff (v w : Bits) :
    (∀ e : Change, both (patch e v) = both (patch e w)) ↔ v = w := by
  constructor
  · intro h
    let read : Bits → Change → Bool := fun x e => both (patch e x)
    have m : safe plans read := by
      intro s t eq e
      rw [sufficient_pair,sufficient_pair,show both (patch e s) = both (patch e t) from congrFun eq e]
    exact injective_key plans read (by simp [anti,plans])
      (by intro a; cases a <;> simp [keep,plans]) m v w (funext h)
  · rintro rfl e; rfl

-- All four cells are realized through the actual upstream lists. This
-- supplies reachability for the lower bound within the modeling contract.
def realize (v : Bits) : Alternatives :=
  match v false, v true with
  | true, true => can
  | true, false => noNext
  | false, true => few
  | false, false => neither

theorem represented (v : Bits) : bits (realize v) = v := by
  funext b
  unfold realize
  cases b <;> cases h : v false <;> cases k : v true <;> rfl

def future (p : Stage) (s : Docket) (v : Bits) (e : Change) : Outcome :=
  effect p (flexible s && both (patch e v))

theorem lifted (d : Evidence) (p : Stage) (s : Docket)
    (a : Alternatives) (e : Change) (i : Impact) (loss : Bool)
    (ok : clearFor d) (hi : i ≠ .none) :
    dispose d (asSubject s) (asPhase p) i (realize (patch e (bits a))) loss =
      .upheld (future p s (bits a) e) := by
  rw [actual _ _ _ _ _ _ ok hi]
  have rep (b : Alternatives) : b.replace = both (bits b) := rfl
  unfold optionOf future
  rw [rep,represented]

theorem unchanged (d : Evidence) (p : Stage) (s : Docket)
    (a : Alternatives) (i : Impact) (loss : Bool) (ok : clearFor d) (hi : i ≠ .none) :
    dispose d (asSubject s) (asPhase p) i a loss =
      .upheld (future p s (bits a) (fun _ => none)) := by
  rw [actual _ _ _ _ _ _ ok hi]
  rfl

-- Fixed inquiry types and alternative-evidence changes. To support future
-- file→result or contract transitions one must reopen the corresponding fields.
theorem all_changes (p q : Stage) (s t : Docket) (v w : Bits) :
    (∀ e, future p s v e = future q t w e) ↔
      p = q ∧ flexible s = flexible t ∧ (flexible s = true → v = w) := by
  constructor
  · intro h
    have same := (effect_iff ..).mp (h (fun _ => some true))
    have step : flexible s = flexible t := by
      simpa [both,patch] using same.2
    refine ⟨same.1,step,fun hs => (history_iff _ _).mp ?_⟩
    intro e
    simpa [← step,hs] using ((effect_iff ..).mp (h e)).2
  · rintro ⟨rfl,st,x⟩ e
    unfold future
    rw [← st]
    cases h : flexible s
    · simp
    · rw [x h]

abbrev Key := Stage × Option (Bool × Bool)
def code (p : Stage) (s : Docket) (v : Bits) : Key :=
  (p,if flexible s then some (v false,v true) else none)

theorem code_iff (p q : Stage) (s t : Docket) (v w : Bits) :
    code p s v = code q t w ↔ ∀ e, future p s v e = future q t w e := by
  have two : v = w ↔ v false = w false ∧ v true = w true :=
    ⟨fun h => ⟨congrFun h _,congrFun h _⟩,
      fun h => funext (fun b => by cases b; exact h.1; exact h.2)⟩
  rw [all_changes]
  unfold code
  cases hs : flexible s <;> cases ht : flexible t <;> simp [two]

theorem all_codes (k : Key) :
    ∃ (s : Docket) (p : Stage) (a : Alternatives), code p s (bits a) = k := by
  rcases k with ⟨p,_|⟨b,c⟩⟩
  · exact ⟨.file,p,can,rfl⟩
  · let v : Bits := fun i => if i then c else b
    exact ⟨.result,p,realize v, by rw [represented]; rfl⟩

-- A lower bound on any deterministic key that can be used without
-- rereading the underlying evidence. No empirical case rate is asserted.
theorem lower_bound {K : Type} (key : Stage → Docket → Alternatives → K)
    (ok : ∀ p q s t a b, key p s a = key q t b →
      ∀ e, future p s (bits a) e = future q t (bits b) e) :
    ∃ enc : Key → K, ∀ k j, enc k = enc j → k = j := by
  have choose : ∀ k : Key, ∃ u : Stage × Docket × Alternatives,
      code u.1 u.2.1 (bits u.2.2) = k := by
    intro k
    obtain ⟨s,p,a,h⟩ := all_codes k
    exact ⟨(p,s,a),h⟩
  let rep (k : Key) := Classical.choose (choose k)
  have recovers (k : Key) :
      code (rep k).1 (rep k).2.1 (bits (rep k).2.2) = k :=
    Classical.choose_spec (choose k)
  refine ⟨fun k => key (rep k).1 (rep k).2.1 (rep k).2.2,?_⟩
  intro k j eq
  exact (recovers k).symm.trans (((code_iff ..).mpr (ok _ _ _ _ _ _ eq)).trans (recovers j))

theorem hidden :
    let off : Change := fun _ => none
    let fixCount : Change := fun i => if i then none else some true
    future .awarded .result (bits few) off = future .awarded .result (bits noNext) off ∧
    future .awarded .result (bits few) fixCount ≠
      future .awarded .result (bits noNext) fixCount := by
  exact ⟨rfl,by decide⟩
end S2Future
