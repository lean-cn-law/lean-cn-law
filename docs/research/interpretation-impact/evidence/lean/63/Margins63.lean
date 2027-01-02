import PeerC63
/-!
The tokeniser and the abstract row producer need not enumerate concrete worlds.
Only the two asymmetric frontiers of observable patterns matter.
The forward and backward obligations are deliberately independent.
-/
namespace Margins63

variable {X K : Type}
abbrev Row (K : Type) := K → Bool
def Le (s : List K) (a b : Row K) : Prop :=
  ∀ k ∈ s, a k = true → b k = true
def leB (s : List K) (a b : Row K) : Bool :=
  s.all fun k => !a k || b k
def Safe (s : List K) (obs : X → Row K) (p : X → Prop) :=
  ∀ x y, p x → ¬ p y → ¬ Le s (obs x) (obs y)
def Fine (s : List K) (pos neg : List (Row K)) :=
  ∀ a ∈ pos, ∀ b ∈ neg, ¬ Le s a b
def Sep (s : List K) (obs : X → Row K) (p : X → Prop) :=
  ∃ d : Row K → Prop, (∀ a b, Le s a b → d a → d b) ∧ ∀ x, d (obs x) ↔ p x
def Outer (keys : List K) (obs : X → Row K) (p : X → Prop)
    (pos neg : List (Row K)) :=
  (∀ x, p x → ∃ a ∈ pos, Le keys a (obs x)) ∧
  (∀ y, ¬p y → ∃ b ∈ neg, Le keys (obs y) b)
def Inner (keys : List K) (obs : X → Row K) (p : X → Prop)
    (pos neg : List (Row K)) :=
  (∀ a ∈ pos, ∃ x, p x ∧ Le keys (obs x) a) ∧
  (∀ b ∈ neg, ∃ y, ¬p y ∧ Le keys b (obs y))
def lowerB (s : List K) (pos : List (Row K)) (r : Row K) :=
  pos.any fun a => leB s a r
def upperB (s : List K) (neg : List (Row K)) (r : Row K) :=
  !(neg.any fun b => leB s r b)
def accepts (s : List K) (pos neg : List (Row K)) : Bool :=
  pos.all fun a => upperB s neg a
def emit (s : List K) (pos : List (Row K)) : List (List K) :=
  pos.map fun a => s.filter a
def run (rules : List (List K)) (r : Row K) := rules.any (fun c => c.all r)

variable {keys s t : List K} {a b c : Row K} {p : X → Prop} {obs : X → Row K}
    {pos neg : List (Row K)}

theorem refl (s : List K) (a : Row K) : Le s a a := fun _ _ h => h

theorem trans (x : Le s a b) (y : Le s b c) : Le s a c :=
  fun k h z => y k h (x k h z)

theorem restrict (st : s ⊆ t) (h : Le t a b) : Le s a b :=
  fun k m => h k (st m)

theorem test : leB s a b = true ↔ Le s a b := by
  rw [leB,List.all_eq_true]
  constructor
  · intro h k m v
    simpa [v] using h k m
  · intro h k m
    cases e : a k with
    | false => rfl
    | true => simpa using h k m e

theorem lower : lowerB s pos b = true ↔ ∃ a ∈ pos, Le s a b := by
  simp only [lowerB,List.any_eq_true,test]

theorem upper : upperB s neg a = true ↔ ∀ b ∈ neg, ¬Le s a b := by
  simp [upperB,← test]

theorem check : accepts s pos neg = true ↔ Fine s pos neg := by
  simp only [accepts,List.all_eq_true,upper,Fine]

theorem generate : run (emit s pos) b = true ↔ lowerB s pos b = true := by
  rw [lower,run,List.any_eq_true]
  constructor
  · rintro ⟨cl,h,hc⟩
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    exact ⟨a,m,fun k n v => List.all_eq_true.mp hc k (List.mem_filter.mpr ⟨n,v⟩)⟩
  · rintro ⟨a,h,m⟩
    refine ⟨_,List.mem_map.mpr ⟨a,h,rfl⟩,List.all_eq_true.mpr ?_⟩
    intro k z
    obtain ⟨n,v⟩ := List.mem_filter.mp z
    exact m k n v

theorem polarity : Sep s obs p ↔ Safe s obs p := by
  constructor
  · rintro ⟨d,h,q⟩ x y xp yn l
    exact yn ((q y).mp (h _ _ l ((q x).mpr xp)))
  · intro hs
    refine ⟨fun b => ∃ x, p x ∧ Le s (obs x) b, ?_, ?_⟩
    · rintro a b l ⟨x,h,r⟩
      exact ⟨x,h,trans r l⟩
    · intro y
      constructor
      · rintro ⟨x,h,l⟩
        exact Classical.byContradiction fun n => hs x y h n l
      · exact fun h => ⟨y,h,refl _ _⟩

theorem finite_language :
    (∃ s, Sep s obs p) ↔ PeerC63.Gen (fun x k => obs x k = true) p := by
  rw [PeerC63.criterion]
  constructor
  · rintro ⟨s,h⟩
    exact ⟨s,fun x y a l => Classical.byContradiction
      fun n => (polarity.mp h) x y a n l⟩
  · rintro ⟨s,h⟩
    exact ⟨s,polarity.mpr fun x y a n l => n (h x y a l)⟩

/-- Two directed covers suffice even if a frontier element is not a real case. -/
theorem release (sub : s ⊆ keys) (out : Outer keys obs p pos neg)
    (pass : accepts s pos neg = true) (x : X) :
    (run (emit s pos) (obs x) = true ↔ p x) ∧
    (upperB s neg (obs x) = true ↔ p x) := by
  have yes : p x → lowerB s pos (obs x) = true := by
    intro z
    obtain ⟨a,m,l⟩ := out.1 x z
    exact lower.mpr ⟨a,m,restrict sub l⟩
  have gap : lowerB s pos (obs x) = true → upperB s neg (obs x) = true := by
    intro z
    obtain ⟨a,m,l⟩ := lower.mp z
    exact upper.mpr fun b n r => check.mp pass a m b n (trans l r)
  have no : upperB s neg (obs x) = true → p x := by
    intro z
    apply Classical.byContradiction
    intro h
    obtain ⟨b,n,r⟩ := out.2 x h
    exact upper.mp z b n (restrict sub r)
  rw [generate]
  exact ⟨⟨fun h => no (gap h),yes⟩,⟨no,fun h => gap (yes h)⟩⟩

theorem positive (sub : s ⊆ keys) (out : Outer keys obs p pos neg)
    (pass : accepts s pos neg = true) : Sep s obs p := by
  refine ⟨fun a => lowerB s pos a = true,?_,fun x =>
    generate.symm.trans (release sub out pass x).1⟩
  intro a b l h
  obtain ⟨u,m,z⟩ := lower.mp h
  exact lower.mpr ⟨u,m,trans z l⟩

theorem negative (sub : s ⊆ keys) (inv : Inner keys obs p pos neg)
    (ok : Sep s obs p) : accepts s pos neg = true := by
  refine check.mpr ?_
  intro a ma b mb l
  obtain ⟨x,h,e⟩ := inv.1 a ma
  obtain ⟨y,n,f⟩ := inv.2 b mb
  exact polarity.mp ok x y h n (trans (restrict sub e) (trans l (restrict sub f)))

theorem exact_between (sub : s ⊆ keys) (out : Outer keys obs p pos neg)
    (inv : Inner keys obs p pos neg) :
    accepts s pos neg = true ↔ Sep s obs p :=
  ⟨positive sub out, negative sub inv⟩

theorem no_extension (inv : Inner keys obs p pos neg)
    (fail : accepts keys pos neg = false) : ¬∃ s, s ⊆ keys ∧ Sep s obs p := by
  rintro ⟨s,sub,hs⟩
  have mx : Sep keys obs p := polarity.mpr fun x y h n l =>
    polarity.mp hs x y h n (restrict sub l)
  exact Bool.false_ne_true (fail.symm.trans (negative (fun _ z => z) inv mx))

theorem same_table (keys : List K) (tp tn : List (Row K)) :
    Outer keys (fun x : {x : Row K // x ∈ tp ∨ x ∈ tn} => x.val) (fun x => x.val ∈ tp) tp tn := by
  refine ⟨fun x h => ⟨_,h,refl _ _⟩,?_⟩
  intro y h
  exact ⟨_,y.property.resolve_left h,refl _ _⟩

end Margins63
