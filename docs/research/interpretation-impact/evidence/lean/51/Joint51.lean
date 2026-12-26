import Lookup51
import Verify51
namespace Joint51
open Text31 Books51 Verify51 Source48 Compact30 Limit49 Grid49 Lookup51
variable {K J W V Q B U : Type}
def codes (names : List Head) (a : Head → Prop) (s : List Bool) :=
  ∃ xs, (∀ h, h ∈ xs ↔ a h) ∧ bits names xs = s
def external (D : W → Prop) (law : W → Claim K → Prop)
    (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
    (names : List Head) (u : W × (Q → B)) (s : List Bool) :=
  ∃ w, valid D R w ∧ packet v S w = packet v S u ∧ codes names (answer law w.1) s

theorem codeCorrect (law : Claim K → Prop) (b : Book K J)
    (fit : Fit law b) (names : List Head) (s : List Bool) :
    codes names (wanted law) s ↔ bits names (outputs b) = s := by
  have a : ∀ h, h ∈ outputs b ↔ wanted law h :=
    fun h => Iff.of_eq (congrFun (bookExact _ _ fit) h)
  constructor
  · rintro ⟨xs,g,rfl⟩
    exact (atBit _ _ _).mpr fun h _ => (a h).trans (g h).symm
  · exact fun e => ⟨outputs b,a,e⟩

theorem injectiveOn (names : List Head) (a b : Head → Prop)
    (ca : ∀ h, a h → h ∈ names) (cb : ∀ h, b h → h ∈ names)
    (s : List Bool) (x : codes names a s) (y : codes names b s) : a = b := by
  obtain ⟨xs,g,xsE⟩ := x
  obtain ⟨ys,h,ysE⟩ := y
  have f := (atBit _ _ _).mp (xsE.trans ysE.symm)
  exact funext fun k => propext
    ⟨fun p => (h k).mp ((f k (ca k p)).mp ((g k).mpr p)),
     fun q => (g k).mp ((f k (cb k q)).mpr ((h k).mpr q))⟩

variable (D : W → Prop) (law : W → Claim K → Prop) (b : W → Book K J)
  (v : W → V) (R : W → (Q → B) → Prop) (S : Q → Prop)
  (p : Nat → Stream → Bool) (z : Stream → W × (Q → B))
  (o : Nat → Stream → U) (names : List Head)
def transcript (x : Stream) := fun i => o i x

theorem interpret (fit : ∀ x, D x → Fit (law x) (b x)) (c : Coding D v R S p z o)
    (x : Stream) (real : actual (domain p) x) (a : List Bool) :
    image p (vector b z names) o (transcript o x) a ↔ external D law v R S names (z x) a := by
  constructor
  · rintro ⟨y,⟨dy,e⟩,g⟩
    have d := c.inside _ dy
    exact ⟨z y,d,(c.observation y x dy real).mp e,
      (codeCorrect _ _ (fit _ d.1) names a).mpr g⟩
  · rintro ⟨w,d,e,h⟩
    obtain ⟨y,dy,rfl⟩ := c.onto _ d
    exact ⟨y,⟨dy,(c.observation y x dy real).mpr e⟩,
      (codeCorrect _ _ (fit _ d.1) names a).mp h⟩

variable [DecidableEq U] (r : Nat → Nat) (inner : Nat → List (List Bool))

/-- The approved inner witnesses may come from any independent procedure.
All headings in one output must have one common legal world. -/
theorem collection (fit : ∀ x, D x → Fit (law x) (b x)) (c : Coding D v R S p z o)
    (wid : ∀ n, width p (vector b z names) o n (r n))
    (x : Stream) (real : actual (domain p) x)
    (sound : ∀ n, ∀ a ∈ inner n, external D law v R S names (z x) a)
    (n : Nat) (pass : stop p (vector b z names) o (transcript o x) r inner n = true) :
    ∀ a, a ∈ inner n ↔ external D law v R S names (z x) a := by
  have e := interpret _ _ _ _ _ _ _ _ _ names fit c x real
  have ok := (tight p (vector b z names) o (transcript o x) r inner wid
    (fun m a g => (e a).mpr (sound m _ g)) n pass).2
  exact fun a => (ok a).trans (e a)

theorem eventual (fit : ∀ x, D x → Fit (law x) (b x)) (c : Coding D v R S p z o)
    (wid : ∀ n, width p (vector b z names) o n (r n)) (nest : nested (domain p))
    (x : Stream) (real : actual (domain p) x)
    (grow : ∀ i j, i ≤ j → ∀ a ∈ inner i, a ∈ inner j) :
    (∃ n, stop p (vector b z names) o (transcript o x) r inner n = true) ↔
      ∀ a, external D law v R S names (z x) a → ∃ k, a ∈ inner k := by
  rw [stopIff _ _ _ _ _ _ wid nest grow]
  exact forall_congr' fun a => imp_congr (interpret _ _ _ _ _ _ _ _ _ names fit c x real a) Iff.rfl

def listed (names : List Head) (rows : List (List Bool)) (a : Head → Prop) :=
  (∀ h, a h → h ∈ names) ∧ ∃ s ∈ rows, codes names a s

/-- External family equality, with no free choice of a separate witness for
each answer and no truncation outside the list of registered names. -/
theorem fullSets (fit : ∀ x, D x → Fit (law x) (b x)) (c : Coding D v R S p z o)
    (cat : ∀ x, D x → namesAll names (b x))
    (wid : ∀ n, width p (vector b z names) o n (r n))
    (x : Stream) (real : actual (domain p) x)
    (sound : ∀ n, ∀ a ∈ inner n, external D law v R S names (z x) a)
    (n : Nat) (pass : stop p (vector b z names) o (transcript o x) r inner n = true) :
    ∀ a, listed names (inner n) a ↔
      ∃ w, valid D R w ∧ packet v S w = packet v S (z x) ∧ answer law w.1 = a := by
  have f := collection D law b v R S p z o names r inner fit c wid x real sound n pass
  have bounded : ∀ y, D y → ∀ h, answer law y h → h ∈ names := by
    intro y dy h ah
    apply memberTitle names (b y) (cat _ dy) h
    change emits (b y) h
    rw [bookExact _ _ (fit y dy)]
    exact ah
  intro a
  constructor
  · rintro ⟨limitA,s,m,zs⟩
    obtain ⟨w,d,e,t⟩ := (f s).mp m
    exact ⟨w,d,e,injectiveOn names _ _ (bounded _ d.1) limitA s t zs⟩
  · rintro ⟨w,d,e,rfl⟩
    let s := bits names (outputs (b w.1))
    have co : codes names (answer law w.1) s :=
      (codeCorrect _ _ (fit _ d.1) _ _).mpr rfl
    exact ⟨bounded _ d.1,s,(f s).mpr ⟨w,d,e,co⟩,co⟩
end Joint51

#print axioms Joint51.codeCorrect
#print axioms Joint51.injectiveOn
#print axioms Joint51.interpret
#print axioms Joint51.collection
#print axioms Joint51.eventual
#print axioms Joint51.fullSets
