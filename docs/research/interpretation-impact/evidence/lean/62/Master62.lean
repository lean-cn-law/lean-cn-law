import Gate62
import Trees62
import Two62
import Optimal62
/-!
Two end-to-end equivalences. The finite signed-demand reduction plugs into
the R61 source compiler. The three release checks need independent licensing
only for the surviving worlds, not for unreachable ones. A permission to
solve one problem is not an exhaustive account of the admissible universe.
-/
namespace Master62
open Derive61 Compile61 Release62 Core62 Durable62 Isolation62 Machine62
variable {A G I K W : Type} [DecidableEq G]

theorem signed_source (src : List (Block I)) (lex : Lex I A G) (z : A → Bool)
    (D : (A → Bool) → Prop) (g : G) (atoms : List A) (allA : ∀ a, a ∈ atoms) :
    (∀ y, D y → (engine src lex z g = true ↔ engine src lex y g = true)) ↔
    let bodies := Trees62.literals (legal src lex) g
    (∀ i y, Optimal62.minimal D (Small62.pos (bodies i)) y →
      Small62.Body (bodies i) y → engine src lex z g = true) ∧
    (engine src lex z g = true → ¬∃ s, Small62.Choice bodies s ∧
      ∃ y, Optimal62.minimal D (Small62.pos (Small62.flipped s)) y ∧ PeerB62.Blocks s y) := by
  dsimp only
  simp only [source_to_output,Trees62.flatten]
  exact Small62.stable _ z (fun _ => Optimal62.finite atoms allA D _)
    (fun _ _ => Optimal62.finite atoms allA D _)

omit [DecidableEq G] in
theorem local_iff {p : W → Prop} {q law : G → W → Prop} {o : G → Prop}
    {B : (W → Prop) → Prop} (localLaw :
      ∀ X, B X → ∀ w, X w → p w → ∀ g, law g w ↔ q g w)
    (r : W → Prop) (rp : Sub r p) (X : W → Prop) (x : B X) :
    Exact X r q o ↔ Exact X r law o := by
  have cmp (g : G) :
      PeerC62.Hit X (fun w => r w ∧ q g w) ↔ PeerC62.Hit X (fun w => r w ∧ law g w) := by
    constructor
    · rintro ⟨w,z,a,t⟩
      exact ⟨w,z,a,(localLaw X x w z (rp w a) g).mpr t⟩
    · rintro ⟨w,z,a,t⟩
      exact ⟨w,z,a,(localLaw X x w z (rp w a) g).mp t⟩
  exact ⟨fun h g => (h g).trans (cmp g),fun h g => (h g).trans (cmp g).symm⟩

theorem certified (ps : List (List W)) (gs : List G) (p : W → Bool) (out : G → Bool)
    (ws : List W) (ts : List K) (e : K → W → Bool)
    (src : W → List (Block I)) (lex : W → Lex I A G) (fact : W → A → Bool)
    (law : G → W → Prop) (B : (W → Prop) → Prop)
    (pools : ∀ X, B X ↔ Family ps X)
    (allG : ∀ g, g ∈ gs) (allK : ∀ k, k ∈ ts) (allW : ∀ w, w ∈ ws)
    (inc : Up (Scan62.allowed e) (Scan62.says p))
    (licensed : ∀ X, B X → ∀ w, X w → p w = true → ∀ g,
      law g w ↔ Derives (legal (src w) (lex w)) (fact w) g) :
    let q := fun g w => engine (src w) (lex w) (fact w) g
    let o := Scan62.says out
    let r := Scan62.says p
    (Gate62.before ps gs q out p = true ↔ (∃ X, B X) ∧ Prior B r law o) ∧
    (Gate62.now ps gs q out p = true ↔ Seen B r law o) ∧
    (Gate62.later ps gs q out p ws ts e = true ↔
      Live B r ∧ Uniform B (Scan62.allowed e) law o r) := by
  have eq : B = Family ps := funext fun X => propext (pools X)
  subst B
  let q := fun g w => engine (src w) (lex w) (fact w) g
  let r := Scan62.says p
  let o := Scan62.says out
  have same (X) (x : Family ps X) (w) (a : X w) (h : r w) (g) :
      law g w ↔ Scan62.rel q g w :=
    (licensed X x w a h g).trans (source_to_output _ _ _ _).symm
  have cmp (s) (a : Sub s r) (X) (x : Family ps X) :
      Exact X s (Scan62.rel q) o ↔ Exact X s law o := local_iff same s a X x
  have c := cmp r (fun _ z => z)
  dsimp only
  rw [Gate62.before_iff _ _ _ _ _ allG,Gate62.now_iff _ _ _ _ _ allG,
    Gate62.later_iff _ _ _ _ _ allG _ _ _ allW allK inc]
  refine ⟨and_congr_right (fun _ => ?_),and_congr_right (fun _ => ?_),
    and_congr_right (fun _ => ?_)⟩
  · exact ⟨fun t X x => ⟨(t X x).1,(c X x).mp (t X x).2⟩,
      fun t X x => ⟨(t X x).1,(c X x).mpr (t X x).2⟩⟩
  · exact ⟨fun t X x h => (c X x).mp (t X x h),fun t X x h => (c X x).mpr (t X x h)⟩
  · exact ⟨fun t s m a X x h => (cmp s a X x).mp (t s m a X x h),
      fun t s m a X x h => (cmp s a X x).mpr (t s m a X x h)⟩
end Master62
