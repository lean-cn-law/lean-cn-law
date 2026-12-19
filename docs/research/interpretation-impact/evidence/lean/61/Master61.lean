import Fields61
import Quotient61
import Residual60
/-! Passage from the independently declared meaning to a finite comparison basis.
No assumption that the old program has the same outputs as the legal reference. -/
namespace Master61
open Chain61 Basis61 Residual60 Derive61 Compile61
variable {W O K Y A G I : Type}

def compared (xs : List W) (obs : W → O) (f : K → W → Bool)
    (edges : Pairs W) (a : W → Y) (ks : List K) :=
  Agrees (tested (· ∈ xs) (record obs f (· ∈ ks)) edges) a

theorem finite {xs : List W} {obs : W → O} {f : K → W → Bool} {edges : Pairs W}
    (cut : robust (· ∈ xs) obs f edges) (a : W → Y) (ks : List K) :
    compared xs obs f edges a ks ↔ Missing60.Sufficient xs (Missing60.enrich obs f ks) a := by
  rw [compared,reflect cut,onList]
  constructor
  · intro h x y hx hy ho hh
    exact h x y ⟨hx,hy,same.mpr ⟨ho,hh⟩⟩
  · intro h x y he
    obtain ⟨ho,k⟩ := same.mp he.2.2
    exact h x y he.1 he.2.1 ho k

theorem coverage {real : W → Prop} {xs : List W} {obs : W → O} {f : K → W → Bool}
    {edges : Pairs W} (sub : ∀ x ∈ xs, real x) (cut : robust (· ∈ xs) obs f edges)
    (a : W → Y) (cat : List K) :
    (∀ ks, List.Sublist ks cat →
      (compared xs obs f edges a ks ↔ Safe real obs a f ks)) ↔
      Reduces real xs obs a f cat := by
  simp only [finite cut]
  exact equivalent sub _ _ _ _

/-- Only per-sample licensing is needed here. The remaining coverage obligation
explicitly uses the external answer, not the output being evaluated. -/
theorem end_to_end [DecidableEq G] {real : W → Prop} {xs : List W}
    {obs : W → O} {f : K → W → Bool} {edges : Pairs W}
    (sub : ∀ x ∈ xs, real x) (cut : robust (· ∈ xs) obs f edges)
    (src : List (Block I)) (lex : Lex I A G) (v : W → A → Bool)
    (ref : W → G → Prop) (cat : List K)
    (license : ∀ x ∈ xs, ∀ g, Derives (legal src lex) (v x) g ↔ ref x g) :
    (∀ ks, List.Sublist ks cat →
      (compared xs obs f edges (fun x => engine src lex (v x)) ks ↔
        Safe real obs ref f ks)) ↔ Reduces real xs obs ref f cat := by
  have eq (x y : W) (hx : x ∈ xs) (hy : y ∈ xs) :
      engine src lex (v x) = engine src lex (v y) ↔ ref x = ref y := by
    constructor
    · intro h
      funext g
      apply propext
      rw [← license x hx,← license y hy,← source_to_output,← source_to_output,h]
    · intro h
      funext g
      apply Bool.eq_iff_iff.mpr
      rw [source_to_output,source_to_output,license x hx,license y hy,h]
  rw [← coverage sub cut]
  apply forall_congr'
  intro ks
  apply forall_congr'
  intro _
  have check : compared xs obs f edges (fun x => engine src lex (v x)) ks ↔
      compared xs obs f edges ref ks :=
    ⟨fun h x y e => (eq x y e.1.1 e.1.2.1).mp (h x y e),
     fun h x y e => (eq x y e.1.1 e.1.2.1).mpr (h x y e)⟩
  exact iff_congr check Iff.rfl

/-- Four artifacts and all deterministic downstream analysis together cannot recover
an unrecorded distinction. Does not assert any historical reviewer used these channels. -/
theorem four {U V R T : Type} (model : W → U) (proofs : W → V)
    (tests : W → R) (review : W → T) (ref : W → Y) {x z : W}
    (m : model x = model z) (p : proofs x = proofs z)
    (t : tests x = tests z) (r : review x = review z) (ne : ref x ≠ ref z) :
    ¬ ∃ d : U → V → R → T → Y, ∀ w, d (model w) (proofs w) (tests w) (review w) = ref w := by
  rintro ⟨d,h⟩
  apply ne
  rw [← h x,← h z,m,p,t,r]

/-- Every sample conflict points to at least one divergent comparison in the basis.
The bases are undirected. No claim that this edge isolates one particular cause. -/
theorem exposed {D : W → Prop} {obs : W → O} {f : K → W → Bool} {S : Pairs W}
    (cut : robust D obs f S) (s : K → Prop) (a : W → Y)
    {x y : W} (sameRow : fiber D (record obs f s) x y) (disagree : a x ≠ a y) :
    ∃ u v, tested D (record obs f s) S u v ∧ a u ≠ a v := by
  apply Classical.byContradiction
  intro none
  apply disagree
  exact (reflect cut s a).mp (fun u v uv =>
    Classical.byContradiction fun ne => none ⟨u,v,uv,ne⟩) x y sameRow
end Master61
