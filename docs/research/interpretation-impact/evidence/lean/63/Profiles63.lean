import Search63
/-!
Memoise partitions, not individual labels. Two facts with a bijective
renaming of their joint outputs have exactly the same deletion tests.
-/
namespace Profiles63
open Cuts63
variable {X W Y : Type} {m : W → Prop} {f : X → W → Y}

def refines (m : W → Prop) (f : X → W → Y) (t x : X) :=
  ∀ r w, m r → m w → f t r = f t w → f x r = f x w

theorem transfer {t x} (b : refines m f t x) (s : Pool63.Pool m)
    (h : pass s f t) : pass s f x := by
  rintro y ⟨w,p,rfl⟩
  obtain ⟨r,d,u,g⟩ := h (f t w) ⟨w,p,rfl⟩
  exact ⟨r,d,u,b _ _ u p g⟩

theorem representative {xs : List X} (h : ∀ x, ∃ t ∈ xs, refines m f t x) :
    detects m f (· ∈ xs) := by
  intro s q x
  obtain ⟨t,a,b⟩ := h x
  exact transfer b s (q t a)

theorem compact [DecidableEq Y] {rs : List W} (listed : ∀ w, m w ↔ w ∈ rs)
    {xs : List X} (h : ∀ x, ∃ t ∈ xs, refines m f t x) (ts : List X) :
    Search63.check rs f xs ts = true ↔ detects m f (· ∈ ts) :=
  Search63.reduces listed xs ts (representative h)
end Profiles63
