import Repair
open Discover
namespace Transport
variable {A B I J K L V U Y Z : Type}
variable {xs : List A} {ys : List B} {k : A → K} {l : B → L}
  {t : A → Y} {u : B → Z} {f : A → I → V} {g : B → J → U}
  {corr : A → B → Prop} {rename : I → J}

/-- Equality structure, not data values. Multiple representatives are allowed. -/
structure Match (xs : List A) (ys : List B) (k : A → K) (l : B → L)
    (t : A → Y) (u : B → Z) (f : A → I → V) (g : B → J → U)
    (corr : A → B → Prop) (rename : I → J) : Prop where
  left : ∀ a ∈ xs, ∃ b ∈ ys, corr a b
  right : ∀ b ∈ ys, ∃ a ∈ xs, corr a b
  keys : ∀ {a b c d}, corr a b → corr c d → (k a = k c ↔ l b = l d)
  answers : ∀ {a b c d}, corr a b → corr c d → (t a = t c ↔ u b = u d)
  columns : ∀ {a b c d}, corr a b → corr c d → ∀ i, (f a i = f c i ↔ g b (rename i) = g d (rename i))

variable (h : Match xs ys k l t u f g corr rename)
include h
theorem columns {a b c d} (ab : corr a b) (cd : corr c d) (s : List I) :
    observe f s a = observe f s c ↔ observe g (s.map rename) b = observe g (s.map rename) d := by
  rw [Cut.agree, Cut.agree]
  constructor
  · intro eq j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
    exact (h.columns ab cd i).mp (eq i hi)
  · intro eq i hi
    exact (h.columns ab cd i).mpr (eq _ (List.mem_map.mpr ⟨i,hi,rfl⟩))

theorem enough (s : List I) :
    Repair.enough xs k t f s ↔ Repair.enough ys l u g (s.map rename) := by
  constructor
  · intro ok b hb d hd e
    obtain ⟨a,ha,ab⟩ := h.right b hb
    obtain ⟨c,hc,cd⟩ := h.right d hd
    exact (h.answers ab cd).mp (ok a ha c hc (Prod.ext
      ((h.keys ab cd).mpr (congrArg Prod.fst e))
      ((columns h ab cd s).mpr (congrArg Prod.snd e))))
  · intro ok a ha c hc e
    obtain ⟨b,hb,ab⟩ := h.left a ha
    obtain ⟨d,hd,cd⟩ := h.left c hc
    exact (h.answers ab cd).mpr (ok b hb d hd (Prod.ext
      ((h.keys ab cd).mp (congrArg Prod.fst e))
      ((columns h ab cd s).mp (congrArg Prod.snd e))))

/-- This needs both directions. A single matching pair witnesses loss, not coverage. -/
theorem threshold (cost : A × A → Nat) (other : B × B → Nat)
    (same : ∀ {a b c d}, corr a b → corr c d → cost (a,c) = other (b,d)) (n : Nat) :
    (∃ p, Valid xs k t p ∧ cost p ≤ n) ↔ (∃ p, Valid ys l u p ∧ other p ≤ n) := by
  constructor
  · rintro ⟨⟨a,c⟩,⟨ha,hc,eq,ne⟩,bound⟩
    obtain ⟨b,hb,ab⟩ := h.left _ ha
    obtain ⟨d,hd,cd⟩ := h.left _ hc
    exact ⟨(b,d),⟨hb,hd,(h.keys ab cd).mp eq,fun e => ne ((h.answers ab cd).mpr e)⟩,
      (same ab cd) ▸ (show cost (a,c) ≤ n from bound)⟩
  · rintro ⟨⟨b,d⟩,⟨hb,hd,eq,ne⟩,bound⟩
    obtain ⟨a,ha,ab⟩ := h.right _ hb
    obtain ⟨c,hc,cd⟩ := h.right _ hd
    exact ⟨(a,c),⟨ha,hc,(h.keys ab cd).mpr eq,fun e => ne ((h.answers ab cd).mp e)⟩,
      (same ab cd).symm ▸ (show other (b,d) ≤ n from bound)⟩

theorem allBest [DecidableEq K] [DecidableEq L] [DecidableEq Y] [DecidableEq Z]
    [DecidableEq V] [DecidableEq U] (fs : List I) (gs : List J)
    (left : ∀ s ∈ menus fs, s.map rename ∈ menus gs)
    (right : ∀ r ∈ menus gs, ∃ s ∈ menus fs, s.map rename = r)
    (price : List I → Nat) (other : List J → Nat)
    (cost : ∀ s ∈ menus fs, price s = other (s.map rename)) (s : List I) (hs : s ∈ menus fs) :
    s ∈ Repair.cheapest xs k t f fs price ↔
      s.map rename ∈ Repair.cheapest ys l u g gs other := by
  rw [Repair.optimum, Repair.optimum]
  constructor
  · rintro ⟨_,good,le⟩
    refine ⟨left s hs,(enough h s).mp good,?_⟩
    intro r hr ok
    obtain ⟨z,hz,rfl⟩ := right r hr
    rw [←cost s hs,←cost z hz]
    exact le z hz ((enough h z).mpr ok)
  · rintro ⟨_,good,le⟩
    refine ⟨hs,(enough h s).mpr good,?_⟩
    intro r hr ok
    rw [cost s hs,cost r hr]
    exact le _ (left r hr) ((enough h r).mp ok)
end Transport

#print axioms Transport.columns
#print axioms Transport.enough
#print axioms Transport.threshold
#print axioms Transport.allBest
