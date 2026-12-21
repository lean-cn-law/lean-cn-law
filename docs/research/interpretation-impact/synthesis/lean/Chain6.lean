import Invoice6
import Scope6
/- Connect the affordable blocker to a real, possibly incomplete source
   register. A release must have a witness even in its lower completion. -/
namespace S6.Chain
open Engine File S5 Invoice Bill
variable {N J W I E : Type} (a : Trail N E J) (c : N → Prop)
    (b : S6.File I) (dep : E → I → Prop) (s u : E → Prop)
    (k : Nat) (d : W → Prop) (r : E → W → Prop) (p : W → Prop)
theorem exportResult (ok : b.OK) (sub : ∀ e, u e → s e)
    (witness : (a.observe k d r).Live s)
    (warrant : a.Warrant b dep u)
    (checked : ∀ n, a.required u n → c n)
    (answer : ∀ w, b.Possible k dep d r u w → p w) :
    a.Assured c s k d r p := by
  intro t v
  obtain ⟨w,q⟩ := witness
  have good := a.localEnough c b dep u warrant checked _ v
  refine ⟨⟨w,a.enlarge s k d r (fun _ _ _ => a.low c v) w q⟩,?_⟩
  intro x l
  exact answer x (b.transport dep u t.lost ok ((t.parents ..).mp good) k d r x
    ((t.observe k d r).restrict u sub l))

variable (t : Trail N S5Panel.Item J) (x : Card)
def allItems := chosen x.p.menu
def scope := fun w => w ∈ x.p.rows
def target := fun w => x.p.bad.contains w ≠ true

theorem content (y : List S5Panel.Item) (ok : x.spec.sane = true) (got : Engine.support x = some y)
    (life : (t.observe x.p.k (scope x) test).Live (allItems x))
    (stamp : t.Warrant x.spec.file deps (chosen y))
    (closed : ∀ n, t.required (chosen y) n → c n) :
    t.Assured c (allItems x) x.p.k (scope x) test (target x) := by
  obtain ⟨sub,ex,_⟩ := (supported x y got).2
  exact exportResult t c x.spec.file deps (allItems x) (chosen y)
    x.p.k (scope x) test (target x) (x.spec.consistent.mp ok)
    (fun _ h => sub h) life stamp closed
    (fun w h => ex w ((correct x y ok sub w).mpr h))

theorem charged (y : List Line) (ok : x.spec.sane = true)
    (m : (book x).live x.p.menu ≠ [])
    (got : offer x.p.k x.p.rows x.p.bad.contains (inventory x) fee = some y)
    (life : (t.observe x.p.k (scope x) test).Live (allItems x))
    (stamp : t.Warrant (log y) deps (contents y))
    (closed : ∀ n, t.required (contents y) n → c n) :
    t.Assured c (allItems x) x.p.k (scope x) test (target x) := by
  obtain ⟨sub,⟨_,w⟩,solves,_⟩ := quote _ _ _ _ _ _ (admitted x ok m) got
  have inc : ∀ e, contents y e → allItems x e := by
    intro e h
    change chosen x.p.menu e
    rw [← selected x]
    exact sub h
  exact exportResult t c (log y) deps (allItems x) (contents y)
    x.p.k (scope x) test (target x) w.2.1 inc life stamp closed solves

theorem full (ok : x.spec.sane = true) (w : String) :
    live x.p.k deps (scope x) test (inventory x) w ↔ w ∈ (book x).live x.p.menu := by
  unfold live
  rw [linked,selected]
  exact (correct x _ ok (fun _ z => z) w).symm

theorem exactPrice (y : List Line) (ok : x.spec.sane = true) (m : (book x).live x.p.menu ≠ [])
    (got : offer x.p.k x.p.rows ((book x).outOf x.p.menu) (inventory x) fee = some y) :
    (∀ w, live x.p.k deps (scope x) test y w ↔ w ∈ (book x).live x.p.menu) ∧
    ∀ q, q ⊆ inventory x → Pool52.total fee q < Pool52.total fee y →
      ∃ w, live x.p.k deps (scope x) test q w ∧ w ∉ (book x).live x.p.menu := by
  obtain ⟨sub,_,worksY,cheap⟩ := quote _ _ _ _ _ _ (admitted x ok m) got
  refine ⟨fun w => ⟨fun l => ?_,fun h => retained _ _ _ _ _ _ sub w
    ((full x ok w).mpr h)⟩,?_⟩
  · have u := worksY w l
    simpa [Book.outOf] using u
  · intro q o f
    obtain ⟨w,v,h⟩ := cheap q o f
    exact ⟨w,v,by simpa [Book.outOf] using h⟩
end S6.Chain
