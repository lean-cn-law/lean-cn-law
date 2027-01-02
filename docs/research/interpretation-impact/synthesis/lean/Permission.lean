import Recheck

/- A permitted view is a function of what the supporting evidence says
   about THIS claim. The proof transports costs, not the right to inspect,
   nor the validation of a source. -/
namespace S4Permit
open S4Menu S4Tree Adaptive Pool52
variable {W Q R S A B : Type} (small : W → Q → R) (large : W → Q → S)
    (hard : W → A) (easy : W → B) (xs : List W)
    (price : Q → Nat) (menu : List Q)

def permits :=
  ∀ q ∈ menu, ∀ w ∈ xs, ∀ z ∈ xs, large w q = large z q → small w q = small z q
def collapses := ∀ w ∈ xs, ∀ z ∈ xs, hard w = hard z → easy w = easy z

theorem keep (see : permits small large xs menu) (aim : collapses hard easy xs)
    (s : List Q) (m : s ⊆ menu) (focus : W → Bool)
    (ok : works small hard xs focus s) : works large easy xs focus s := by
  intro w a f z b e
  exact aim w a z b (ok w a f z b fun q i => see q (m i) w a z b (e q i))

-- Construct a decoder only on actually observable replies. Values off the
-- admitted domain are dummy and never justify a release.
theorem decode {U V : Type} (seed : W) (f : W → U) (g : W → V)
    (h : ∀ w ∈ xs, ∀ z ∈ xs, f w = f z → g w = g z) :
    ∃ k : U → V, ∀ w ∈ xs, k (f w) = g w := by
  classical
  let k := fun u => if m : ∃ w ∈ xs, f w = u then g (Classical.choose m) else g seed
  refine ⟨k,?_⟩
  intro w m
  have a : ∃ z ∈ xs, f z = f w := ⟨w,m,rfl⟩
  simp only [k,dite_eq_left a]
  exact h _ (Classical.choose_spec a).1 w m (Classical.choose_spec a).2

def convert (obs : Q → S → R) (label : A → B) : Tree Q R A → Tree Q S B
  | .stop a => .stop (label a)
  | .ask q k => .ask q (fun b => convert obs label (k (obs q b)))

theorem convertOk (obs : Q → S → R) (label : A → B)
    (eq : ∀ q ∈ menu, ∀ w ∈ xs, obs q (large w q) = small w q)
    (t : Tree Q R A) (ad : allowed menu t) :
    allowed menu (convert obs label t) ∧ ∀ w ∈ xs,
       path large w (convert obs label t) = path small w t ∧
       run large w (convert obs label t) = label (run small w t) := by
  induction t with
  | stop _ => exact ⟨trivial,fun _ _ => ⟨rfl,rfl⟩⟩
  | ask q k ih =>
    refine ⟨⟨ad.1,fun v => (ih _ (ad.2 (obs q v))).1⟩,?_⟩
    intro w m
    obtain ⟨p,r⟩ := (ih _ (ad.2 (small w q))).2 w m
    simp [convert,path,run,eq q ad.1 w m,p,r]

theorem transfer (live : ∃ w, w ∈ xs) (see : permits small large xs menu)
    (aim : collapses hard easy xs) (n : Nat) (h : wins small hard price menu xs n) :
    wins large easy price menu xs n := by
  classical
  obtain ⟨u,_⟩ := live
  have d (q : Q) : ∃ f : S → R, q ∈ menu → ∀ w ∈ xs, f (large w q) = small w q := by
    by_cases v : q ∈ menu
    · obtain ⟨k,e⟩ := decode xs u (fun w => large w q) (fun w => small w q) (see q v)
      exact ⟨k,fun _ => e⟩
    · exact ⟨fun _ => small u q,fun hi => (v hi).elim⟩
  obtain ⟨k,g⟩ := decode xs u hard easy aim
  obtain ⟨t,valid⟩ := h
  let obs := fun q => Classical.choose (d q)
  obtain ⟨a,b⟩ := convertOk small large xs menu obs k
    (fun q => Classical.choose_spec (d q)) t valid.1
  refine ⟨_,a,?_⟩
  intro w mw
  obtain ⟨p,r⟩ := b w mw
  obtain ⟨v,e⟩ := valid.2 w mw
  exact ⟨r.trans ((congrArg k v).trans (g w mw)),by rw [p]; exact e⟩

theorem recode (live : ∃ w, w ∈ xs)
    (obs : ∀ q ∈ menu, ∀ w ∈ xs, ∀ z ∈ xs, small w q = small z q ↔ large w q = large z q)
    (target : ∀ w ∈ xs, ∀ z ∈ xs, hard w = hard z ↔ easy w = easy z) (n : Nat) :
    wins small hard price menu xs n ↔ wins large easy price menu xs n := by
  exact ⟨transfer _ _ _ _ _ _ _ live (fun q i x m y p => (obs q i x m y p).mpr)
    (fun x m y p => (target x m y p).mp) n,
    transfer _ _ _ _ _ _ _ live (fun q i x m y p => (obs q i x m y p).mp)
      (fun x m y p => (target x m y p).mpr) n⟩

-- Partition equality can preserve every test cost but reverse a label.
theorem sameCostWrongLabel :
    (∀ x y : Bool, x = y ↔ (!x) = (!y)) ∧
    ¬∀ x : Bool, x = (!x) := by decide

end S4Permit
