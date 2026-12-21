import Together
import Four

/- Joint constraints can be evidence in their own right. How much does
   the plan cost when its shortcut first has to be justified? -/
namespace S4Premise
open S4Menu S4Tree Pool52
variable {W Q R G A : Type} (read : W → Q → R) (out : W → A)
    (price : Q → Nat) (menu : List Q) (xs : List W)
    (gate : W → G) (charge : Nat) (focus : W → Bool)

def view (x : W) : Option Q → Sum G R
  | none => .inl (gate x)
  | some q => .inr (read x q)
def tariff : Option Q → Nat
  | none => charge
  | some q => price q
def catalog := none :: menu.map some
def inside (s : List Q) :=
  ∀ x ∈ xs, focus x = true → ∀ y ∈ xs, gate x = gate y →
      sameOn read s x y → out x = out y

theorem strips (s : List (Option Q)) (m : s ⊆ catalog menu) :
    s.filterMap id ⊆ menu ∧
    total price (s.filterMap id) ≤ total (tariff price charge) s ∧
    (none ∈ s → charge + total price (s.filterMap id) ≤ total (tariff price charge) s) := by
  constructor
  · intro q e
    obtain ⟨v,h,rfl⟩ := List.mem_filterMap.mp e
    simpa [catalog] using m h
  · clear m
    induction s with
    | nil => simp [total]
    | cons o s ih =>
      cases o with
      | none =>
        simp only [List.filterMap_cons,id,total,tariff]
        exact ⟨Nat.le_trans ih.1 (Nat.le_add_left _ _),fun _ => Nat.add_le_add_left ih.1 _⟩
      | some q =>
        simp only [List.filterMap_cons,id,total,tariff]
        refine ⟨Nat.add_le_add_left ih.1 _,fun a => ?_⟩
        have h := ih.2 ((List.mem_cons.mp a).resolve_left (by simp))
        omega

theorem liftFee (s : List Q) :
    total (tariff price charge) (s.map some) = total price s := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,total,tariff,ih]

theorem liftMenu {s : List Q} (m : s ⊆ menu) : s.map some ⊆ catalog menu := by
  intro o e
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp e
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,m h,rfl⟩)

theorem liftRead (x y : W) (s : List Q)
    (a : sameOn (view read gate) (s.map some) x y) : sameOn read s x y := by
  intro q i
  exact Sum.inr.inj (a (some q) (List.mem_map.mpr ⟨q,i,rfl⟩))

-- Exact threshold for any budget. Fixed checking and hindsight certificates
-- are obtained by changing focus. The same remaining files have to cover
-- ALL branches in focus. No free disclosure of the gate outcome.
theorem affordable (n : Nat) :
    (∃ t : List (Option Q), t ⊆ catalog menu ∧
      works (view read gate) out xs focus t ∧ total (tariff price charge) t ≤ n) ↔
    (∃ s : List Q, s ⊆ menu ∧ works read out xs focus s ∧ total price s ≤ n) ∨
    (∃ s : List Q, s ⊆ menu ∧ inside read out xs gate focus s ∧
       charge + total price s ≤ n) := by
  constructor
  · rintro ⟨t,m,h,b⟩
    obtain ⟨u,v,k⟩ := strips price menu charge t m
    by_cases c : none ∈ t
    · refine .inr ⟨_,u,?_,Nat.le_trans (k c) b⟩
      intro x dx f y dy e a
      apply h x dx f y dy
      intro q iq
      cases q with
      | none => exact congrArg Sum.inl e
      | some q => exact congrArg Sum.inr (a q (List.mem_filterMap.mpr ⟨_,iq,rfl⟩))
    · refine .inl ⟨_,u,?_,Nat.le_trans v b⟩
      intro x dx f y dy a
      apply h x dx f y dy
      intro q iq
      cases q with
      | none => exact (c iq).elim
      | some q => exact congrArg Sum.inr (a q (List.mem_filterMap.mpr ⟨_,iq,rfl⟩))
  · rintro (⟨s,m,g,b⟩ | ⟨s,m,g,b⟩)
    · refine ⟨s.map some,liftMenu menu m,?_,by rwa [liftFee]⟩
      exact fun x dx f y dy e => g x dx f y dy (liftRead read gate x y s e)
    · refine ⟨none::s.map some,?_,?_,by rwa [total,tariff,liftFee]⟩
      · intro q k
        exact (List.mem_cons.mp k).elim (fun e => e.symm ▸ List.mem_cons_self)
          (fun i => liftMenu menu m i)
      · intro x dx f y dy same
        exact g x dx f y dy (Sum.inl.inj (same none List.mem_cons_self))
          (liftRead read gate x y s fun q mq => same q (List.mem_cons_of_mem _ mq))

-- The two frontiers need not have the same optimal plans.
theorem breakEven (n : Nat) (u v : List Q)
    (o : costed read out price menu xs focus u)
    (sub : v ⊆ menu) (i : inside read out xs gate focus v)
    (lo : ∀ s : List Q, s ⊆ menu → inside read out xs gate focus s →
        total price v ≤ total price s) :
    (∃ t : List (Option Q), t ⊆ catalog menu ∧
      works (view read gate) out xs focus t ∧ total (tariff price charge) t ≤ n) ↔
     min (total price u) (charge + total price v) ≤ n := by
  rw [affordable]
  constructor
  · rintro (⟨s,m,g,b⟩|⟨s,m,g,b⟩)
    · have h := o.2.2 s m g
      omega
    · have h := lo s m g
      omega
  · intro h
    by_cases a : total price u ≤ n
    · exact .inl ⟨u,o.1,o.2.1,a⟩
    · exact .inr ⟨v,sub,i,by omega⟩

def samePair (p : Bool × Bool) := p.1 == p.2
def fileFee (q : Bool) : Nat := if q then 2 else 1
def priced (k : Nat) :=
  select (view S4Walk.file samePair) S4Walk.enough (tariff fileFee k)
    (catalog [false,true]) S4GZ.rows (fun _ => true)
theorem priceOfPremise :
    priced 0 = some [none,some false] ∧ priced 1 = some [none,some false] ∧
    priced 3 = some [some false,some true] := by decide

-- A prefix can have a compatible row while the actual input is outside.
def quick : Adaptive.Tree Bool Bool Bool := .ask false (fun b => .stop b)
theorem admittedPathOutside :
    good S4Walk.file S4Walk.enough fileFee [false,true] S4Walk.pair 1 quick ∧
    (false,true) ∉ S4Walk.pair ∧
    S4Reuse.accept S4Walk.file S4Walk.pair quick (S4Walk.file (false,true)) = some false ∧
    S4Walk.enough (false,true) = true := by
  refine ⟨⟨⟨by decide,fun _ => trivial⟩,?_⟩,by decide,by decide,by decide⟩
  intro w m
  simp [S4Walk.pair] at m
  rcases m with rfl|rfl <;> decide

theorem oldFreeBatch :
    let prior := S4Four.valid .bc
    S3Port.batchFor S4Four.port prior [2] [1,3,4] ∧
     ∀ s, S3Port.batchFor S4Four.port prior [2] s → [1,3,4] ⊆ s ∧ 3 ≤ s.length := by
  have v := S3Port.batch_minimum S4Four.port (S4Four.valid .bc) [2] (by decide)
  rw [S4Four.independent.1] at v
  exact v

end S4Premise
