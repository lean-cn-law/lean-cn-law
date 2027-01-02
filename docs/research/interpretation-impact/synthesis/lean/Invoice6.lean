import JointCost
import Engine6
/- A finite representative solver for all metadata and content checks.
   Marked colours outside the footprint never need to be enumerated. -/
namespace S6.Invoice
open Bill File Engine
abbrev Line := Item String S5Panel.Item
abbrev Attempt (k : Nat) := String × Tag String k

def affected : Line → List String
  | .content e => e.deps
  | .link i j => [i,j]
  | .split i j => [i,j]
def fee : Line → Nat
  | .content e => e.price
  | _ => 1

variable (k : Nat) (xs : List String) (bad : String → Bool) (menu : List Line)
def casesFor :=
  (xs.filter bad).flatMap fun w => (tags k (menu.flatMap affected).eraseDups).map fun g => (w,g)
def read (z : Attempt k) : Attack String String k := (z.1, Spec.mark z.2)
def against (z : Attempt k) : Line → Bool
  | .content e => guard z.2 e && !S5Panel.allows e z.1
  | .link i j => !(z.2 i == z.2 j)
  | .split i j => (z.2 i).isSome && z.2 i == z.2 j
def offer (rate : Line → Nat) :=
  S5Block.solve (casesFor k xs bad menu) (against k) rate menu

theorem flag (z : Attempt k) (x : Line) :
    against k z x = false ↔ passes k deps test (read k z) x := by
  cases x with
  | content e =>
    change (guard z.2 e && !S5Panel.allows e z.1) = false ↔
      (¬S5Panel.allows e z.1 = true → Hit deps (Spec.mark z.2) e)
    rw [Bool.and_eq_false_iff]
    constructor
    · rintro (d|a) u
      · exact Classical.byContradiction fun h => Bool.noConfusion (d.symm.trans ((guard_iff _ _).mpr h))
      · simp at a
        exact (u a).elim
    · intro h
      by_cases a : S5Panel.allows e z.1 = true
      · exact Or.inr (by simp [a])
      · exact Or.inl (Bool.eq_false_iff.mpr (fun x => (guard_iff _ _).mp x (h a)))
  | link i j =>
    change (!(z.2 i == z.2 j)) = false ↔ ∀ c, z.2 i = some c ↔ z.2 j = some c
    simp only [Bool.not_eq_false',beq_iff_eq]
    constructor
    · intro e c
      rw [e]
    · intro h
      cases u : z.2 i with
      | none =>
        cases v : z.2 j with
        | none => rfl
        | some c => have q := u.symm.trans ((h c).mpr v); contradiction
      | some c => exact ((h c).mp u).symm
  | split i j =>
    change ((z.2 i).isSome && z.2 i == z.2 j) = false ↔
      ∀ c, z.2 i = some c → ¬z.2 j = some c
    cases z.2 i with
    | none => simp
    | some c =>
      cases z.2 j with
      | none => simp
      | some d =>
        simp only [Option.isSome_some,Bool.true_and,Bool.eq_false_iff,Option.some.injEq]
        constructor
        · intro ne x h1 h2
          exact ne ((beq_iff_eq).mpr (congrArg some (h1.trans h2.symm)))
        · intro q e
          exact q d (Option.some.inj ((beq_iff_eq).mp e)) rfl

def blank : Spec String := ⟨[],[]⟩
theorem trivialPaint (f : String → Fin k → Prop) (h : Simple f) :
    blank.file.Paint f := by
  have v : blank.file.Valid Eq := by
    refine ⟨⟨Eq.refl,Eq.symm,Eq.trans⟩,?_,?_⟩
    · simp [blank,Spec.file]
    · simp [blank,Spec.file]
  refine ⟨fun _ _ _ p u => blank.file.included v p ▸ u,h,?_⟩
  simp [blank,Spec.file]

theorem sameAnswer (w : String) (f : String → Fin k → Prop) (g : Tag String k)
    (matchOn : ∀ i ∈ menu.flatMap affected, ∀ c, Spec.mark g i c ↔ f i c)
    (x : Line) (m : x ∈ menu) :
    passes k deps test (w,f) x → passes k deps test (read k (w,g)) x := by
  have a : ∀ i ∈ affected x, ∀ c, Spec.mark g i c ↔ f i c :=
    fun i u => matchOn i (List.mem_flatMap.mpr ⟨x,m,u⟩)
  cases x with
  | content e =>
    intro h n
    obtain ⟨i,c,u,l⟩ := h n
    exact ⟨i,c,u,(a i u c).mpr l⟩
  | link i j =>
    intro h c
    exact (a i (by simp [affected]) c).trans ((h c).trans (a j (by simp [affected]) c).symm)
  | split i j =>
    intro h c p q
    exact h c ((a i (by simp [affected]) c).mp p) ((a j (by simp [affected]) c).mp q)

theorem table :
    Table k deps (· ∈ xs) test (fun w => bad w = true) menu
      (casesFor k xs bad menu) (read k) (against k) := by
  refine ⟨?_,?_,fun z _ x _ => flag k z x⟩
  · intro z m
    obtain ⟨w,i,h⟩ := List.mem_flatMap.mp m
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨wd,wb⟩ := List.mem_filter.mp i
    exact ⟨wd,wb,fun _ _ _ a b => Option.some.inj (Eq.trans (Eq.symm a) b)⟩
  · rintro ⟨w,f⟩ ⟨wd,wb,simpF⟩
    obtain ⟨g,t,v⟩ := blank.represent (trivialPaint k f simpF) (menu.flatMap affected)
    have m : g ∈ tags k (menu.flatMap affected).eraseDups :=
      (List.mem_filter.mp t).1
    exact ⟨(w,g),List.mem_flatMap.mpr ⟨w,List.mem_filter.mpr ⟨wd,wb⟩,
      List.mem_map.mpr ⟨g,m,rfl⟩⟩,sameAnswer k menu w f g v⟩

theorem quote (rate : Line → Nat) (s : List Line)
    (m : permits k deps (· ∈ xs) test menu)
    (o : offer k xs bad menu rate = some s) :
    s ⊆ menu ∧ permits k deps (· ∈ xs) test s ∧
    works k deps (· ∈ xs) test (fun w => bad w = true) s ∧
    ∀ q : List Line, q ⊆ menu → Pool52.total rate q < Pool52.total rate s →
      ∃ w, live k deps (· ∈ xs) test q w ∧ bad w = true :=
  optimum _ _ _ _ _ _ _ _ _ _ _ (table k xs bad menu) m o

def inventory (b : Card) : List Line :=
  b.p.menu.map .content ++ b.spec.same.map (fun x => .link x.1 x.2) ++
  b.spec.apart.map (fun x => .split x.1 x.2)
theorem linked (b : Card) : log (inventory b) = b.spec.file := by
  unfold log Spec.file
  congr 1 <;> funext i j <;> apply propext <;>
    simp [inventory,List.mem_map]
theorem selected (b : Card) : contents (inventory b) = S5.chosen b.p.menu := by
  funext e
  apply propext
  simp [contents,inventory,S5.chosen,List.mem_map]

theorem admitted (b : Card) (ok : b.spec.sane = true) (m : (book b).live b.p.menu ≠ []) :
    permits b.p.k deps (· ∈ b.p.rows) test (inventory b) := by
  obtain ⟨w,v⟩ := ((book b).nonempty _).mp m
  have j := (correct b b.p.menu ok (fun _ x => x) w).mp (((book b).mem _ _).mpr v)
  refine ⟨w,?_⟩
  unfold live
  rw [linked,selected]
  exact j

def name : Line → String
  | .content e => e.id
  | .link i j => "=:" ++ i ++ ":" ++ j
  | .split i j => "!:" ++ i ++ ":" ++ j
def printBill (b : Card) : IO Unit := do
  if b.spec.sane && !((book b).live b.p.menu).isEmpty then
    for (tag,p) in [("support",b.p.bad.contains),("exact",(book b).outOf b.p.menu)] do
      let plan := offer b.p.k b.p.rows p (inventory b) fee
      let result := match plan with
        | none => "-"
        | some q => toString (Pool52.total fee q) ++ ":" ++ String.intercalate "," (q.map name)
      IO.println (String.intercalate "\t" [b.p.id,tag,result])
end S6.Invoice
