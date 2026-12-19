import CnLaw.Kernel.Norm
import CnLaw.Kernel.Organization
import CnLaw.Kernel.Interpretation
import Partial59
import Preserve59
namespace Connect59
open CnLaw CnLaw.Organization CnLaw.Interpretation
-- Norm records: preserve identity, quotes, rates, cross-references and read flags.
def wipe (it : Item) : Item :=
  {it with rules := it.rules.map (fun r => {r with cond := [], exc := []})}
def skim (c : Coverage) := {c with items := c.items.map wipe}

theorem seen (items : List Item) :
    ((items.map wipe).filter Item.read).map (fun i => i.loc.idx) =
    (items.filter Item.read).map (fun i => i.loc.idx) := by
  induction items with
  | nil => rfl
  | cons i xs ih =>
    cases h : i.read <;> simp only [List.map_cons, List.filter_cons, show (wipe i).read = i.read from rfl,
      h, Bool.false_eq_true, ↓reduceIte, ih] <;> rfl

theorem blind (c : Coverage) : (skim c).readComplete = c.readComplete := by
  apply Bool.eq_iff_iff.mpr
  rw [Coverage.readComplete_iff,Coverage.readComplete_iff]
  change _ ∧ _ ∧ c.worded.Sublist (((c.items.map wipe).filter Item.read).map (fun i => i.loc.idx)) ↔ _
  rw [seen]
  simp [Coverage.ok,skim,List.all_eq_true,wipe]

theorem removed (c : Coverage) :
    ∀ i ∈ (skim c).items, ∀ n ∈ i.rules, n.cond = [] ∧ n.exc = [] := by
  rintro i hi r hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨rfl,rfl⟩

theorem actualGap :
    ∃ c : Coverage, c.worded ≠ [] ∧ c.readComplete = true ∧ (skim c).readComplete = true ∧
      ∃ i ∈ c.items, ∃ n ∈ i.rules, n.cond ≠ [] ∧ n.exc ≠ [] := by
  let s : Sec := {id := "S", lawId := "L", articleNo := 1, status := .inForce, subs := []}
  let n : Norm := {kind := .duty, who := "X", what := "W", quote := "T", cond := ["A"], exc := ["B"]}
  let i : Item := ⟨⟨s,"",none⟩,[n],true⟩
  let c : Coverage := ⟨s,[i],[none]⟩
  have good : c.readComplete = true := by decide +revert
  exact ⟨c,by simp [c],good,(blind c).trans good,i,by simp [c],n,by simp [i],
    by simp [n],by simp [n]⟩

-- The two attainable Boolean endpoints through the upstream three-valued operations.
def mark : Option Bool → FactStatus
  | none => .undetermined
  | some b => FactStatus.ofBool b
def edge (z : FactStatus) (b : Bool) : Bool :=
  match z with
  | .undetermined => b
  | .negated => false
  | .established => true
def signed (pol : Bool) (x : FactStatus) := if pol then x else x.not
theorem property (p : Option Bool) (b : Bool) : edge (mark p) b = p.getD b := by
  cases p with
  | none => rfl
  | some v => cases v <;> rfl
theorem disjoin (x y : FactStatus) (b : Bool) :
    edge (x.or y) b = (edge x b || edge y b) := by
  cases x <;> cases y <;> cases b <;> rfl
theorem conjoin (x y : FactStatus) (b : Bool) :
    edge (x.and y) b = (edge x b && edge y b) := by
  cases x <;> cases y <;> cases b <;> rfl
theorem choose (x : FactStatus) (pol b : Bool) :
    edge (signed pol x) b = (edge x (pol == b) == pol) := by
  cases x <;> cases b <;> cases pol <;> rfl

variable {F : Type}
def dis (p : Partial59.Evidence F) : List F → FactStatus
  | [] => .negated
  | x :: xs => (mark (p (some x))).or (dis p xs)
def target (p : Partial59.Evidence F) (pol : Bool) (xs : List F) :=
  (mark (p none)).and (signed pol (dis p xs))
theorem sectionEdge (p : Partial59.Evidence F) (pol b : Bool) (xs : List F) :
    edge (dis p xs) (pol == b) =
      xs.any (fun x => Partial59.endpt pol b p (some x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [dis,disjoin,property,ih,List.any_cons]; rfl
theorem closedForm (p : Partial59.Evidence F) (pol b : Bool) (xs : List F) :
    edge (target p pol xs) b = Reading59.branch xs pol (Partial59.endpt pol b p) := by
  rw [target,conjoin,property,choose,sectionEdge]
  rfl
theorem possible (p : Partial59.Evidence F) (pol b : Bool) (xs : List F) :
    edge (target p pol xs) b = b ↔
      ∃ e, Partial59.Fits p e ∧ Reading59.branch xs pol e = b := by
  rw [closedForm,Partial59.attained]
theorem exactWith (p : Partial59.Evidence F) (pol b : Bool) (xs : List F)
    (real : Local58.Env (Option F) → Prop) (h : real (Partial59.endpt pol b p)) :
    edge (target p pol xs) b = b ↔
      ∃ e, real e ∧ Partial59.Fits p e ∧ Reading59.branch xs pol e = b := by
  rw [closedForm,Partial59.guarded _ _ _ _ _ h]
theorem unresolved (p : Partial59.Evidence F) (pol : Bool) (xs : List F) :
    target p pol xs = .undetermined ↔
      (∀ b, ∃ e, Partial59.Fits p e ∧ Reading59.branch xs pol e = b) := by
  simp only [← possible]
  cases target p pol xs <;> decide

-- A common gate and its exception can refer to the same event.
-- The free endpoints are then not both jointly possible, even with live inputs.
theorem aliasGap :
    let p : Partial59.Evidence Nat := fun _ => none
    let feasible := fun e : Local58.Env (Option Nat) => e none = e (some 0)
    target p false [0] = .undetermined ∧
    (∃ e, feasible e ∧ Partial59.Fits p e ∧ Reading59.branch [0] false e = false) ∧
    ¬ (∃ e, feasible e ∧ Partial59.Fits p e ∧ Reading59.branch [0] false e = true) := by
  intro p feasible
  refine ⟨rfl,⟨fun _ => false,rfl,?_,rfl⟩,?_⟩
  · intro i b h
    cases h
  · rintro ⟨e,h,_,v⟩
    change e none = e (some 0) at h
    unfold Reading59.branch at v
    rw [h] at v
    cases t : e (some 0) <;> simp [t] at v

theorem wrongFlat (x y : FactStatus) :
    (x.and y).not = (x.or y).not ↔ x = y := by
  cases x <;> cases y <;> decide
theorem confirmed (x y : FactStatus) :
    (x.or y).not = (x.not.and y.not) := by
  cases x <;> cases y <;> rfl

-- A constant Boolean question at two facts still needs a stable eligible domain.
variable {C : Type}
def answer (cs : List (Candidate C)) (day : Nat) (w : C) (v : Bool) :=
  ∃ c ∈ cs, c.eligibleAt day w ∧ (c.holds w ↔ v = true)
theorem singleton (cs : List (Candidate C)) (d : Nat) (w : C) (b : Bool) :
    ConclusionAt cs d w (b = true) ↔ (∀ v, answer cs d w v ↔ v = b) := by
  classical
  constructor
  · rintro ⟨⟨c,hc,ok⟩,common⟩ v
    constructor
    · rintro ⟨x,hx,good,h⟩
      exact Bool.eq_iff_iff.mpr (h.symm.trans (common x hx good))
    · rintro rfl
      exact ⟨c,hc,ok,common c hc ok⟩
  · intro h
    obtain ⟨x,hx,gx,_⟩ := (h b).mpr rfl
    refine ⟨⟨x,hx,gx⟩,?_⟩
    intro c hc ok
    have eq : decide (c.holds w) = b :=
      (h _).mp ⟨c,hc,ok,by simp⟩
    rw [← eq]
    simp

open Surface59 Envelope59 Preserve59
abbrev Member (cs : List (Candidate C)) := {i : Candidate C // i ∈ cs}
def truth (cs : List (Candidate C)) (i : Member cs) (w : C) := i.val.holds w
theorem transfer (cs : List (Candidate C)) (d d' : Nat) (u v : C)
    (l s r : Txt) (hl : l ≠ []) (hr : r ≠ []) (m : Member cs → C → Env)
    (license : Licensed l s r m (truth cs))
    (scope : ∀ i : Member cs, i.val.eligibleAt d u ↔ i.val.eligibleAt d' v)
    (keep : ∀ i : Member cs, i.val.eligibleAt d u →
      compress l s r (m i u) = compress l s r (m i v)) :
    answer cs d u = answer cs d' v ∧
    ∀ b : Bool, ConclusionAt cs d u (b = true) ↔ ConclusionAt cs d' v (b = true) := by
  have via := (joint l s r hl hr m (truth cs) license).2.2
  have a : answer cs d u = answer cs d' v := by
    funext b
    apply propext
    constructor
    · rintro ⟨c,hc,ok,h⟩
      let i : Member cs := ⟨c,hc⟩
      have e : c.holds u = c.holds v := via i u v (keep i ok)
      exact ⟨c,hc,(scope i).mp ok,e ▸ h⟩
    · rintro ⟨c,hc,ok,h⟩
      let i : Member cs := ⟨c,hc⟩
      have g := (scope i).mpr ok
      have e : c.holds u = c.holds v := via i u v (keep i g)
      exact ⟨c,hc,g,e.symm ▸ h⟩
  refine ⟨a,?_⟩
  intro b
  rw [singleton,singleton,a]

def timed : Candidate Unit :=
  {id := "T",provisionId := "S", methods := [.literal],status := .admissibleOpen
   basis := {kind := .statutoryText, sourceTitle := "Synthetic",endDate := some 20250101}
   applies := fun _ => True, holds := fun _ => True}
theorem expiry :
    (∀ x y, timed.holds x ↔ timed.holds y) ∧
    answer [timed] 20241231 () true ∧ ¬answer [timed] 20250101 () true := by
  refine ⟨fun _ _ => Iff.rfl,⟨timed,by simp,⟨rfl,rfl,trivial⟩,by simp [timed]⟩,?_⟩
  rintro ⟨c,hc,ok,_⟩
  have e : c = timed := List.mem_singleton.mp hc
  subst c
  have bad : timed.basis.activeOn 20250101 = false := rfl
  exact Bool.false_ne_true (bad.symm.trans ok.2.1)
end Connect59
#print axioms Connect59.seen
#print axioms Connect59.blind
#print axioms Connect59.removed
#print axioms Connect59.actualGap
#print axioms Connect59.property
#print axioms Connect59.disjoin
#print axioms Connect59.conjoin
#print axioms Connect59.choose
#print axioms Connect59.sectionEdge
#print axioms Connect59.closedForm
#print axioms Connect59.possible
#print axioms Connect59.exactWith
#print axioms Connect59.unresolved
#print axioms Connect59.aliasGap
#print axioms Connect59.wrongFlat
#print axioms Connect59.confirmed
#print axioms Connect59.singleton
#print axioms Connect59.transfer
#print axioms Connect59.expiry
