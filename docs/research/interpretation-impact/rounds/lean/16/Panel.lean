namespace Panel16
open Bracket
variable {R Q A : Type}
def agrees (f : R → Q → A) (scope : Q → Prop) (r s : R) :=
  ∀ q, scope q → f r q = f s q
def distinguishes (f : R → Q → A) (r : R) (known : List R) (tests : List Q) :=
  ∀ s ∈ known, ∃ q ∈ tests, f r q ≠ f s q

-- Each alternative must answer the whole panel with one reading.
theorem finitePanel (f : R → Q → A) (scope : Q → Prop) (r : R) (known : List R) :
    (¬ ∃ s ∈ known, agrees f scope r s) ↔
      ∃ tests : List Q, tests.length ≤ known.length ∧
        (∀ q ∈ tests, scope q) ∧ distinguishes f r known tests := by
  constructor
  · induction known with
    | nil =>
      intro _
      exact ⟨[], by simp, by simp, by simp [distinguishes]⟩
    | cons h t ih =>
      intro miss
      have ne : ∃ q, scope q ∧ f r q ≠ f h q := by
        apply Classical.byContradiction
        intro none
        exact miss ⟨h,by simp,fun q v => Classical.byContradiction
          (fun e => none ⟨q,v,e⟩)⟩
      obtain ⟨q,v,e⟩ := ne
      obtain ⟨qs,ll,good,apart⟩ := ih (fun ⟨s,a,b⟩ => miss ⟨s,by simp [a],b⟩)
      refine ⟨q::qs, by simpa using ll, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | m
        · exact v
        · exact good w m
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | m
        · exact ⟨q,by simp,e⟩
        · obtain ⟨w,z,eq⟩ := apart s m
          exact ⟨w,by simp [z],eq⟩
  · rintro ⟨ts,_,inScope,out⟩ ⟨s,m,k⟩
    obtain ⟨q,u,ne⟩ := out s m
    exact ne (k q (inScope q u))

-- Sharp in the worst case. Each old alternative differs at one unique allowed probe.
def spike (r : Option Nat) (q : Nat) := decide (r = some q)
theorem sharp (xs ts : List Nat)
    (h : distinguishes spike none (xs.map some) ts) :
    ∀ x ∈ xs, x ∈ ts := by
  intro x hx
  obtain ⟨q,m,w⟩ := h (some x) (by exact List.mem_map.mpr ⟨x,hx,rfl⟩)
  have ex : x = q := by
    apply Classical.byContradiction
    intro ne
    simp [spike,ne] at w
  exact ex.symm ▸ m

-- Equality of observable images characterizes all subsets exactly iff observation separates.
theorem coverageIff (p : R → Prop) (f : R → A) :
    (∀ d : R → Prop, sub d p → (∀ y, seen f d y ↔ seen f p y) → sub p d) ↔
    (∀ r s, p r → p s → f r = f s → r = s) := by
  constructor
  · intro test r s hr hs eq
    by_cases h : r = s
    · exact h
    · let d := fun z => p z ∧ z ≠ r
      have ok : sub d p := fun _ hz => hz.1
      have cover : ∀ y, seen f d y ↔ seen f p y := by
        intro y
        refine ⟨imageMono ok f y,?_⟩
        rintro ⟨w,hw,rfl⟩
        by_cases fEq : w = r
        · exact ⟨s,⟨hs,Ne.symm h⟩,eq.symm.trans (congrArg f fEq.symm)⟩
        · exact ⟨w,⟨hw,fEq⟩,rfl⟩
      exact False.elim ((test d ok cover r hr).2 rfl)
  · intro sep d ok cover r hr
    obtain ⟨s,ds,h⟩ := (cover (f r)).mpr ⟨r,hr,rfl⟩
    exact (sep s r (ok _ ds) hr h) ▸ ds

-- Finite samples cannot certify unrestricted readings on an unbounded fact space.
theorem unseen (ts : List Nat) :
    ∃ r : Option Nat, (∀ q ∈ ts, spike none q = spike r q) ∧
      ∃ q, spike none q ≠ spike r q := by
  let k := ts.sum + 1
  refine ⟨some k, ?_, k, by simp [spike]⟩
  intro q hq
  have b : q ≤ ts.sum := by
    clear k
    induction ts with
    | nil => simp at hq
    | cons a t ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp hq with rfl | m
      · omega
      · have := ih m
        omega
  have ne : k ≠ q := by unfold k; omega
  simp [spike,ne]
end Panel16

#print axioms Panel16.finitePanel
#print axioms Panel16.sharp
#print axioms Panel16.coverageIff
#print axioms Panel16.unseen
