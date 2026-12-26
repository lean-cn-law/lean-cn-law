import Tree58
import Trace58
namespace Forest58
open Tree58
variable {N F : Type} {d : Grammar N F} {x : N} {f : F}

-- A finite derivation carries its complete set of marks. Different child slots
-- may choose different derivations even at the same nonterminal.
inductive Profile (d : Grammar N F) : N → (F → Prop) → Prop where
  | make (r : Rule N F) (hr : r ∈ d) (c : Fin r.needs.length → F → Prop)
      (sub : ∀ i, Profile d (r.needs.get i) (c i)) :
      Profile d r.head (fun t => t ∈ r.marks ∨ ∃ i, c i t)

theorem forget {u : F → Prop} (p : Profile d x u) : Derives d x := by
  induction p with
  | make r m c _ ih =>
    refine .node r m ?_
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ih i

theorem remember (h : Derives d x) : ∃ u, Profile d x u := by
  induction h with
  | node r m _ ih =>
    have child (i : Fin r.needs.length) := ih _ (List.get_mem r.needs i)
    exact ⟨_, .make r m (fun i => Classical.choose (child i))
       (fun i => Classical.choose_spec (child i))⟩

def Possible (d : Grammar N F) (s : N) (f : F) :=
  ∃ u, Profile d s u ∧ u f

theorem branch {r : Rule N F} (mr : r ∈ d)
    (allP : ∀ a ∈ r.needs, Derives d a) (edge : x ∈ r.needs)
    (h : Possible d x f) : Possible d r.head f := by
  classical
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp edge
  obtain ⟨u,ok,hit⟩ := h
  have child (i : Fin r.needs.length) := remember (allP _ (List.get_mem r.needs i))
  let c := fun i => if i = j then u else Classical.choose (child i)
  have built (i) : Profile d (r.needs.get i) (c i) := by
    by_cases h : i = j
    · simpa [c,h] using ok
    · simpa [c,h] using Classical.choose_spec (child i)
  exact ⟨_,.make r mr c built,.inr ⟨j,by simpa [c] using hit⟩⟩

variable [DecidableEq N]

def pack (r : Rule N F) : Trace58.Row N F Unit := ⟨r.head,r.needs,r.marks,[]⟩
def live (d : Grammar N F) := (d.filter (ready (productive d))).map pack

theorem liveIff {e : Trace58.Row N F Unit} :
    e ∈ live d ↔ ∃ r ∈ d, (∀ a ∈ r.needs, Derives d a) ∧ pack r = e := by
  simp [live,List.mem_map,ready,exactProductive,and_assoc]

theorem occurs (h : Possible d x f) :
    ∃ z, (z,Trace58.Need.atom f) ∈ Trace58.extract (live d) x := by
  obtain ⟨u,p,hit⟩ := h
  suffices ∀ s, Trace58.Path (Trace58.arcs (live d)) s x →
      ∃ z, (z,Trace58.Need.atom f) ∈ Trace58.extract (live d) s from this x .start
  induction p with
  | make r m c sub ih =>
    intro s path
    have mem : pack r ∈ live d := by
      refine liveIff.mpr ⟨r,m,?_,rfl⟩
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      exact forget (sub i)
    rcases hit with direct | ⟨i,hi⟩
    · exact ⟨_,Trace58.exactNeeds.mpr ⟨path,pack r,mem,rfl,direct⟩⟩
    · exact ih i hi s (.step path (Trace58.arcIff.mpr
        ⟨pack r,mem,rfl,List.get_mem r.needs i⟩))

theorem above {s : N} (path : Trace58.Path (Trace58.arcs (live d)) s x)
    (h : Possible d x f) : Possible d s f := by
  induction path with
  | start => exact h
  | step prior e ih =>
    obtain ⟨z,m,eq,edge⟩ := Trace58.arcIff.mp e
    obtain ⟨r,mr,pr,rfl⟩ := liveIff.mp m
    apply ih
    rw [← eq]
    exact branch mr pr edge h

def may (d : Grammar N F) (s : N) :=
  (Trace58.extract (live d) s).filterMap fun entry =>
    match entry.2 with
    | .atom a => some a
    | _ => none

theorem mayIff : f ∈ may d x ↔ Possible d x f := by
  rw [may,List.mem_filterMap]
  constructor
  · rintro ⟨⟨z,t⟩,m,h⟩
    cases t with
    | atom a =>
      change some a = some f at h
      cases h
      obtain ⟨path,e,me,eq,hf⟩ := Trace58.exactNeeds.mp m
      obtain ⟨r,mr,pr,rfl⟩ := liveIff.mp me
      apply above path
      rw [← eq]
      have child (i : Fin r.needs.length) := remember (pr _ (List.get_mem r.needs i))
      exact ⟨_, .make r mr (fun i => Classical.choose (child i))
        (fun i => Classical.choose_spec (child i)), .inl hf⟩
    | supply | resolve => contradiction
  · intro h
    obtain ⟨z,m⟩ := occurs h
    exact ⟨_,m,rfl⟩

-- Removing all occurrences of some marks in one go tests joint necessity.
def trim (d : Grammar N F) (ban : F → Bool) :=
  d.filter fun r => r.marks.all fun a => !(ban a)

omit [DecidableEq N] in
theorem trimIff (ban : F → Bool) :
    Derives (trim d ban) x ↔ ∃ u, Profile d x u ∧ ∀ a, u a → ban a = false := by
  constructor
  · intro h
    induction h with
    | node r m _ ih =>
      have child (i : Fin r.needs.length) := ih _ (List.get_mem r.needs i)
      obtain ⟨mr,ok⟩ := List.mem_filter.mp m
      refine ⟨_,.make r mr (fun i => Classical.choose (child i))
        (fun i => (Classical.choose_spec (child i)).1),?_⟩
      rintro a (ha|⟨i,h⟩)
      · simpa using (List.all_eq_true.mp ok a ha)
      · exact (Classical.choose_spec (child i)).2 a h
  · rintro ⟨u,p,h⟩
    induction p with
    | make r m c _ ih =>
      refine .node r (List.mem_filter.mpr ⟨m, List.all_eq_true.mpr
        (fun a ha => by simp [h a (.inl ha)])⟩) ?_
      intro a ha
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      exact ih i (fun b hb => h b (.inr ⟨i,hb⟩))

def unavoidable (d : Grammar N F) (s : N) (ban : F → Bool) :=
  decide (s ∈ productive d) && decide (s ∉ productive (trim d ban))

theorem unavoidableIff (ban : F → Bool) : unavoidable d x ban = true ↔
    (∃ u, Profile d x u) ∧ ∀ u, Profile d x u → ∃ a, u a ∧ ban a = true := by
  simp only [unavoidable,Bool.and_eq_true,decide_eq_true_eq,exactProductive,trimIff]
  constructor
  · rintro ⟨ok,no⟩
    refine ⟨remember ok,fun u hu => ?_⟩
    apply Classical.byContradiction
    intro h
    exact no ⟨u,hu,fun a ha => Bool.eq_false_iff.mpr (fun tr => h ⟨a,ha,tr⟩)⟩
  · rintro ⟨⟨u,hu⟩,forced⟩
    refine ⟨forget hu,?_⟩
    rintro ⟨v,hv,fail⟩
    obtain ⟨a,av,t⟩ := forced v hv
    exact Bool.false_ne_true ((fail a av).symm.trans t)
end Forest58
#print axioms Forest58.forget
#print axioms Forest58.remember
#print axioms Forest58.branch
#print axioms Forest58.liveIff
#print axioms Forest58.occurs
#print axioms Forest58.above
#print axioms Forest58.mayIff
#print axioms Forest58.trimIff
#print axioms Forest58.unavoidableIff
