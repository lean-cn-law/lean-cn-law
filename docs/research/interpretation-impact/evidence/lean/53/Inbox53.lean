import Packet53
namespace Inbox53
variable {J X E : Type} (flow : J → X → List (E × X))
/-- Canonical order comes from a scoped intake register. Each scheduled slot
takes one event. Use an explicit no-op to represent a slot without a change. -/
def path (h : J → E) : List J → X → X → Prop
  | [], s, y => s = y
  | j::js, s, y => ∃ t, (h j,t) ∈ flow j s ∧ path h js t y

theorem congruent (h k : J → E) (js : List J) (a b : X)
    (same : ∀ j ∈ js, h j = k j) (p : path flow h js a b) :
    path flow k js a b := by
  induction js generalizing a with
  | nil => exact p
  | cons j js ih =>
    obtain ⟨t,m,w⟩ := p
    rw [same _ List.mem_cons_self] at m
    exact ⟨t,m,ih _ (fun i z => same _ (List.mem_cons_of_mem _ z)) w⟩

abbrev Batch (J E : Type) := List (J × E)
def respects (r : Batch J E) (h : J → E) := ∀ p ∈ r, h p.1 = p.2
def fits (js : List J) (r : Batch J E) := ∀ p ∈ r, p.1 ∈ js
def consistent (js : List J) (init : List X) (r : Batch J E) (y : X) :=
  js.Nodup ∧ fits js r ∧ ∃ x ∈ init, ∃ h, respects r h ∧ path flow h js x y

theorem refineRows (js : List J) (init : List X) (r t : Batch J E)
    (more : r ⊆ t) (y : X) (old : consistent flow js init t y) :
    consistent flow js init r y := by
  obtain ⟨d,f,x,m,h,z,p⟩ := old
  exact ⟨d,fun a b => f a (more b),x,m,h,fun a b => z a (more b),p⟩

theorem reorder (js : List J) (init : List X) (r t : Batch J E)
    (eq : ∀ p, p ∈ r ↔ p ∈ t) (y : X) :
    consistent flow js init r y ↔ consistent flow js init t y :=
  ⟨refineRows flow js init t r (fun {_} m => (eq _).mpr m) y,
   refineRows flow js init r t (fun {_} m => (eq _).mp m) y⟩

theorem conflicting (js : List J) (init : List X) (r : Batch J E)
    (i : J) (a b : E) (ma : (i,a) ∈ r) (mb : (i,b) ∈ r) (ne : a ≠ b) :
    ¬ ∃ y, consistent flow js init r y := by
  rintro ⟨_,_,_,_,_,_,z,_⟩
  exact ne ((z _ ma).symm.trans (z _ mb))

variable [DecidableEq J] [DecidableEq E] [DecidableEq X] (r : Batch J E)
def matchAt (j : J) (a : E) : Bool := r.all fun p => decide (p.1 = j → p.2 = a)
def step (xs : List X) (j : J) : List X :=
  (xs.flatMap fun s => ((flow j s).filter fun z => matchAt r j z.1).map Prod.snd).eraseDups

theorem next (xs : List X) (j : J) (t : X) :
    t ∈ step flow r xs j ↔ ∃ x ∈ xs, ∃ e, (e,t) ∈ flow j x ∧ matchAt r j e = true := by
  simp [step,List.mem_flatMap,List.mem_map,List.mem_filter]

def localOK (h : J → E) (js : List J) := ∀ i ∈ js, matchAt r i (h i) = true
omit [DecidableEq X] in
theorem localAll (js : List J) (ok : fits js r) (h : J → E) :
    localOK r h js ↔ respects r h := by
  simp only [localOK,matchAt,List.all_eq_true,decide_eq_true_eq,respects]
  constructor
  · intro l p m
    exact (l _ (ok p m) p m rfl).symm
  · intro u j _ p m e
    rw [← e,u p m]

/-- Every surviving endpoint has ONE admissible assignment for all slots.
The state must retain everything on which the next transition depends. -/
theorem reachable (dummy : E) (js : List J) (nd : js.Nodup) (xs : List X) (y : X) :
    y ∈ js.foldl (step flow r) xs ↔
      ∃ x ∈ xs, ∃ h, localOK r h js ∧ path flow h js x y := by
  induction js generalizing xs with
  | nil =>
    constructor
    · exact fun m => ⟨y,m,fun _ => dummy,by simp [localOK],rfl⟩
    · rintro ⟨x,m,_,_,e⟩
      change x = y at e
      exact e ▸ m
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.foldl_cons,ih tail]
    constructor
    · rintro ⟨t,m,h,z,p⟩
      obtain ⟨x,mx,e,mv,mr⟩ := (next flow r xs j t).mp m
      let k := fun i => if i = j then e else h i
      have atj : k j = e := by simp [k]
      have rest (i : J) (mi : i ∈ js) : h i = k i := by
        have ne : i ≠ j := by rintro rfl; exact fresh mi
        simp [k,ne]
      refine ⟨x,mx,k,?_,t,by rwa [atj],congruent flow h k js _ _ rest p⟩
      intro i mi
      rcases List.mem_cons.mp mi with rfl|mj
      · rwa [atj]
      · rw [← rest _ mj]
        exact z _ mj
    · rintro ⟨x,m,h,z,t,w,p⟩
      exact ⟨t,(next flow r xs j t).mpr ⟨x,m,_,w,z _ List.mem_cons_self⟩,h,
        fun i mm => z _ (List.mem_cons_of_mem _ mm),p⟩

def solve (js : List J) (xs : List X) :=
  if js.Nodup ∧ (r.all fun p => decide (p.1 ∈ js)) = true then
    js.foldl (step flow r) xs
  else []

theorem exact (dummy : E) (js : List J) (xs : List X) (y : X) :
    y ∈ solve flow r js xs ↔ consistent flow js xs r y := by
  simp only [consistent,solve,List.all_eq_true,decide_eq_true_eq,fits]
  split
  · rename_i h
    rw [reachable flow r dummy _ h.1]
    simp only [localAll r js h.2, h.1,true_and]
    exact ⟨fun q => ⟨h.2,q⟩,fun q => q.2⟩
  · rename_i h
    simp only [List.not_mem_nil,false_iff]
    exact fun m => h ⟨m.1,m.2.1⟩
end Inbox53

#print axioms Inbox53.congruent
#print axioms Inbox53.refineRows
#print axioms Inbox53.reorder
#print axioms Inbox53.conflicting
#print axioms Inbox53.next
#print axioms Inbox53.localAll
#print axioms Inbox53.reachable
#print axioms Inbox53.exact
