import Backward
import Link
import Independent

namespace Bridge42
open Source42 Back42 Env41 Link41 Source40 Cert40 Text31
variable {X W T K J Q : Type}
inductive Mark (X : Type) where
  | yes (x : X)
  | ban (x : X)
  | guard (x y : X)
  | defer (x : X)

def holds (t : X → Bool) : Mark X → Prop
  | .yes x => t x = true
  | .ban x => t x = false
  | .guard x y => t x = true → t y = true
  | .defer _ => True
def topF (x : X) : F X := .either (.atom x) (.neg (.atom x))
def encode : Mark X → F X
  | .yes x => .atom x
  | .ban x => .neg (.atom x)
  | .guard x y => entails (.atom x) (.atom y)
  | .defer x => topF x
def groupF (x : X) : List (Mark X) → F X
  | [] => topF x
  | a :: as => both (encode a) (groupF x as)
def build (x : X) : List (List (Mark X)) → F X
  | [] => .neg (topF x)
  | g :: gs => .either (groupF x g) (build x gs)
def accepts (t : X → Bool) (gs : List (List (Mark X))) :=
  ∃ g ∈ gs, ∀ j ∈ g, holds t j

theorem topOk (t : X → Bool) (x : X) : eval t (topF x) = true := by
  simp only [topF,eval]; cases t x <;> rfl
theorem localOk (t : X → Bool) (m : Mark X) :
    eval t (encode m) = true ↔ holds t m := by
  cases m with
  | yes x => rfl
  | ban x => simp [eval,encode,holds]
  | guard x y =>
    simp only [encode,holds,entails,eval]
    cases t x <;> cases t y <;> decide
  | defer x => simp [encode,holds,topOk]
theorem groupOk (t : X → Bool) (x : X) (g : List (Mark X)) :
    eval t (groupF x g) = true ↔ ∀ j ∈ g, holds t j := by
  induction g with
  | nil => simp [groupF,topOk]
  | cons a g ih => simp only [groupF,conjunction,Bool.and_eq_true,localOk,ih,List.forall_mem_cons]
theorem generated (t : X → Bool) (x : X) (gs : List (List (Mark X))) :
    eval t (build x gs) = true ↔ accepts t gs := by
  unfold accepts
  induction gs with
  | nil => simp [build,eval,topOk]
  | cons a gs ih =>
    simp only [build,eval,Bool.or_eq_true,groupOk,ih]
    constructor
    · rintro (ha|⟨g,m,h⟩)
      · exact ⟨a,.head _,ha⟩
      · exact ⟨g,.tail _ m,h⟩
    · rintro ⟨g,m,h⟩
      rcases List.mem_cons.mp m with e|k
      · exact .inl (e ▸ h)
      · exact .inr ⟨g,k,h⟩

theorem survives (anchor : X) (gs : List (List (Mark X))) :
    feasible (book (build anchor gs)) ↔ ∃ t, accepts t gs := by
  simp only [consistent, generated]
theorem checkOnly [DecidableEq X] (anchor : X) (gs : List (List (Mark X))) (r : X → Prop) :
    (∀ x, ¬r x → can (both (build anchor gs) (.atom x)) true = false) ↔
      ∀ t, accepts t gs → ∀ x, t x = true → r x := by
  rw [← onlyMissing,precise]
  simp only [generated]

theorem integrated [DecidableEq (W × Head)] (p : Panel X Q) (law : W → Prop) (code : W → X)
    (target : W → Head → Prop) (d : X → Front T K J)
    (facts : W → J → Prop) (bits : X → J → Bool)
    (e : Evidence p law code)
    (atom : ∀ w, law w → ∀ j, bits (code w) j = true ↔ facts w j)
    (anchor : W × Head) (gs : List (List (Mark (W × Head))))
    (ext : W × Head → Bool)
    (faithful : ∀ x, scope law target x → ext x = true)
    (joint : accepts ext gs)
    (audit : ∀ x, ¬report code d facts x →
        can (both (build anchor gs) (.atom x)) true = false)
    (licensed : ∀ w a, law w → code w ∈ p.seed →
      reading (d (code w)) (facts w) a → target w a)
    (done : pending (emit (fun x => result (d x) (bits x)) p.seed)
      (emit (fun x => result (d x) (bits x)) (hi p)) = []) :
    ∀ a, (∃ w, law w ∧ target w a) ↔ a ∈ emit (fun x => result (d x) (bits x)) p.seed :=
  endToEnd p law code target d facts bits e atom
    (fun w a l h => (checkOnly anchor gs _).mp audit ext joint (w,a) (faithful _ ⟨l,h⟩))
    licensed done

theorem cannotPool :
    let gs : List (List (Mark Bool)) := [[.yes false,.yes true],[.ban false,.ban true]]
    (∀ x : Bool, ∃ t, accepts t gs ∧ t x = x) ∧ ¬ accepts id gs := by
  dsimp only
  constructor
  · intro x
    cases x
    · exact ⟨fun _ => false,by simp [accepts,holds],rfl⟩
    · exact ⟨fun _ => true,by simp [accepts,holds],rfl⟩
  · simp [accepts,holds]

theorem unsupportedBan :
    let reads : List (List (Mark Bool)) := [[.yes true,.defer false]]
    let stronger : List (List (Mark Bool)) := [[.yes true,.ban false]]
    (∃ t, accepts t reads ∧ t false = true) ∧
    (∃ t, accepts t reads ∧ t false = false) ∧
    ¬uniform (book (build true reads)) (reports (· = true)) ∧
    uniform (book (build true stronger)) (reports (· = true)) := by
  dsimp only
  refine ⟨⟨fun _ => true,by simp [accepts,holds],rfl⟩,
    ⟨id,by simp [accepts,holds],rfl⟩,?_,?_⟩
  · intro h
    exact Bool.false_ne_true ((precise _ _).mp h (fun _ => true)
      ((generated _ _ _).mpr (by simp [accepts,holds])) false rfl)
  · apply (precise _ _).mpr
    intro t h x e
    have a := (generated _ _ _).mp h
    simp [accepts,holds] at a
    cases x
    · exact (Bool.false_ne_true (a.2.symm.trans e)).elim
    · rfl
end Bridge42

#print axioms Bridge42.topOk
#print axioms Bridge42.localOk
#print axioms Bridge42.groupOk
#print axioms Bridge42.generated
#print axioms Bridge42.survives
#print axioms Bridge42.checkOnly
#print axioms Bridge42.integrated
#print axioms Bridge42.cannotPool
#print axioms Bridge42.unsupportedBan
