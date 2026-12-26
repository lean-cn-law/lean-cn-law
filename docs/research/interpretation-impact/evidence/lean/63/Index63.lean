import Cards63

/-!
The dependency set of a successful, finite expansion is computed from its
recipe before seeing any outcome data. For this recipe one has a precise
revalidation test over arbitrary token corpora, including missing documents.
-/
namespace Index63
open Source63 Cards63 Tokens63
variable {D N K : Type} (b : Cards D N K)

def sites : Nat → Code D N K → List (Mark D)
  | 0,_ => []
  | _+1,.atom _ => []
  | n+1,.both x y => sites n x ++ sites n y
  | n+1,.either x y => sites n x ++ sites n y
  | n+1,.deny x => sites n x
  | n+1,.check m x => m :: sites n x
  | n+1,.ref i => match b i with
    | none => []
    | some x => sites n x

variable {b} {a : Corpus D} {f : Form K} {q : Code D N K}
theorem retain {n} (h : resolve a b n q = some f) (z : Corpus D) :
    resolve z b n q = if (sites b n q).all (checkAt z) then some f else none := by
  induction n generalizing q f with
  | zero => simp [resolve] at h
  | succ n ih =>
    cases q with
    | atom => simp [resolve] at h; simp [resolve,sites,h]
    | both x y =>
      cases hx : resolve a b n x <;> cases hy : resolve a b n y <;>
        simp [resolve,hx,hy] at h
      rw [resolve,sites,List.all_append,ih hx,ih hy,← h]
      cases (sites b n x).all (checkAt z) <;> cases (sites b n y).all (checkAt z) <;> rfl
    | either x y =>
      cases hx : resolve a b n x <;> cases hy : resolve a b n y <;>
        simp [resolve,hx,hy] at h
      rw [resolve,sites,List.all_append,ih hx,ih hy,← h]
      cases (sites b n x).all (checkAt z) <;> cases (sites b n y).all (checkAt z) <;> rfl
    | deny x =>
      cases hx : resolve a b n x <;> simp [resolve,hx] at h
      rw [resolve,sites,ih hx,← h]
      cases (sites b n x).all (checkAt z) <;> rfl
    | check m x =>
      cases hx : checkAt a m <;> simp [resolve,hx] at h
      rw [resolve,sites,List.all_cons,ih h]
      cases checkAt z m <;> cases (sites b n x).all (checkAt z) <;> rfl
    | ref i =>
      cases hx : b i <;> simp [resolve,hx] at h
      simp [resolve,sites,hx,ih h]

def consulted (r : Scheme) (g : Goal) := sites (clausesAt r) 55 (start g)

theorem precise (r g) (src : Corpus Doc) :
    extract src r g = some (formula r g) ↔ ∀ m ∈ consulted r g, Fits src m := by
  unfold extract
  rw [retain (pinned r g)]
  simp [List.all_eq_true,at_iff,consulted]

theorem missing (r g) (src : Corpus Doc) :
    extract src r g = none ↔ ∃ m ∈ consulted r g, ¬Fits src m := by
  unfold extract
  rw [retain (pinned r g)]
  change (if (consulted r g).all (checkAt src) then some (formula r g) else none) = none ↔ _
  by_cases t : (consulted r g).all (checkAt src) = true
  · rw [ite_eq_left t]
    rw [List.all_eq_true] at t
    exact ⟨by simp,fun ⟨m,l,e⟩ => (e (at_iff.mp (t m l))).elim⟩
  · rw [ite_eq_right t]
    simp only [List.all_eq_true,at_iff] at t
    refine ⟨?_,fun _ => rfl⟩
    intro _
    apply Classical.byContradiction
    exact fun a => t (fun m u => Classical.byContradiction (fun h => a ⟨m,u,h⟩))

/-- Keeping the entire token footprint but changing the untrusted book can
reverse the answer. Even an exact footprint is not a semantic oracle. -/
def negateStart (g : Goal) : Prog := .deny (start g)

theorem inversion (r : Scheme) (g : Goal) (x : Facts) :
    sites (clausesAt r) 56 (negateStart g) = consulted r g ∧
    (resolve sheet (clausesAt r) 56 (negateStart g)).map (Compile63.eval x) =
      some (!Compile63.eval x (formula r g)) := by
  have h := pinned r g
  unfold extract at h
  refine ⟨rfl,?_⟩
  change ((resolve sheet (clausesAt r) 55 (start g)).map Form.deny).map _ = _
  rw [h]
  rfl
end Index63
