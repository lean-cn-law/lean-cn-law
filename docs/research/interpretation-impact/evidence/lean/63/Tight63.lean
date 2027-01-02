import Circuit63

/-!
Tighten the two-row suite so only a single underlying field changes.
The same pair is not an entitlement to skip verification after a formula,
scope, or evidence policy change.
-/
namespace Tight63
open Cards63 Concrete63 Merits63 Basis63 Boundary63
def almost (k : Fact) := if k = .once then false else linkedRow k

theorem nearTests (s) :
    Plan63.D s almost ∧ Plan63.D s linkedRow ∧ almost .once ≠ linkedRow .once ∧
    ∀ k, k ≠ .once → almost k = linkedRow k := by
  refine ⟨?_,(tests_in_domain s).2,by decide,fun k n => by simp [almost,n]⟩
  cases s <;> decide

theorem sameRow (r : Scheme) : joint almost r = joint hidden r := by
  rcases r with ⟨u,v⟩
  cases u <;> cases v <;> decide
theorem nearest {M : Scheme → Prop} {s l : Bool} (b : sub M l) :
    Basis63.all s l M ↔ full almost l M ∧ (l = true → full linkedRow l M) := by
  have e : joint almost = joint hidden := funext sameRow
  rw [compress b]
  simp only [challenge,full,May,e]

def switch (x : Facts) (r : Scheme) :=
  if x .defect then r ∈ three true .substance else r = ⟨false,.substance⟩
theorem switching :
    (∀ x, sub (switch x) true ∧ Live (switch x)) ∧
    full almost true (switch almost) ∧ full linkedRow true (switch linkedRow) ∧
    ¬full differentWay true (switch differentWay) ∧
    (∀ s, Plan63.D s differentWay) := by
  have a {x : Facts} (u : Plan63.D true x) (h : x .defect = true) :
      full x true (switch x) := by
    exact sufficient ⟨⟨.substance,by simp [switch,h,three]⟩,
      by simp [switch,h,three],by simp [switch,h,three]⟩ u.1
  refine ⟨fun x => ⟨fun _ _ => Or.inl rfl,⟨⟨false,.substance⟩,?_⟩⟩,
    a (nearTests true).1 (by decide),a (tests_in_domain true).2 (by decide),
    ?_,fun s => by cases s <;> decide⟩
  · unfold switch
    split <;> simp [three]
  · intro h
    obtain ⟨r,m,e⟩ := h (true,true) ⟨_,top true false,by decide⟩
    have ne : differentWay .defect = false := by decide
    simp [switch,ne] at m
    subst r
    have z := another_channel.2.2.1
    rw [z] at e
    contradiction

/- Even a two-reading menu is insufficient for a universal test suite
chosen BEFORE the outcome functions. -/
theorem unseen (ts : List Nat) :
    ∃ f : Nat → Bool → Bool, ¬ Cuts63.detects (fun _ => True) f (· ∈ ts) := by
  have b : ∃ n, ∀ i ∈ ts, i < n := by
    induction ts with
    | nil => exact ⟨0,by simp⟩
    | cons h t ih =>
      obtain ⟨j,o⟩ := ih
      refine ⟨h+j+1,?_⟩
      intro i v
      rcases List.mem_cons.mp v with rfl|u
      · omega
      · have := o i u
        omega
  obtain ⟨n,d⟩ := b
  let f (i : Nat) (r : Bool) := (i == n) && r
  let s : Pool63.Pool (fun _ : Bool => True) :=
    ⟨fun q => q = false,⟨false,rfl⟩,fun _ _ => trivial⟩
  have ok : ∀ t, t ∈ ts → Cuts63.pass s f t := by
    rintro t u k ⟨w,_,rfl⟩
    have ne := Nat.ne_of_lt (d t u)
    exact ⟨false,rfl,trivial,by simp [f,ne]⟩
  refine ⟨f,fun h => ?_⟩
  obtain ⟨w,a,_,e⟩ := h s ok n true ⟨true,trivial,by simp [f]⟩
  change w = false at a
  simp [a,f] at e
end Tight63
