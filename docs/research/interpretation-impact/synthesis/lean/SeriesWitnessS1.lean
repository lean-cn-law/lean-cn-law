import Distance

namespace S1Witness
open S1Future S1Distance

section Lower
variable {A : Type} [DecidableEq A]

def absent (x : A → Bool) (a : A) (p : List A) :=
  p.filter (fun b => decide (b ≠ a) && !(x b))

-- Each potential winning plan needs n distinct new cells. If there is a
-- compatible alternative for which every outside cell was already active,
-- one such cell must also be switched off. None is among the n new cells.
theorem extra_blocker (ps : List (List A)) (x : A → Bool) (a : A) (n : Nat)
    (bounds : ∀ p ∈ ps, a ∈ p →
      (absent x a p).Nodup ∧ (absent x a p).length = n ∧
      ∃ q ∈ ps, a ∉ q ∧ ∀ b ∈ q, b ∉ p → x b = true)
    (xs : List A) (ok : separates ps x a xs) : n + 1 ≤ xs.length := by
  obtain ⟨p,hp,ha,fill,block⟩ := (separate_iff _ _ _ _).mp ok
  obtain ⟨nd,len,q,hq,out,active⟩ := bounds p hp ha
  obtain ⟨b,hb,off,why⟩ := block q hq out
  have paid : b ∈ xs := by
    rcases why with h|h
    · have impossible := (active b hb off).symm.trans h
      cases impossible
    · exact h
  have free : b ∉ absent x a p := fun h => off (List.mem_filter.mp h).1
  have uniq : (b :: absent x a p).Nodup := List.nodup_cons.mpr ⟨free,nd⟩
  have sub : (b :: absent x a p) ⊆ xs := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact paid
    · simp [absent] at hw
      rcases fill w hw.1 hw.2.1 with h|h
      · have impossible := hw.2.2.symm.trans h
        cases impossible
      · exact h
  simpa only [List.length_cons,len] using uniq.length_le_of_subset sub
end Lower

-- Product order A1, B1, C1, C2, D1. Within each product: items 4,5,6.
-- Two configurations C1, C2 of a single brand cannot be counted twice.
def plans : List (List Nat) :=
  [[0,1,2,3,4,5,6,7,8], [0,1,2,3,4,5,9,10,11], [0,1,2,3,4,5,12,13,14],
   [0,1,2,6,7,8,12,13,14], [0,1,2,9,10,11,12,13,14],
   [3,4,5,6,7,8,12,13,14], [3,4,5,9,10,11,12,13,14]]

def shared (b : Nat) : Bool := [9,10,11].contains b
def nine : List Nat := [11,8,7,5,4,3,2,1,0]

theorem lower9 (xs : List Nat) (ok : separates plans shared 6 xs) : 9 ≤ xs.length := by
  refine extra_blocker plans shared 6 8 ?_ xs ok
  decide +kernel

theorem upper9 : nine.length = 9 ∧ separates plans shared 6 nine := by
  let t (b : Nat) := if b ∈ nine then decide (b ≠ 11) else shared b
  refine ⟨rfl,t,fun b _ out => by simp [t,out],?_,?_⟩
  · exact ⟨[0,1,2,3,4,5,6,7,8],by decide,by decide +kernel⟩
  · unfold accepted
    decide +kernel

def initial (b : Nat) : Bool := [0,1,2,3,4,5,6,10,14].contains b
def second (b : Nat) : Bool := [0,1,2,3,4,5,6,10,11,14].contains b
def whole (s : Nat → Bool) : List Nat :=
  [0,1,2,3,4].filter (fun i => [0,1,2].all (fun k => s (3*i+k)))
def req (s : Nat → Bool) :=
  (S1Cost.select s plans).map (fun p => (S1Cost.gap s p).length)
def next (s : Nat → Bool) : Nat → Bool := fun a => if a = 9 then true else s a

theorem incomplete :
    whole initial = [0,1] ∧ whole initial = whole second ∧
    req initial = some 2 ∧ req second = some 1 ∧
    ¬ accepted plans (next initial) ∧ accepted plans (next second) := by
  unfold accepted
  decide +kernel

theorem whole_unsafe : ¬ safe plans whole := by
  intro good
  let e : Nat → Option Bool := fun b => if b = 9 then some true else none
  have h := good initial second incomplete.2.1 e
  have he : ∀ s, patch e s = next s := by
    intro s
    funext a
    by_cases eq : a = 9 <;> simp [e,patch,next,eq]
  rw [he,he] at h
  exact incomplete.2.2.2.2.1 (h.mpr incomplete.2.2.2.2.2)

theorem anti_plans : anti plans := by
  unfold anti
  decide +kernel
end S1Witness
