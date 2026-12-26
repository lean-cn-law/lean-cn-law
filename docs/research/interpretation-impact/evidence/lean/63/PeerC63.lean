import Std
namespace PeerC63

variable {W A : Type} (o : W → A → Prop) (p : W → Prop)

def Holds (c : List A) (x : W) : Prop := ∀ a ∈ c, o x a
def Fires (d : List (List A)) (x : W) : Prop := ∃ c ∈ d, Holds o c x
def Gen : Prop := ∃ d, ∀ x, p x ↔ Fires o d x
def Below (s : List A) (x y : W) : Prop :=
  ∀ a ∈ s, o x a → o y a

def subs : List A → List (List A)
  | [] => [[]]
  | a :: s => subs s ++ (subs s).map (fun c => a :: c)

theorem traceClause (s : List A) (x : W) :
    ∃ c ∈ subs s, ∀ b, b ∈ c ↔ b ∈ s ∧ o x b := by
  induction s with
  | nil => exact ⟨[], by simp [subs], by simp⟩
  | cons a s ih =>
    obtain ⟨c, hc, he⟩ := ih
    rw [subs]
    by_cases h : o x a
    · refine ⟨a :: c, List.mem_append.mpr (.inr ?_), ?_⟩
      · exact List.mem_map.mpr ⟨c, hc, rfl⟩
      · intro b
        by_cases e : b = a
        · subst b
          simp [h]
        · simp [e, he]
    · refine ⟨c, List.mem_append.mpr (.inl hc), ?_⟩
      intro b
      by_cases e : b = a
      · subst b
        simp [he, h]
      · simp [e, he]

theorem criterion :
    Gen o p ↔ ∃ s, ∀ x y, p x → Below o s x y → p y := by
  classical
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d.flatten, ?_⟩
    intro x y hx hxy
    obtain ⟨c, hc, h⟩ := (hd x).mp hx
    exact (hd y).mpr ⟨c, hc, fun a ha =>
      hxy a (List.mem_flatten.mpr ⟨c, hc, ha⟩) (h a ha)⟩
  · rintro ⟨s, hs⟩
    let safe := fun c : List A => ∀ y, Holds o c y → p y
    refine ⟨(subs s).filter (fun c => decide (safe c)), ?_⟩
    intro x
    constructor
    · intro hx
      obtain ⟨c, hc, he⟩ := traceClause o s x
      have g : safe c := by
        intro y h
        exact hs x y hx (fun a ha hxa => h a ((he a).mpr ⟨ha, hxa⟩))
      exact ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true g⟩,
        fun a ha => ((he a).mp ha).2⟩
    · rintro ⟨c, hc, h⟩
      have g : safe c := of_decide_eq_true (List.mem_filter.mp hc).2
      exact g x h

theorem freshAtom (s : List Nat) : ∃ n, n ∉ s := by
  suffices ∃ n, ∀ i ∈ s, i < n by
    obtain ⟨n, h⟩ := this
    exact ⟨n, fun hn => Nat.lt_irrefl n (h n hn)⟩
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨n, h⟩ := ih
    refine ⟨a + n + 1, ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi'
    · omega
    · have hlt := h i hi'
      omega

def bit (x : Nat → Prop) (i : Nat) : Prop := x i

theorem noAbsent : ¬ Gen bit (fun x => ¬ x 0) := by
  intro g
  obtain ⟨s, hs⟩ := (criterion _ _).mp g
  exact hs (fun _ => False) (fun _ => True) (fun h => h)
    (fun _ _ _ => True.intro) True.intro

theorem noAny : ¬ Gen bit (fun x => ∃ i, x i) := by
  intro g
  obtain ⟨s, hs⟩ := (criterion _ _).mp g
  obtain ⟨n, hn⟩ := freshAtom s
  have b : Below bit s (fun i => i = n) (fun _ => False) := by
    intro i hi e
    change i = n at e
    exact hn (e ▸ hi)
  obtain ⟨_, hf⟩ := hs (fun i => i = n) (fun _ => False) ⟨n, rfl⟩ b
  exact hf

theorem noAll : ¬ Gen bit (fun x => ∀ i, x i) := by
  intro g
  obtain ⟨s, hs⟩ := (criterion _ _).mp g
  obtain ⟨n, hn⟩ := freshAtom s
  exact hn (hs (fun _ => True) (fun i => i ∈ s)
    (fun _ => True.intro) (fun _ hi _ => hi) n)

end PeerC63
