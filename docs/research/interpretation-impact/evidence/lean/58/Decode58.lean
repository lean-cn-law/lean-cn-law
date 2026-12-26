import Std
namespace Decode58
variable {U V : Type}

structure Entry (U V : Type) where
  word : List U
  label : V
  deriving Repr

-- An independently specified complete spelling. Every entry consumes at
-- least one source symbol. The same spelling may carry several labels.
def Valid (d : List (Entry U V)) (t : List U) (path : List (Entry U V)) :=
  (∀ e ∈ path, e ∈ d ∧ e.word ≠ []) ∧ t = path.flatMap Entry.word

theorem prepend {d : List (Entry U V)} {t : List U} {p : List (Entry U V)} {e : Entry U V} :
    Valid d t (e::p) ↔ e ∈ d ∧ e.word ≠ [] ∧
      t.take e.word.length = e.word ∧ Valid d (t.drop e.word.length) p := by
  constructor
  · rintro ⟨all,rfl⟩
    obtain ⟨m,n⟩ := all e List.mem_cons_self
    rw [List.flatMap_cons,List.take_left,List.drop_left]
    exact ⟨m,n,rfl,fun a ma => all a (List.mem_cons_of_mem _ ma),rfl⟩
  · rintro ⟨m,n,front,rest,suffixEq⟩
    constructor
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|hs
      · exact ⟨m,n⟩
      · exact rest _ hs
    · rw [List.flatMap_cons,← suffixEq]
      exact (List.take_append_drop e.word.length t).symm.trans (by rw [front])

theorem bound {d : List (Entry U V)} {t : List U} {p : List (Entry U V)}
    (h : Valid d t p) : p.length ≤ t.length := by
  induction p generalizing t with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨_,ne,f,tail⟩ := prepend.mp h
    have le := ih tail
    have size := congrArg List.length f
    have pos := List.length_pos_iff.mpr ne
    rw [List.length_take] at size
    rw [List.length_drop] at le
    rw [List.length_cons]
    omega

variable [DecidableEq U]
def choices (d : List (Entry U V)) (t : List U) :=
  d.filter fun e => decide (e.word ≠ [] ∧ t.take e.word.length = e.word)
def walk (d : List (Entry U V)) : Nat → List U → List (List (Entry U V))
  | 0,t => if t = [] then [[]] else []
  | k+1,t => (if t = [] then [[]] else []) ++
      (choices d t).flatMap fun e =>
        (walk d k (t.drop e.word.length)).map (fun p => e::p)

theorem walkIff {d : List (Entry U V)} {t : List U} {p : List (Entry U V)} (n : Nat) :
    p ∈ walk d n t ↔ Valid d t p ∧ p.length ≤ n := by
  induction n generalizing p t with
  | zero =>
    cases p <;> by_cases ht : t = [] <;> simp [walk,ht,Valid]
  | succ k ih =>
    cases p with
    | nil =>
      by_cases ht : t = [] <;> simp [walk,ht,Valid,List.mem_flatMap]
    | cons h xs =>
      rw [walk,List.mem_append,prepend,List.length_cons,Nat.succ_le_succ_iff]
      have skip : h::xs ∉ (if t = [] then [[]] else []) := by split <;> simp
      simp only [skip,false_or,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨e,he,p,hp,eq⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        obtain ⟨ed,m⟩ := List.mem_filter.mp he
        obtain ⟨ne,f⟩ := of_decide_eq_true m
        obtain ⟨sub,le⟩ := ih.mp hp
        exact ⟨⟨ed,ne,f,sub⟩,le⟩
      · rintro ⟨⟨m,ne,f,sub⟩,le⟩
        exact ⟨h,List.mem_filter.mpr ⟨m,decide_eq_true ⟨ne,f⟩⟩,
          xs,ih.mpr ⟨sub,le⟩,rfl⟩

def parse (d : List (Entry U V)) (t : List U) := walk d t.length t

theorem parseIff {d : List (Entry U V)} {t : List U} {p : List (Entry U V)} :
    p ∈ parse d t ↔ Valid d t p := by
  rw [parse,walkIff]
  exact ⟨And.left,fun h => ⟨h,bound h⟩⟩

theorem labelsIff {d : List (Entry U V)} {t : List U} {l : List V} :
    l ∈ (parse d t).map (fun p => p.map Entry.label) ↔
      ∃ p, Valid d t p ∧ p.map Entry.label = l := by
  simp only [List.mem_map,parseIff]
end Decode58
#print axioms Decode58.prepend
#print axioms Decode58.bound
#print axioms Decode58.walkIff
#print axioms Decode58.parseIff
#print axioms Decode58.labelsIff
