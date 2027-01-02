namespace Lex31
open Text31 Feed31
variable {T A : Type}
structure Token (T : Type) where
  first : Char
  rest : List Char
  sense : T
  deriving DecidableEq, Repr
def chars (t : Token T) := t.first :: t.rest
def render : List (Token T) → List Char
  | [] => []
  | a::w => chars a ++ render w
def base (s : List Char) : List (List (Token T)) := if s = [] then [[]] else []
def search (d : List (Token T)) : Nat → List Char → List (List (Token T))
  | 0, s => base s
  | n+1, s => base s ++ d.flatMap (fun a =>
    let t := s.drop (chars a).length
    if chars a ++ t = s then (search d n t).map (List.cons a) else [])

theorem budget (w : List (Token T)) : w.length ≤ (render w).length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih => simp only [render,List.length_append,chars,List.length_cons]; omega

theorem leaf (s : List Char) (w : List (Token T)) :
    w ∈ base s ↔ w = [] ∧ s = [] := by
  by_cases h : s = [] <;> simp [base,h]

theorem steps (d : List (Token T)) (n : Nat) (s : List Char) (w : List (Token T)) :
    w ∈ search d n s ↔ w.length ≤ n ∧ render w = s ∧ ∀ a ∈ w, a ∈ d := by
  induction n generalizing s w with
  | zero =>
    cases w <;> simp [search,leaf,render,eq_comm]
  | succ n ih =>
    rw [search,List.mem_append,leaf]
    constructor
    · rintro (⟨rfl,rfl⟩|h)
      · simp [render]
      obtain ⟨a,ma,v⟩ := List.mem_flatMap.mp h
      by_cases good : chars a ++ s.drop (chars a).length = s
      · simp only [good,ite_true,List.mem_map] at v
        obtain ⟨t,mt,rfl⟩ := v
        obtain ⟨l,e,h⟩ := (ih _ _).mp mt
        exact ⟨Nat.succ_le_succ l,by rw [render,e,good],
          fun b k => (List.mem_cons.mp k).elim (fun p => p.symm ▸ ma) (h b)⟩
      · simp [good] at v
    · rintro ⟨l,rfl,h⟩
      cases w with
      | nil => exact Or.inl ⟨rfl,rfl⟩
      | cons a t =>
        right
        refine List.mem_flatMap.mpr ⟨a,h a List.mem_cons_self,?_⟩
        have sub := (ih (render t) t).mpr
          ⟨Nat.le_of_succ_le_succ l,rfl,fun b k => h b (List.mem_cons_of_mem _ k)⟩
        simp only [render,List.drop_left,ite_true,List.mem_map]
        exact ⟨t,sub,rfl⟩

def paths (d : List (Token T)) (s : List Char) := search d s.length s
theorem allParses (d : List (Token T)) (s : List Char) (w : List (Token T)) :
    w ∈ paths d s ↔ render w = s ∧ ∀ a ∈ w, a ∈ d := by
  rw [paths,steps]
  exact ⟨fun h => h.2, fun ⟨e,m⟩ => ⟨e ▸ budget w,e,m⟩⟩

def readings (d : List (Token T)) (s : List Char)
    (grammar : List T → List (Head × Cue A)) :=
  (paths d s).flatMap (fun w => grammar (w.map Token.sense))
theorem endToEnd (d : List (Token T)) (s : List Char)
    (grammar : List T → List (Head × Cue A)) (x : A → Bool) (h : Head) :
    hit x ((readings d s grammar).map compile) h ↔
      ∃ w, render w = s ∧ (∀ a ∈ w, a ∈ d) ∧
        ∃ c, (h,c) ∈ grammar (w.map Token.sense) ∧ means x c := by
  rw [Text31.exact]
  constructor
  · rintro ⟨c,m,p⟩
    obtain ⟨w,t,g⟩ := List.mem_flatMap.mp m
    exact ⟨w,((allParses _ _ _).mp t).1,((allParses _ _ _).mp t).2,c,g,p⟩
  · rintro ⟨w,e,m,c,g,p⟩
    exact ⟨c,List.mem_flatMap.mpr ⟨w,(allParses _ _ _).mpr ⟨e,m⟩,g⟩,p⟩

inductive Tag where
  | usual | deny | together | may | only | clause | invoke | incomeUse
  deriving DecidableEq, Repr
def lexicon : List (Token Tag) := [
  ⟨'一',"般".toList,.usual⟩,⟨'不',"予支持".toList,.deny⟩,
  ⟨'一',"般不予支持".toList,.together⟩,⟨'可',"以".toList,.may⟩,
  ⟨'仅',"以".toList,.only⟩,⟨'合',"同约定不得对违约金进行调整".toList,.clause⟩,
  ⟨'为',"由主张不予调整违约金".toList,.invoke⟩]
def parseHere : List Tag → List (Head × Cue Key)
  | [.usual,.deny] | [.together] => [ordinary]
  | [.only,.clause,.invoke] => [objection]
  | _ => []
def clauseSpan := "仅以合同约定不得对违约金进行调整为由主张不予调整违约金".toList
def modeSpan := "一般不予支持".toList
def heads (s : List Char) := (readings lexicon s parseHere).map (fun c => c.1.mode)
theorem twoWays : heads modeSpan = [.usualDenial,.usualDenial] ∧
    heads clauseSpan = [.deniedGround] := by decide
theorem noGuess : heads "不予支持".toList = [] ∧ heads "可以".toList = [] ∧
    heads (clauseSpan.drop 2) = [] := by decide
-- A deliberately impoverished candidate grammar cannot be rescued by lexical completeness.
def missing : List Tag → List (Head × Cue Key)
  | [.only,.clause,.invoke] => []
  | ts => parseHere ts
theorem lost :
    (paths lexicon clauseSpan).length = 1 ∧
    (readings lexicon clauseSpan missing).length = 0 ∧
    (readings lexicon clauseSpan parseHere).length = 1 := by decide
-- Isolated identical surface form. Do not mix the two sources in one case.
def alternatives : List Tag → List (Head × Cue Key)
  | [.may] => [mayReduce]
  | [.incomeUse] => [income]
  | _ => []
def targets (d : List (Token Tag)) :=
  (readings d "可以".toList alternatives).map (fun c => c.1.target)
theorem lexicalMiss : targets lexicon = [.reduction] ∧
    targets (⟨'可',"以".toList,.incomeUse⟩ :: lexicon) = [.incomeReference,.reduction] := by decide
end Lex31

#print axioms Lex31.budget
#print axioms Lex31.leaf
#print axioms Lex31.steps
#print axioms Lex31.allParses
#print axioms Lex31.endToEnd
#print axioms Lex31.twoWays
#print axioms Lex31.noGuess
#print axioms Lex31.lost
#print axioms Lex31.lexicalMiss
