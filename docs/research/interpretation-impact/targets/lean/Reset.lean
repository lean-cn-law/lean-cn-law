import Profile

namespace Reset
open Signed
variable {Q : Type}

/-- An explicit change of request head starts an independent clause in
    the current layer. It does not bring historical material back to life. -/
def restart (f : Frame) : Frame := { current := f.current }

theorem right (f : Frame) (h : f.current = true) : restart f = {} := by
  simp [restart,h]

theorem history (f : Frame) : (restart f).current = f.current := rfl

/-- Preservation of all and only live targets after a genuine restart.
    Under a quote, the old direction does not matter. -/
theorem characterize (reset : Frame → Frame) :
    (∀ f, leaf (reset f) (some ()) = leaf (restart f) (some ())) ↔
    (∀ f, (f.current = true → (reset f).current = true ∧
          (reset f).active = true ∧ (reset f).negative = false) ∧
          (f.current = false → ((reset f).current = false ∨ (reset f).active = false))) := by
  apply forall_congr'
  intro f
  cases h : f.current <;> cases a : (reset f).current <;> cases b : (reset f).active <;>
    cases c : (reset f).negative <;> simp [restart,leaf,h,a,b,c]

inductive Event (Q : Type) where
  | start | op (o : Op) | obj (q : Q)

def scan : Frame → List (Event Q) → List (Goal Q)
  | _, [] => []
  | f, .start :: xs => scan (restart f) xs
  | f, .op o :: xs => scan (step o f) xs
  | f, .obj q :: xs => leaf f (some q) ++ scan f xs

def last : Frame → List (Event Q) → Frame
  | f, [] => f
  | f, .start :: xs => last (restart f) xs
  | f, .op o :: xs => last (step o f) xs
  | f, .obj _ :: xs => last f xs

theorem append (xs ys : List (Event Q)) (f : Frame) :
    scan f (xs ++ ys) = scan f xs ++ scan (last f xs) ys := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [scan,last,ih,List.append_assoc]

theorem segment (xs ys : List (Event Q)) (f : Frame) (live : (last f xs).current = true) :
    scan f (xs ++ .start :: ys) = scan f xs ++ scan {} ys := by
  rw [append,scan,right _ live]

theorem quoted (xs : List (Event Q)) (f : Frame) (h : f.current = false) :
    scan f xs = [] := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | start => exact ih (restart f) h
    | obj q => simp [scan,leaf,h,ih f h]
    | op o => rw [scan]; apply ih; cases o <;> simp [step,h]

/-- Retention and deletion failures when a restart is lost or invented.
    The second object can be a new request or merely a coordinated object. -/
theorem erase (a b : Q) :
   let first : List (Event Q) := [.op .outer,.obj a]
   scan {} (first ++ [.start,.obj b]) = [(b,false)] ∧
   scan {} (first ++ [.obj b]) = [] ∧
   scan {} [.op .inner,.obj a,.start,.obj b] = [(a,true),(b,false)] ∧
   scan {} [.op .inner,.obj a,.obj b] = [(a,true),(b,true)] := by
   exact ⟨rfl,rfl,rfl,rfl⟩

theorem no_flatten (a b : Q) :
    ¬ ∃ decode : List Q → List (Goal Q), ∀ newHead : Bool,
       decode [a,b] = scan {} ([.op .outer,.obj a] ++
          (if newHead then [.start] else []) ++ [.obj b]) := by
  rintro ⟨dec,h⟩
  have n : dec [a,b] = [] := h false
  have p : dec [a,b] = [(b,false)] := h true
  simp [n] at p

end Reset

#print axioms Reset.right
#print axioms Reset.history
#print axioms Reset.characterize
#print axioms Reset.append
#print axioms Reset.segment
#print axioms Reset.quoted
#print axioms Reset.erase
#print axioms Reset.no_flatten
