import Tokens63
import Compile63
/-!
Interpretation cards for ONE version, not a Chinese-language oracle.
The data path verifies the text fingerprint before constructing the token sheet.
References select a *projection* of the cited provision. Category is distinct
from the actual occurrence of the consumer confirmation.
-/
namespace Cards63
open Source63 Tokens63 Compile63 Margins63

inductive Fact where
  | safety | health | quality | activated | tried
  | near | shownNear | defect | shownDefect
  | requiredStep | prominent | once | active | through
  deriving DecidableEq, Repr, Inhabited
inductive Reading where
  | substance | parallel | channel
  deriving DecidableEq, Repr
structure Scheme where
  narrow : Bool
  way : Reading
  deriving DecidableEq, Repr
inductive Goal where
  | configure | block
  deriving DecidableEq, Repr
inductive Name where
  | category | process | assent | evidence | regulation | law | scope
  deriving DecidableEq, Repr

abbrev Prog := Code Doc Name Fact
abbrev Facts := Row Fact
def mark (d : Doc) (i : Nat) (t : Char) (x : Prog) : Prog :=
  .check ⟨d,i,[t]⟩ x
def all (d : Doc) (ls : List (Nat × Char)) (x : Prog) : Prog :=
  ls.foldr (fun p y => mark d p.1 p.2 y) x
def category (n : Bool) : Prog := all .A7 [(0,'A'),(3,'B')] <|
  .either (all .A7 [(36,'E'),(39,'F'),(49,'H'),(59,'H')] <|
           .either (mark .A7 45 'G' (.atom .safety))
                   (.either (mark .A7 51 'I' (.atom .health)) (mark .A7 61 'J' (.atom .quality))))
   (.either (all .A7 [(79,'K'),(82,'L'),(86,'H'),(90,'O')] <|
             .either (mark .A7 84 'M' (.atom .activated)) (mark .A7 88 'N' (.atom .tried)))
     (all .A7 [(101,'P'),(104,'Q'),(119,'S')] <|
       .either (mark .A7 111 'R' (.both (.atom .near) (.atom .shownNear)))
               (mark .A7 120 'T'
                 (if n then .atom .defect else .both (.atom .defect) (.atom .shownDefect)))))

def objectSites : List (Nat × Char) :=
  [(80,'a'),(90,'b'),(92,'c'),(95,'d'),(100,'e'),(105,'f'),(109,'g')]

def process : Prog := all .A20 objectSites <|
  .both (.atom .requiredStep) (.both (.atom .prominent) (.atom .once))

def clausesAt (r : Scheme) : Cards Doc Name Fact
  | .category => some (category r.narrow)
  | .scope => some (all .A20 [(0,'U'),(57,'W'),(62,'A'),(65,'X'),(71,'Y'),(78,'Z')]
                                (all .A20 objectSites (.ref .category)))
  | .process => some process
  | .assent => some (all .A7 [(10,'C'),(21,'D')] (.ref .evidence))
  | .evidence => some (all .A20 [(95,'d'),(100,'e'),(105,'f'),(109,'g')] (.ref .regulation))
  | .regulation => some (all .C19 [(0,'k'),(41,'l'),(75,'m'),(96,'n'),(110,'o'),
                        (134,'p'),(142,'q')] (.ref .law))
  | .law => some (all .L25 [(0,'l'),(127,'r'),(136,'s'),(145,'C'),(155,'u'),(163,'v')]
       (match r.way with
        | .substance => .atom .active
        | .parallel => .both (.atom .active) (.ref .process)
        | .channel => .both (.atom .through) (.ref .process)))

/- The jumps to companion documents are evidential checks on the card.
   Only A20→A7 and C19→L25 are textual references in these intervals. -/
def start : Goal → Prog
  | .configure => .ref .scope
  | .block => all .A20 [(116,'h'),(121,'Y'),(128,'i'),(132,'j')]
               (.both (.ref .scope) (.deny (.ref .assent)))

def extract (src : Corpus Doc) (r : Scheme) (g : Goal) :=
  resolve src (clausesAt r) 55 (start g)

def products (u : Bool) : Form Fact :=
  .either (.either (.atom .safety) (.either (.atom .health) (.atom .quality)))
   (.either (.either (.atom .activated) (.atom .tried))
     (.either (.both (.atom .near) (.atom .shownNear))
       (if u then .atom .defect else .both (.atom .defect) (.atom .shownDefect))))
def compliance : Form Fact :=
  .both (.atom .requiredStep) (.both (.atom .prominent) (.atom .once))
def confirmed : Reading → Form Fact
  | .substance => .atom .active
  | .parallel => .both (.atom .active) compliance
  | .channel => .both (.atom .through) compliance
def formula (r : Scheme) : Goal → Form Fact
  | .configure => products r.narrow
  | .block => .both (products r.narrow) (.deny (confirmed r.way))

/-- Numerical success alone would not ensure the right tree was extracted. -/
theorem pinned (r : Scheme) (g : Goal) : extract sheet r g = some (formula r g) := by
  rcases r with ⟨u,v⟩
  cases g <;> cases u <;> cases v <;> decide +kernel

theorem decoded (r : Scheme) (g : Goal) :
    Reads sheet (clausesAt r) (start g) (formula r g) := sound (pinned r g)

theorem type_check (r : Scheme) (g : Goal) (f : Form Fact) :
    Reads sheet (clausesAt r) (start g) f ↔ f = formula r g :=
  ⟨fun h => unique h (decoded r g),fun e => e.symm ▸ decoded r g⟩

def erase (d : Doc) : Corpus Doc := fun k => if d = k then [] else sheet k

theorem lost_support :
    extract (erase .A7) ⟨false,.substance⟩ .configure = none ∧
    extract (erase .C19) ⟨false,.substance⟩ .block = none ∧
    extract (erase .L25) ⟨false,.channel⟩ .block = none ∧
    extract (erase .C19) ⟨false,.substance⟩ .configure =
      some (formula ⟨false,.substance⟩ .configure) := by
  decide +kernel

/- The duty's object is checked even when its performance is not queried. -/
def withoutObject : Corpus Doc
  | .A20 => (sheet .A20).set 95 '.'
  | d => sheet d

theorem object_guard (r : Scheme) (g : Goal) : extract withoutObject r g = none := by
  rcases r with ⟨u,v⟩
  cases g <;> cases u <;> cases v <;> decide +kernel

theorem classified (r : Scheme) (g : Goal) (b : Bool) :
    Sep (inputs (formula r g) b) offered (fun x => eval x (formula r g) = b) :=
  (compile_success (f:=formula r g) (pinned r g) b).2.1
end Cards63
