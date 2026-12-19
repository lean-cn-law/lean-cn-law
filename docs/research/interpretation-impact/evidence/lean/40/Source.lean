import Certificate
namespace Source40
open Text31 Lex31 Cert40
variable {W X T K J Q : Type}

/-- Each linguistic predicate may itself be a compound R16 rule over source facts. -/
structure Front (T K J : Type) where
  tokens : List (Token T)
  span : List Char
  grammar : List T → List (Head × Cue K)
  field : K → Text16.Phrase J

def raw (v : K → Prop) : Cue K → Prop
  | .fact k => v k
  | .both p q => raw v p ∧ raw v q
  | .either p q => raw v p ∨ raw v q
  | .exception p q | .sole p q => raw v p ∧ ¬raw v q
  | .negative p => ¬raw v p

def reading (d : Front T K J) (facts : J → Prop) (a : Head) :=
  ∃ w, render w = d.span ∧ (∀ t ∈ w, t ∈ d.tokens) ∧
    ∃ c, (a,c) ∈ d.grammar (w.map Token.sense) ∧
      raw (fun k => Text16.means facts (d.field k)) c

def result (d : Front T K J) (bits : J → Bool) : List Head :=
  let v := fun k => Text16.accept bits (d.field k)
  ((readings d.tokens d.span d.grammar).map compile).filterMap fun (h,t) =>
    if Atom28.eval v t then some h else none

theorem member (d : Front T K J) (bits : J → Bool) (a : Head) :
    a ∈ result d bits ↔
      hit (fun k => Text16.accept bits (d.field k))
        ((readings d.tokens d.span d.grammar).map compile) a := by
  simp only [result,List.mem_filterMap]
  constructor
  · rintro ⟨⟨h,t⟩,m,v⟩
    split at v
    · cases v
      exact ⟨t,m,by assumption⟩
    · cases v
  · rintro ⟨t,m,v⟩
    exact ⟨(a,t),m,by simp [v]⟩

theorem propagate (v : K → Prop) (b : K → Bool)
    (faith : ∀ k, b k = true ↔ v k) (c : Cue K) :
    means b c ↔ raw v c := by
  induction c <;> simp only [means, raw, *]

theorem compileCorrect (d : Front T K J) (facts : J → Prop) (bits : J → Bool)
    (atom : ∀ j, bits j = true ↔ facts j) (a : Head) :
    a ∈ result d bits ↔ reading d facts a := by
  rw [member,Lex31.endToEnd]
  have h := fun k => Text16.faithful facts bits atom (d.field k)
  unfold reading
  constructor
  · rintro ⟨w,e,m,c,p,b⟩
    exact ⟨w,e,m,c,p,(propagate _ _ h c).mp b⟩
  · rintro ⟨w,e,m,c,p,b⟩
    exact ⟨w,e,m,c,p,(propagate _ _ h c).mpr b⟩

/-- External semantics is not defined by the parser. Distinct worlds can
    share one code only subject to applicable semantic obligations. -/
theorem endToEnd (p : Panel X Q) (law : W → Prop) (code : W → X)
    (target : W → Head → Prop) (d : X → Front T K J)
    (facts : W → J → Prop) (bits : X → J → Bool)
    (e : Evidence p law code)
    (atom : ∀ w, law w → ∀ j, bits (code w) j = true ↔ facts w j)
    (represented : ∀ w a, law w → target w a → reading (d (code w)) (facts w) a)
    (licensed : ∀ w a, law w → code w ∈ p.seed →
      reading (d (code w)) (facts w) a → target w a)
    (done : pending (emit (fun x => result (d x) (bits x)) p.seed)
      (emit (fun x => result (d x) (bits x)) (hi p)) = []) :
    ∀ a, (∃ w, law w ∧ target w a) ↔ a ∈ emit (fun x => result (d x) (bits x)) p.seed :=
  master p law code target _ e
    (fun w a l h => (compileCorrect _ _ _ (atom w l) a).mpr (represented w a l h))
    (fun w a l m h => licensed w a l m ((compileCorrect _ _ _ (atom w l) a).mp h)) done
end Source40

#print axioms Source40.member
#print axioms Source40.propagate
#print axioms Source40.compileCorrect
#print axioms Source40.endToEnd
